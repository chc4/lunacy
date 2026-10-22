//! A region's residuals in SSA form, with Phis and Upsilons. See Note [Region SSA] and
//! docs/jit-ssa.md.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use crate::jit::{cell_homes, guarded_slot, inline_guard, inline_kills, inline_shift, is_guard, jump_targets, keeps_frame, offset_past, runs_to};
use crate::specialize::Residual;
use crate::vm::BlockId;
use crate::trace::{Block as TraceBlock, Event, Region};
use crate::window::{Access, Memory, Slots};

// Note [Region SSA]
// ~~~~~~~~~~~~~~~~~
// A region's SSA names the value of each of its frame's stack slots, and of its state, at every
// point of its code. Its state is everything a residual may observe or change besides those slots:
// the heap, upvalues' cells, the interpreter's frames. State is linear. A residual that may change
// it uses the state before it and defines the next, so effects keep their order. A bailout uses
// every slot and the state, so the interpreter it resumes in sees what the residuals before it
// left.
//
// Code from outside a region enters it only at its exposed blocks: its entry and its loop headers.
// Any other block is entered only from inside its region, and another region reaching it copies it.
// Every cycle passes through an exposed block, so copying stops there. Each exposed block has a
// virtual entry before it, which defines every variable as it is on entry and stores it into the
// block's Phis.
//
// A guard's side exit is the residual after it. So a block is split into segments at each guard,
// and dominance is over segments: a value defined past a guard is not available at its side exit.

/// A variable: a slot of the region's frame, or its state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Var {
    Slot(usize),
    State,
}

impl std::fmt::Display for Var {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Var::Slot(slot) => write!(f, "s{slot}"),
            Var::State => write!(f, "state"),
        }
    }
}

/// An e-class: values that are one value on every path. See docs/jit-ssa-eclasses.md.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EClass(pub u32);

impl std::fmt::Display for EClass {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "e{}", self.0)
    }
}

/// The class of each of a block's frame's slots' values in its context, if it knows one: slots of
/// one class hold one value whenever the block is entered. None for a block that isn't a version.
pub type Equal = std::rc::Rc<[Option<u32>]>;

/// An SSA value, which one instruction defines.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Value(pub u32);

impl std::fmt::Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "v{}", self.0)
    }
}

pub type InstId = usize;
pub type NodeId = usize;

/// A residual of the region, or one of the pseudo-instructions of its SSA form.
#[derive(Debug, Clone)]
pub enum JitResidual {
    Residual(Residual),
    /// The variable's value as its virtual entry is entered.
    Incoming(Var),
    /// The variable's value its shadow variable holds.
    Phi(Var),
    /// Stores the value it uses into the shadow variable of `phi`, which it doesn't use.
    Upsilon { phi: Value },
    /// Nothing: an instruction a `Rewriter` removes becomes one, and a rebuild drops it.
    Nop,
    /// A bailout along an edge leaving the region, to the block: it uses every variable.
    Exit(BlockId),
    /// The value it uses, under another name: what a hoisted instruction leaves in its place.
    Identity,
}

impl JitResidual {
    /// What it does to SSAState, the heap of the Phis' shadow variables: a Phi reads it, an Upsilon
    /// writes it.
    pub fn ssa_state(&self) -> Option<Access> {
        match self {
            JitResidual::Phi(_) => Some(Access::Read),
            JitResidual::Upsilon { .. } => Some(Access::Write),
            _ => None,
        }
    }

    pub fn is_phi(&self) -> bool {
        matches!(self, JitResidual::Phi(_))
    }

    /// The Phi an Upsilon stores into.
    pub fn upsilon_phi(&self) -> Option<Value> {
        match self {
            JitResidual::Upsilon { phi } => Some(*phi),
            _ => None,
        }
    }
}

impl std::fmt::Display for JitResidual {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            JitResidual::Residual(res) => write!(f, "{res}"),
            JitResidual::Incoming(var) => write!(f, "incoming {var}"),
            JitResidual::Phi(var) => write!(f, "phi {var}"),
            JitResidual::Upsilon { phi } => write!(f, "upsilon ^{phi}"),
            JitResidual::Nop => write!(f, "nop"),
            JitResidual::Exit(block) => write!(f, "exit({})", block.0),
            JitResidual::Identity => write!(f, "identity"),
        }
    }
}

/// An instruction: what it does, the values it uses, and those it defines, each of a variable.
#[derive(Debug, Clone)]
pub struct Inst {
    pub op: JitResidual,
    pub uses: Vec<Value>,
    pub defs: Vec<(Var, Value)>,
    /// A residual's frame's offset in the region's frame, which its slots are named from: its
    /// operand `s` is the region's slot `offset + s`.
    pub offset: usize,
}

/// The residuals `start..end` of a block, which run in order once the first does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ebb {
    pub block: BlockId,
    pub start: usize,
    pub end: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NodeKind {
    /// Before every virtual entry: the root of dominance.
    Start,
    /// The virtual entry of an exposed block.
    Entry(BlockId),
    Ebb(Ebb),
    /// An edge leaving the region, to the block: a bailout.
    Exit(BlockId),
    /// A block on the edge between two nodes, which code placed on the edge goes in.
    Edge { from: NodeId, to: NodeId },
}

#[derive(Debug, Clone)]
pub struct Node {
    pub kind: NodeKind,
    pub insts: Vec<InstId>,
    pub succs: Vec<NodeId>,
    /// Each successor's edge's label, as the `graph` feature labels edges: empty for none.
    pub labels: Vec<String>,
    pub preds: Vec<NodeId>,
}

/// A block of a region: its residuals that run, its frame's offset (`offset_past`) where it is
/// entered, and its context's equal slots.
#[derive(Debug, Clone)]
pub struct RegionBlock<'a> {
    pub id: BlockId,
    pub pc: usize,
    pub residuals: &'a [Residual],
    pub offset: usize,
    pub equal: Equal,
}

/// Whether an edge to a block stays in the region or leaves it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reach {
    Inside,
    Leaves,
}

/// Where an edge to a block goes, by whether the block is selected for the region, has code, and
/// is exposed by its region. A block with code that isn't exposed is copied into this region.
pub fn reach(selected: bool, compiled: bool, exposed: bool) -> Reach {
    match (compiled, exposed) {
        (true, false) => Reach::Inside,
        (false, _) if selected => Reach::Inside,
        _ => Reach::Leaves,
    }
}

/// The blocks of the region entered at `entry`, with frame offset `offset`: those its edges
/// reach without leaving, the entry first.
pub fn discover<'a>(
    entry: BlockId,
    offset: usize,
    block: impl Fn(BlockId) -> (usize, &'a [Residual], Equal),
    reach: impl Fn(BlockId) -> Reach,
) -> Vec<RegionBlock<'a>> {
    let region_block = |id: BlockId, offset: usize| {
        let (pc, residuals, equal) = block(id);
        RegionBlock { id, pc, residuals: &residuals[..runs_to(residuals)], offset, equal }
    };
    let mut blocks = vec![region_block(entry, offset)];
    let mut seen: HashSet<BlockId, FxBuildHasher> = HashSet::default();
    seen.insert(entry);
    let mut next = 0;
    while let Some(&RegionBlock { residuals, offset, .. }) = blocks.get(next) {
        let mut offset = offset;
        next += 1;
        for res in residuals {
            offset = offset_past(res, offset);
            for target in jump_targets(res) {
                if reach(target) == Reach::Inside && seen.insert(target) {
                    blocks.push(region_block(target, offset));
                }
            }
        }
    }
    blocks
}

/// Whether a residual ends its segment: control goes somewhere other than the residual after it.
fn ends_segment(res: &Residual) -> bool {
    is_guard(res)
        || matches!(
            res,
            Residual::Jump(_)
                | Residual::PatchableJump(_)
                | Residual::Select(_)
                | Residual::Branch { .. }
                | Residual::Thunk(_)
                | Residual::Tripped(_)
                | Residual::Ret(..)
                | Residual::TailCall { .. }
        )
}

/// The blocks a jump, select or branch goes to, each with its edge's label as the `graph`
/// feature labels it: a select's target's name, a branch's `hot` or `cold`, none for a jump.
fn labelled_targets(res: &Residual) -> SmallVec<[(BlockId, Option<&'static str>); 2]> {
    match res {
        Residual::Select(targets) => targets.iter().map(|&(name, target)| (target, Some(name))).collect(),
        Residual::Branch { hot, cold } => smallvec::smallvec![(*hot, Some("hot")), (*cold, Some("cold"))],
        res => jump_targets(res).into_iter().map(|target| (target, None)).collect(),
    }
}

/// What a segment's residuals define, which Phi placement needs: slots, every slot from one on,
/// the state, or every variable.
#[derive(Default, Clone, Copy)]
struct Defined {
    slots: Slots,
    from: Option<usize>,
    state: bool,
    all: bool,
}

impl Defined {
    fn add(&mut self, touched: &Touch) {
        if touched.opaque {
            self.all = true;
            return;
        }
        self.slots.union(&touched.writes);
        if touched.homes_written {
            self.slots.union(&touched.homes);
        }
        if let Some(from) = touched.writes_from {
            self.from = Some(self.from.map_or(from, |at| at.min(from)));
        }
        self.state |= touched.state.is_some_and(Access::writes);
    }

    fn defines(&self, var: Var) -> bool {
        self.all
            || match var {
                Var::State => self.state,
                Var::Slot(slot) => self.slots.contains(slot) || self.from.is_some_and(|from| slot >= from),
            }
    }
}

/// What a residual does to the region's variables.
#[derive(Default)]
struct Touch {
    reads: Slots,
    writes: Slots,
    /// The slots it may read through a cell, and with `homes_written` write. Like `reads_from` and
    /// `writes_from`, they touch only slots some residual names: no other slot is a variable.
    homes: Slots,
    homes_written: bool,
    /// Every slot from this one on it reads, or writes.
    reads_from: Option<usize>,
    writes_from: Option<usize>,
    /// How it touches the state.
    state: Option<Access>,
    /// It may read and write every variable.
    opaque: bool,
    /// It leaves the region, reading every variable.
    bailout: bool,
}

impl Touch {
    /// An op's operands at frame offset `at`, each read or written as its access says.
    fn operands(&mut self, operands: &[usize], accesses: &[Access], at: usize) {
        for (&slot, access) in operands.iter().zip(accesses) {
            if access.reads() {
                self.reads.insert(slot.wrapping_add(at));
            }
            if access.writes() {
                self.writes.insert(slot.wrapping_add(at));
            }
        }
    }
}

/// Whether a residual leaves the region itself: a thunk, a trip, a return, a tail call, or a
/// patchable jump, which a trip can unlink into an exit (Note [Watched tables]).
fn bails_out(res: &Residual) -> bool {
    matches!(res, Residual::Thunk(_) | Residual::Tripped(_) | Residual::Ret(..) | Residual::TailCall { .. } | Residual::PatchableJump(_))
}

/// What `res`, at frame offset `at`, does to the region's variables.
fn touch(res: &Residual, at: usize) -> Touch {
    let mut touch = Touch::default();
    match res {
        Residual::ExecWindow(w) | Residual::GuardDynamic(w) => {
            touch.operands(w.operands(), w.accesses(), at);
            // A cell may be open onto a slot below the frame. See Note [Window memory].
            if let Some(cells) = w.cells() {
                touch.homes = cell_homes(&cells, at);
                touch.homes_written = cells.access.writes();
            }
            match w.memory() {
                Memory::None => {}
                Memory::Reads => touch.state = Some(Access::Read),
                Memory::Writes => touch.state = Some(Access::Update),
                Memory::Frame => touch.opaque = true,
            }
        }
        Residual::Emit(e) => touch.operands(e.operands(), e.accesses(), at),
        res if inline_guard(res) => touch.reads.insert(guarded_slot(res) + at),
        Residual::GuardWitness { .. } | Residual::ReturnedFrom(_) => touch.state = Some(Access::Read),
        Residual::HashGuard { tab, .. } | Residual::EpochCheck { tab, .. } => {
            touch.reads.insert(tab + at);
            touch.state = Some(Access::Read);
        }
        // The callee's frame made by a window op, which nils the frame past its arguments.
        Residual::Inline { a, .. } if inline_shift(res).is_some() => {
            touch.reads.insert(*a as usize + at);
            touch.writes = inline_kills(res, at);
            touch.state = Some(Access::Update);
        }
        // The base moved, or the caller's frame back.
        Residual::Enter(_) | Residual::Leave(_) => touch.state = Some(Access::Update),
        // The callee's frame overlays every slot from R(A) on, which leaves its results there, and it
        // can write a slot below through a cell open onto it. It reads its closure and arguments.
        Residual::LuaCall { a, b, apart, .. } => {
            let (a, b) = (*a as usize, *b as usize);
            match b {
                // Arguments up to the top.
                0 => touch.reads_from = Some(at + a),
                b => (a..a + b).for_each(|slot| touch.reads.insert(at + slot)),
            }
            touch.writes_from = Some(at + a);
            touch.homes = cell_homes(&crate::window::Cells { access: Access::Write, apart }, at + a);
            touch.homes_written = true;
            touch.state = Some(Access::Update);
        }
        // The call's results are in place already: it pads them with nil to the `c - 1` it wants,
        // and sets the top. See Note [Returns].
        Residual::Arrive { a, c } | Residual::Arrived { a, c, .. } => {
            if *c != 0 {
                for slot in *a as usize..*a as usize + *c as usize - 1 {
                    touch.reads.insert(slot + at);
                    touch.writes.insert(slot + at);
                }
                touch.state = Some(Access::Update);
            }
        }
        res if keeps_frame(res) => touch.state = Some(Access::Update),
        // Each edge leaving the region is a bailout of its own, an exit node.
        Residual::Jump(_) | Residual::Select(_) | Residual::Branch { .. } => {}
        res if bails_out(res) => touch.bailout = true,
        _ => touch.opaque = true,
    }
    touch
}

/// A region's residuals in SSA form. See Note [Region SSA].
pub struct Ssa {
    pub nodes: Vec<Node>,
    pub insts: Vec<Inst>,
    /// Each value's instruction and variable.
    pub values: Vec<(InstId, Var)>,
    /// The blocks other regions may enter: the entry and the loop headers.
    pub exposed: Vec<BlockId>,
    /// Each node's immediate dominator; the start's is itself.
    pub idom: Vec<NodeId>,
    /// The variables, in order: the stack slots, then the state.
    pub vars: Vec<Var>,
    /// The region's blocks, the entry first, which a rebuild walks.
    pub blocks: Vec<BlockInfo>,
    /// Each value's e-class.
    pub classes: Vec<EClass>,
}

/// A block of a region, as a rebuild needs it: its pc, its frame offset where it is entered, and
/// its context's equal slots.
#[derive(Debug, Clone)]
pub struct BlockInfo {
    pub id: BlockId,
    pub pc: usize,
    pub offset: usize,
    pub equal: Equal,
}

const START: NodeId = 0;

impl Ssa {
    /// The SSA form of the region of `blocks`, the entry first. A jump to a block not among them
    /// leaves the region.
    pub fn build(blocks: &[RegionBlock]) -> Ssa {
        let mut stage = Stage::new("lift");
        let index: HashMap<BlockId, usize, FxBuildHasher> = blocks.iter().enumerate().map(|(b, block)| (block.id, b)).collect();

        // The exposed blocks: the entry and the targets of retreating edges. See Note [Region root].
        let region = Region::new(
            blocks
                .iter()
                .map(|block| TraceBlock {
                    events: block.residuals.iter().flat_map(jump_targets).filter_map(|target| index.get(&target).map(|&b| Event::Edge(b))).collect(),
                    weight: 0,
                    weights: SmallVec::new(),
                    id: block.id.0,
                    pc: block.pc,
                    ran: true,
                })
                .collect(),
        );
        let mut exposed = vec![0];
        for header in region.loop_headers() {
            if !exposed.contains(&header) {
                exposed.push(header);
            }
        }

        // Each block's segments: where each's frame is where it starts, and what its residuals
        // define. What a residual touches is folded in as it is read, and never kept.
        let mut nodes = vec![Node { kind: NodeKind::Start, insts: Vec::new(), succs: Vec::new(), labels: Vec::new(), preds: Vec::new() }];
        let entries: Vec<NodeId> = exposed.iter().map(|&b| {
            nodes.push(Node { kind: NodeKind::Entry(blocks[b].id), insts: Vec::new(), succs: Vec::new(), labels: Vec::new(), preds: Vec::new() });
            nodes.len() - 1
        }).collect();
        let mut segment_at: Vec<BTreeMap<usize, NodeId>> = vec![BTreeMap::new(); blocks.len()];
        let mut node_offset = vec![0; nodes.len()];
        let mut node_defs = vec![Defined::default(); nodes.len()];
        // Every slot a residual names: the variables, with the state.
        let mut named = Slots::default();
        for (b, block) in blocks.iter().enumerate() {
            let residuals = block.residuals;
            let mut starts = BTreeSet::from([0]);
            for (off, res) in residuals.iter().enumerate() {
                if ends_segment(res) {
                    starts.insert(off + 1);
                }
                if is_guard(res) {
                    starts.insert(off + 2);
                }
            }
            starts.retain(|&start| start < residuals.len());
            let starts: Vec<usize> = starts.into_iter().collect();
            let mut offset = block.offset;
            for (i, &start) in starts.iter().enumerate() {
                let end = starts.get(i + 1).copied().unwrap_or(residuals.len());
                segment_at[b].insert(start, nodes.len());
                nodes.push(Node { kind: NodeKind::Ebb(Ebb { block: block.id, start, end }), insts: Vec::new(), succs: Vec::new(), labels: Vec::new(), preds: Vec::new() });
                node_offset.push(offset);
                let mut defined = Defined::default();
                for res in &residuals[start..end] {
                    let touched = touch(res, offset);
                    named.union(&touched.reads);
                    named.union(&touched.writes);
                    defined.add(&touched);
                    offset = offset_past(res, offset);
                }
                node_defs.push(defined);
            }
        }

        // The edges.
        let mut edges: Vec<(NodeId, NodeId, Option<&'static str>)> = Vec::new();
        for &entry in &entries {
            edges.push((START, entry, None));
        }
        for (&b, &entry) in exposed.iter().zip(&entries) {
            edges.push((entry, segment_at[b][&0], None));
        }
        for (b, block) in blocks.iter().enumerate() {
            for (&start, &node) in &segment_at[b] {
                let NodeKind::Ebb(Ebb { end, .. }) = nodes[node].kind else { unreachable!() };
                debug_assert!(end > start);
                let last = &block.residuals[end - 1];
                let at = |off: usize| segment_at[b].get(&off).copied();
                if is_guard(last) {
                    // Failing to the residual after it, passing to the one after that.
                    edges.extend([(at(end), "fail"), (at(end + 1), "pass")].into_iter().filter_map(|(to, label)| Some((node, to?, Some(label)))));
                } else if ends_segment(last) {
                    for (target, label) in labelled_targets(last) {
                        let to = match index.get(&target) {
                            Some(&t) => segment_at[t][&0],
                            None => {
                                nodes.push(Node { kind: NodeKind::Exit(target), insts: Vec::new(), succs: Vec::new(), labels: Vec::new(), preds: Vec::new() });
                                node_offset.push(0);
                                node_defs.push(Defined::default());
                                nodes.len() - 1
                            }
                        };
                        edges.push((node, to, label));
                    }
                } else if let Some(to) = at(end) {
                    edges.push((node, to, None));
                }
            }
        }
        for (from, to, label) in edges {
            match nodes[from].succs.iter().position(|&succ| succ == to) {
                // A select's targets with one block: one edge, its names joined.
                Some(i) => {
                    if let Some(label) = label {
                        let labels = &mut nodes[from].labels[i];
                        if !labels.is_empty() {
                            labels.push('/');
                        }
                        labels.push_str(label);
                    }
                }
                None => {
                    nodes[from].succs.push(to);
                    nodes[from].labels.push(label.unwrap_or_default().to_string());
                    nodes[to].preds.push(from);
                }
            }
        }

        // The variables: every slot a residual names, then the state.
        let mut vars: Vec<Var> = named.iter().map(Var::Slot).collect();
        vars.push(Var::State);
        let var_index: HashMap<Var, usize, FxBuildHasher> = vars.iter().enumerate().map(|(i, &var)| (var, i)).collect();
        let mut slot_var = [None; 256];
        for (i, &var) in vars.iter().enumerate() {
            if let Var::Slot(slot) = var {
                slot_var[slot] = Some(i);
            }
        }
        let all: Vec<usize> = (0..vars.len()).collect();
        let state = var_index[&Var::State];
        // What a residual touches, as the variables it uses and defines, into `uses` and `defs`.
        let variables = |touched: &Touch, uses: &mut Vec<usize>, defs: &mut Vec<usize>| {
            uses.clear();
            defs.clear();
            if touched.opaque {
                uses.extend_from_slice(&all);
                defs.extend_from_slice(&all);
                return;
            }
            if touched.bailout {
                uses.extend_from_slice(&all);
                return;
            }
            // Variables only: a slot no residual names isn't one.
            let named = |slots: &Slots, into: &mut Vec<usize>| into.extend(slots.iter().filter_map(|slot| slot_var[slot]));
            let from = |start: Option<usize>, into: &mut Vec<usize>| {
                if let Some(start) = start {
                    into.extend((start.min(256)..256).filter_map(|slot| slot_var[slot]));
                }
            };
            named(&touched.reads, uses);
            named(&touched.homes, uses);
            from(touched.reads_from, uses);
            named(&touched.writes, defs);
            from(touched.writes_from, defs);
            if touched.homes_written {
                named(&touched.homes, defs);
            }
            if touched.state.is_some() {
                uses.push(state);
            }
            if touched.state.is_some_and(Access::writes) {
                defs.push(state);
            }
            for list in [uses, defs] {
                list.sort_unstable();
                list.dedup();
            }
        };

        stage.next("dominance");
        let idom = dominators(&nodes);
        let frontiers = frontiers(&nodes, &idom);

        stage.next("phis");
        // Phis: one for every variable at each exposed block, and at the iterated dominance
        // frontier of each variable's definitions.
        let mut phis: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nodes.len()];
        for &b in &exposed {
            phis[segment_at[b][&0]].extend(all.iter().copied());
        }
        let mut defined: Vec<BTreeSet<NodeId>> = vec![entries.iter().copied().collect(); vars.len()];
        for node in 0..nodes.len() {
            for (var, defined) in defined.iter_mut().enumerate() {
                if node_defs[node].defines(vars[var]) || phis[node].contains(&var) {
                    defined.insert(node);
                }
            }
        }
        for (var, defined) in defined.iter_mut().enumerate() {
            let mut work: Vec<NodeId> = defined.iter().copied().collect();
            while let Some(node) = work.pop() {
                for &frontier in &frontiers[node] {
                    if phis[frontier].insert(var) && defined.insert(frontier) {
                        work.push(frontier);
                    }
                }
            }
        }

        let mut ssa = Ssa {
            nodes,
            insts: Vec::new(),
            values: Vec::new(),
            exposed: exposed.iter().map(|&b| blocks[b].id).collect(),
            idom,
            vars,
            blocks: blocks.iter().map(|block| BlockInfo { id: block.id, pc: block.pc, offset: block.offset, equal: block.equal.clone() }).collect(),
            classes: Vec::new(),
        };
        let mut classes = UnionFind::default();
        // The values a block's context's equal slots hold where it is entered are one value. See
        // docs/jit-ssa-eclasses.md.
        let union_equal = |classes: &mut UnionFind, block: &RegionBlock, current: &[Vec<Value>]| {
            let mut first: HashMap<u32, Value, FxBuildHasher> = HashMap::default();
            for (slot, class) in block.equal.iter().enumerate() {
                let (Some(class), Some(&var)) = (class, var_index.get(&Var::Slot(block.offset + slot))) else { continue };
                let value = *current[var].last().expect("a value for every variable");
                classes.union(*first.entry(*class).or_insert(value), value);
            }
        };
        let mut phi_values: Vec<HashMap<usize, Value, FxBuildHasher>> = vec![HashMap::default(); ssa.nodes.len()];
        for node in 0..ssa.nodes.len() {
            for &var in &phis[node] {
                let inst = ssa.inst(JitResidual::Phi(ssa.vars[var]), Vec::new(), &[var]);
                ssa.nodes[node].insts.push(inst);
                phi_values[node].insert(var, ssa.insts[inst].defs[0].1);
            }
        }

        stage.next("rename");
        // Rename along the dominator tree, each variable's current value on top of its stack.
        let mut children = vec![Vec::new(); ssa.nodes.len()];
        for node in 1..ssa.nodes.len() {
            children[ssa.idom[node]].push(node);
        }
        let mut current: Vec<Vec<Value>> = vec![Vec::new(); ssa.vars.len()];
        let (mut use_vars, mut def_vars) = (Vec::new(), Vec::new());
        let mut walk = vec![(START, false)];
        let mut pushed: Vec<Vec<usize>> = vec![Vec::new(); ssa.nodes.len()];
        while let Some((node, done)) = walk.pop() {
            if done {
                for &var in &pushed[node] {
                    current[var].pop();
                }
                continue;
            }
            let mut defined = Vec::new();
            for &var in &phis[node] {
                current[var].push(phi_values[node][&var]);
                defined.push(var);
            }
            if let NodeKind::Entry(block) = ssa.nodes[node].kind {
                for var in 0..ssa.vars.len() {
                    let inst = ssa.inst(JitResidual::Incoming(ssa.vars[var]), Vec::new(), &[var]);
                    ssa.nodes[node].insts.push(inst);
                    current[var].push(ssa.insts[inst].defs[0].1);
                    defined.push(var);
                }
                // Every jump into the block, from outside the region too, delivers its equal slots
                // as one value.
                union_equal(&mut classes, &blocks[index[&block]], &current);
            }
            if let NodeKind::Exit(target) = ssa.nodes[node].kind {
                let uses = current.iter().map(|values| *values.last().expect("a value for every variable")).collect();
                let inst = ssa.inst(JitResidual::Exit(target), uses, &[]);
                ssa.nodes[node].insts.push(inst);
            }
            // Where the Upsilons go: before a residual ending the segment.
            let mut upsilons_at = ssa.nodes[node].insts.len();
            if let NodeKind::Ebb(Ebb { block, start, .. }) = ssa.nodes[node].kind {
                if start == 0 {
                    union_equal(&mut classes, &blocks[index[&block]], &current);
                }
                let NodeKind::Ebb(Ebb { end, .. }) = ssa.nodes[node].kind else { unreachable!() };
                let mut offset = node_offset[node];
                for res in &blocks[index[&block]].residuals[start..end] {
                    variables(&touch(res, offset), &mut use_vars, &mut def_vars);
                    let uses = use_vars.iter().map(|&var| *current[var].last().expect("a value for every variable")).collect();
                    if ends_segment(res) {
                        debug_assert!(def_vars.is_empty(), "a residual ending its segment defines a value: {res}");
                        upsilons_at = ssa.nodes[node].insts.len();
                    }
                    let inst = ssa.inst(JitResidual::Residual(res.clone()), uses, &def_vars);
                    ssa.insts[inst].offset = offset;
                    offset = offset_past(res, offset);
                    ssa.nodes[node].insts.push(inst);
                    // A move renames.
                    if let Residual::ExecWindow(w) = res && w.name() == "Move" {
                        let Inst { uses, defs, .. } = &ssa.insts[inst];
                        classes.union(uses[0], defs[0].1);
                    }
                    for &(var, value) in &ssa.insts[inst].defs.clone() {
                        current[var_index[&var]].push(value);
                    }
                    defined.extend(def_vars.iter().copied());
                    if !ends_segment(res) {
                        upsilons_at = ssa.nodes[node].insts.len();
                    }
                }
            }
            let mut upsilons = Vec::new();
            for &succ in &ssa.nodes[node].succs.clone() {
                for &var in &phis[succ] {
                    let value = *current[var].last().expect("a value for every variable");
                    upsilons.push(ssa.inst(JitResidual::Upsilon { phi: phi_values[succ][&var] }, vec![value], &[]));
                }
            }
            ssa.nodes[node].insts.splice(upsilons_at..upsilons_at, upsilons);
            pushed[node] = defined;
            walk.push((node, true));
            for &child in children[node].iter().rev() {
                walk.push((child, false));
            }
        }
        ssa.classes = classes.numbered(ssa.values.len());
        drop(stage);
        ssa
    }

    /// The value an instruction uses for the slot its residual's operand `slot` names.
    pub fn operand_use(&self, inst: InstId, slot: usize) -> Option<Value> {
        let inst = &self.insts[inst];
        let var = Var::Slot(slot.wrapping_add(inst.offset));
        inst.uses.iter().copied().find(|&value| self.values[value.0 as usize].1 == var)
    }

    /// Make instruction `at` `op`, using `uses`, in place: its definitions stay as they are. A
    /// `Nop` uses nothing. See `crate::ssa_passes`.
    pub fn become_op(&mut self, at: InstId, op: JitResidual, uses: Vec<Value>) {
        let inst = &mut self.insts[at];
        inst.uses = if matches!(op, JitResidual::Nop) { Vec::new() } else { uses };
        inst.op = op;
    }

    /// A value's e-class.
    pub fn class(&self, value: Value) -> EClass {
        self.classes[value.0 as usize]
    }

    /// Merge each pair of e-classes `same` names into one, numbered again: whether any two were
    /// apart.
    pub fn merge_classes(&mut self, same: &[(EClass, EClass)]) -> bool {
        let count = |classes: &[EClass]| classes.iter().map(|class| class.0 + 1).max().unwrap_or(0);
        let before = count(&self.classes);
        // Each e-class's first value stands for it.
        let mut first: HashMap<EClass, Value, FxBuildHasher> = HashMap::default();
        let mut classes = UnionFind::default();
        for (value, &class) in self.classes.iter().enumerate() {
            let value = Value(value as u32);
            classes.union(*first.entry(class).or_insert(value), value);
        }
        for (a, b) in same {
            classes.union(first[a], first[b]);
        }
        self.classes = classes.numbered(self.values.len());
        count(&self.classes) != before
    }

    /// Append an instruction defining a new value of each of `defs`.
    fn inst(&mut self, op: JitResidual, uses: Vec<Value>, defs: &[usize]) -> InstId {
        let id = self.insts.len();
        let defs = defs.iter().map(|&var| {
            self.values.push((id, self.vars[var]));
            (self.vars[var], Value(self.values.len() as u32 - 1))
        }).collect();
        self.insts.push(Inst { op, uses, defs, offset: 0 });
        id
    }

    /// Whether node `a` dominates node `b`.
    pub fn dominates(&self, a: NodeId, mut b: NodeId) -> bool {
        loop {
            if a == b {
                return true;
            }
            if b == START {
                return false;
            }
            b = self.idom[b];
        }
    }

    /// Each Phi's Upsilons, by the Phi's value.
    pub fn upsilons(&self) -> HashMap<Value, Vec<InstId>, FxBuildHasher> {
        let mut upsilons: HashMap<Value, Vec<InstId>, FxBuildHasher> = HashMap::default();
        for (id, inst) in self.insts.iter().enumerate() {
            if let Some(phi) = inst.op.upsilon_phi() {
                upsilons.entry(phi).or_default().push(id);
            }
        }
        upsilons
    }

    /// Check the invariants of the form: each use dominated by its definition, each Phi stored
    /// into, each Upsilon storing into a Phi, and the state used by whatever defines it.
    pub fn verify(&self) {
        let mut at = vec![(usize::MAX, 0); self.insts.len()];
        for (node, n) in self.nodes.iter().enumerate() {
            for (i, &inst) in n.insts.iter().enumerate() {
                assert_eq!(at[inst].0, usize::MAX, "instruction {inst} in two nodes");
                at[inst] = (node, i);
            }
        }
        // Each node's interval in a walk of the dominator tree: a node dominates those within its own.
        let mut children = vec![Vec::new(); self.nodes.len()];
        for node in 1..self.nodes.len() {
            children[self.idom[node]].push(node);
        }
        let (mut enter, mut exit) = (vec![0; self.nodes.len()], vec![0; self.nodes.len()]);
        let (mut clock, mut walk) = (0, vec![(START, false)]);
        while let Some((node, done)) = walk.pop() {
            clock += 1;
            if done {
                exit[node] = clock;
                continue;
            }
            enter[node] = clock;
            walk.push((node, true));
            walk.extend(children[node].iter().map(|&child| (child, false)));
        }
        for (id, inst) in self.insts.iter().enumerate() {
            let (node, i) = at[id];
            assert_ne!(node, usize::MAX, "instruction {id} in no node");
            for &value in &inst.uses {
                let (def_node, def_i) = at[self.values[value.0 as usize].0];
                let dominated = if def_node == node { def_i < i } else { enter[def_node] < enter[node] && exit[node] < exit[def_node] };
                assert!(dominated, "{value}, used by {} in node {node}, isn't dominated by its definition in node {def_node}", inst.op);
            }
            if let Some(phi) = inst.op.upsilon_phi() {
                assert!(self.insts[self.values[phi.0 as usize].0].op.is_phi(), "{} stores into {phi}, not a Phi", inst.op);
            }
            let defines_state = inst.defs.iter().any(|&(var, _)| var == Var::State);
            if defines_state && !matches!(inst.op, JitResidual::Phi(_) | JitResidual::Incoming(_)) {
                assert!(inst.uses.iter().any(|&value| self.values[value.0 as usize].1 == Var::State), "{} defines the state without using it", inst.op);
            }
        }
        let upsilons = self.upsilons();
        for inst in &self.insts {
            if inst.op.is_phi() {
                assert!(upsilons.contains_key(&inst.defs[0].1), "{} stored into by no Upsilon", inst.defs[0].1);
            }
        }
    }
}

/// Rewrites of a graph's residuals, held until a rebuild applies them all in one forward walk.
/// See docs/jit-ssa-rewriter.md.
#[derive(Default)]
pub struct Rewriter {
    /// The residuals inserted before each instruction, in the order they were inserted.
    before: HashMap<InstId, Vec<Residual>, FxBuildHasher>,
    replaced: HashMap<InstId, JitResidual, FxBuildHasher>,
}

impl Rewriter {
    /// Insert `res` before instruction `at`, after what was inserted there already. A guard goes
    /// in with its side exit, by `insert_guard_before`.
    pub fn insert_before(&mut self, at: InstId, res: Residual) {
        assert!(!is_guard(&res), "a guard inserted without its side exit: {res}");
        self.before.entry(at).or_default().push(res);
    }

    /// Insert `guard` and its side exit `exit` before instruction `at`.
    pub fn insert_guard_before(&mut self, at: InstId, guard: Residual, exit: Residual) {
        assert!(is_guard(&guard), "not a guard: {guard}");
        self.before.entry(at).or_default().extend([guard, exit]);
    }

    /// Replace instruction `at` with `op`: a residual, or `Nop` to remove it.
    pub fn replace(&mut self, at: InstId, op: JitResidual) {
        assert!(matches!(op, JitResidual::Residual(_) | JitResidual::Nop), "a residual or a Nop, not {op}");
        self.replaced.insert(at, op);
    }

    pub fn remove(&mut self, at: InstId) {
        self.replace(at, JitResidual::Nop);
    }

    /// Remove the guard `at` and its side exit, `exit`.
    pub fn remove_guard(&mut self, at: InstId, exit: InstId) {
        self.remove(at);
        self.remove(exit);
    }

    /// Whether it holds no rewrite.
    pub fn is_empty(&self) -> bool {
        self.before.is_empty() && self.replaced.is_empty()
    }
}

impl Ssa {
    /// The graph `rewriter`'s rewrites make of this one: the region's blocks rewritten in one walk
    /// forward from its entry, then built again. A block the walk doesn't reach is dropped. See
    /// docs/jit-ssa-rewriter.md.
    pub fn rebuild(&self, rewriter: &Rewriter) -> Ssa {
        // Each block's residual instructions, in order.
        let mut of_block: HashMap<BlockId, Vec<InstId>, FxBuildHasher> = HashMap::default();
        for n in &self.nodes {
            if let NodeKind::Ebb(Ebb { block, .. }) = n.kind {
                let insts = of_block.entry(block).or_default();
                insts.extend(n.insts.iter().copied().filter(|&inst| matches!(self.insts[inst].op, JitResidual::Residual(_))));
            }
        }
        for at in rewriter.before.keys().chain(rewriter.replaced.keys()) {
            assert!(matches!(self.insts[*at].op, JitResidual::Residual(_)), "a rewrite of {}, not a residual", self.insts[*at].op);
        }
        let info: HashMap<BlockId, &BlockInfo, FxBuildHasher> = self.blocks.iter().map(|block| (block.id, block)).collect();
        let entry = self.blocks[0].clone();
        let mut rewritten: Vec<(BlockInfo, Vec<Residual>)> = Vec::new();
        let mut seen: HashSet<BlockId, FxBuildHasher> = HashSet::default();
        seen.insert(entry.id);
        let mut work = std::collections::VecDeque::from([entry]);
        while let Some(block) = work.pop_front() {
            let insts = &of_block[&block.id];
            let mut residuals = Vec::with_capacity(insts.len());
            for (i, &inst) in insts.iter().enumerate() {
                let JitResidual::Residual(old) = &self.insts[inst].op else { unreachable!() };
                let side_exit = i > 0 && insts.get(i - 1).is_some_and(|&prev| matches!(&self.insts[prev].op, JitResidual::Residual(res) if is_guard(res)));
                assert!(!side_exit || !rewriter.before.contains_key(&inst), "an insertion before a guard's side exit: {old}");
                residuals.extend(rewriter.before.get(&inst).into_iter().flatten().cloned());
                match rewriter.replaced.get(&inst) {
                    None => residuals.push(old.clone()),
                    Some(JitResidual::Residual(new)) => {
                        assert!(is_guard(old) || !is_guard(new), "{old} replaced by a guard, {new}: insert the guard with its side exit");
                        if is_guard(old) && !is_guard(new) {
                            assert!(matches!(insts.get(i + 1).and_then(|exit| rewriter.replaced.get(exit)), Some(JitResidual::Nop)), "{old} replaced by {new}, its side exit kept");
                        }
                        residuals.push(new.clone());
                    }
                    Some(_) => {
                        if is_guard(old) {
                            assert!(matches!(insts.get(i + 1).and_then(|exit| rewriter.replaced.get(exit)), Some(JitResidual::Nop)), "{old} removed, its side exit kept");
                        }
                    }
                }
            }
            residuals.truncate(runs_to(&residuals));
            let last = residuals.last().unwrap_or_else(|| panic!("block {} rewritten to nothing", block.id.0));
            assert!(!is_guard(last), "block {} ends in a guard", block.id.0);
            let mut offset = block.offset;
            for res in &residuals {
                offset = offset_past(res, offset);
                for target in jump_targets(res) {
                    if let Some(&target) = info.get(&target) && seen.insert(target.id) {
                        work.push_back(BlockInfo { offset, ..target.clone() });
                    }
                }
            }
            rewritten.push((block, residuals));
        }
        let blocks: Vec<RegionBlock> = rewritten
            .iter()
            .map(|(block, residuals)| RegionBlock { id: block.id, pc: block.pc, residuals, offset: block.offset, equal: block.equal.clone() })
            .collect();
        Ssa::build(&blocks)
    }
}

/// A cycle of a graph's nodes: a strongly connected component with an edge inside it. Its entries
/// are the edges into it from outside; its header, if they all reach one node, is that node, which
/// then dominates every node of it.
#[derive(Debug, Clone)]
pub struct Cycle {
    pub nodes: BTreeSet<NodeId>,
    pub entries: Vec<(NodeId, NodeId)>,
    pub header: Option<NodeId>,
}

impl Ssa {
    /// The graph's cycles.
    pub fn cycles(&self) -> Vec<Cycle> {
        // Kosaraju: nodes by when a walk along successors finishes them, then each component
        // walking predecessors in the reverse of that order.
        let n = self.nodes.len();
        let mut finished = Vec::with_capacity(n);
        let mut seen = vec![false; n];
        for root in 0..n {
            if seen[root] {
                continue;
            }
            seen[root] = true;
            let mut stack = vec![(root, 0)];
            while let Some((node, next)) = stack.last_mut() {
                let node = *node;
                match self.nodes[node].succs.get(*next) {
                    Some(&succ) => {
                        *next += 1;
                        if !seen[succ] {
                            seen[succ] = true;
                            stack.push((succ, 0));
                        }
                    }
                    None => {
                        finished.push(node);
                        stack.pop();
                    }
                }
            }
        }
        let mut component = vec![usize::MAX; n];
        let mut cycles = Vec::new();
        for &root in finished.iter().rev() {
            if component[root] != usize::MAX {
                continue;
            }
            let mut nodes = BTreeSet::new();
            let mut work = vec![root];
            component[root] = root;
            while let Some(node) = work.pop() {
                nodes.insert(node);
                for &pred in &self.nodes[node].preds {
                    if component[pred] == usize::MAX {
                        component[pred] = root;
                        work.push(pred);
                    }
                }
            }
            let cyclic = nodes.len() > 1 || self.nodes[root].succs.contains(&root);
            if !cyclic {
                continue;
            }
            let entries: Vec<(NodeId, NodeId)> = nodes
                .iter()
                .flat_map(|&node| self.nodes[node].preds.iter().filter(|pred| !nodes.contains(pred)).map(move |&pred| (pred, node)))
                .collect();
            let header = entries.first().map(|&(_, header)| header).filter(|&header| entries.iter().all(|&(_, to)| to == header));
            cycles.push(Cycle { nodes, entries, header });
        }
        cycles
    }

    /// `value`, through the identities naming it.
    pub fn through_identity(&self, mut value: Value) -> Value {
        while let inst @ Inst { op: JitResidual::Identity, .. } = &self.insts[self.values[value.0 as usize].0] {
            value = inst.uses[0];
        }
        value
    }

    /// The node an instruction is in.
    pub fn node_of(&self, inst: InstId) -> NodeId {
        self.nodes.iter().position(|n| n.insts.contains(&inst)).expect("an instruction in a node")
    }

    /// Where an instruction goes at the end of `node`: before the residual ending it, if one does.
    fn end_of(&self, node: NodeId) -> usize {
        let insts = &self.nodes[node].insts;
        match insts.last() {
            Some(&last) if matches!(&self.insts[last].op, JitResidual::Residual(res) if ends_segment(res)) => insts.len() - 1,
            _ => insts.len(),
        }
    }

    /// The node code on the edge from `from` to `to` goes in: `from` itself if it has no other
    /// successor, else a block on the edge, made if it isn't already.
    fn edge_node(&mut self, from: NodeId, to: NodeId) -> NodeId {
        if self.nodes[from].succs.len() == 1 {
            return from;
        }
        // The edge's label stays on `from`'s edge, now into the block.
        let edge = self.nodes.len();
        self.nodes.push(Node { kind: NodeKind::Edge { from, to }, insts: Vec::new(), succs: vec![to], labels: vec![String::new()], preds: vec![from] });
        let succ = self.nodes[from].succs.iter().position(|&succ| succ == to).expect("an edge");
        self.nodes[from].succs[succ] = edge;
        let pred = self.nodes[to].preds.iter().position(|&pred| pred == from).unwrap();
        self.nodes[to].preds[pred] = edge;
        self.idom.push(from);
        edge
    }

    /// The value the edge into `cycle`'s header from `pred` gives `value`, an operand of an
    /// instruction invariant in it: a Phi of the header, what the edge stores into it, else itself.
    pub fn on_entry(&self, value: Value, pred: NodeId, cycle: &Cycle) -> Value {
        let header = cycle.header.expect("a cycle with a header");
        let source = self.through_identity(value);
        let def = self.values[source.0 as usize].0;
        if !(self.insts[def].op.is_phi() && self.nodes[header].insts.contains(&def)) {
            return value;
        }
        // An edge's Upsilons are in its source, or in the node the edge's block is on.
        let mut at = pred;
        loop {
            let stored = self.nodes[at].insts.iter().find(|&&inst| self.insts[inst].op.upsilon_phi() == Some(source));
            if let Some(&upsilon) = stored {
                return self.insts[upsilon].uses[0];
            }
            match self.nodes[at].kind {
                NodeKind::Edge { from, .. } => at = from,
                _ => panic!("no Upsilon into {source} on the edge from n{pred}"),
            }
        }
    }

    /// Hoist instruction `at`, invariant in `cycle`, out of it: a copy of it on each edge entering
    /// it, the copies merged by a new Phi of its header, which the cycle's own edges into the
    /// header store again, and `at` that Phi's identity. See `crate::ssa_passes::licm`.
    pub fn hoist(&mut self, at: InstId, cycle: &Cycle) {
        let header = cycle.header.expect("a cycle with a header");
        let Inst { op, uses, defs, offset } = self.insts[at].clone();
        let [(var, old)] = defs[..] else { panic!("hoisting an instruction of one output") };
        let var_index = self.vars.iter().position(|&v| v == var).expect("a variable");
        let phi = self.inst(JitResidual::Phi(var), Vec::new(), &[var_index]);
        self.nodes[header].insts.insert(0, phi);
        let merged = self.insts[phi].defs[0].1;
        for &(pred, _) in &cycle.entries {
            let copied = uses.iter().map(|&value| self.on_entry(value, pred, cycle)).collect();
            let node = self.edge_node(pred, header);
            let copy = self.inst(op.clone(), copied, &[var_index]);
            self.insts[copy].offset = offset;
            let upsilon = self.inst(JitResidual::Upsilon { phi: merged }, vec![self.insts[copy].defs[0].1], &[]);
            let end = self.end_of(node);
            self.nodes[node].insts.splice(end..end, [copy, upsilon]);
        }
        for pred in self.nodes[header].preds.clone() {
            if cycle.nodes.contains(&pred) {
                let upsilon = self.inst(JitResidual::Upsilon { phi: merged }, vec![merged], &[]);
                let end = self.end_of(pred);
                self.nodes[pred].insts.insert(end, upsilon);
            }
        }
        self.insts[at].op = JitResidual::Identity;
        self.insts[at].uses = vec![merged];
        // Each new value an e-class of its own, then the hoisted value the Phi's.
        let mut next = self.classes.iter().map(|class| class.0 + 1).max().unwrap_or(0);
        while self.classes.len() < self.values.len() {
            self.classes.push(EClass(next));
            next += 1;
        }
        self.merge_classes(&[(self.class(old), self.class(merged))]);
    }
}

/// A stage of building a graph, a span of the trace, which ends as the next starts or when it is
/// dropped: `ssa-graph phases` times them.
struct Stage {
    #[cfg(feature = "tracing")]
    name: &'static str,
}

impl Stage {
    fn new(name: &'static str) -> Self {
        #[cfg(feature = "tracing")]
        crate::tracing::begin("ssa", name, &[]);
        let _ = name;
        Stage {
            #[cfg(feature = "tracing")]
            name,
        }
    }

    fn next(&mut self, name: &'static str) {
        #[cfg(feature = "tracing")]
        {
            crate::tracing::end("ssa", self.name, &[]);
            crate::tracing::begin("ssa", name, &[]);
            self.name = name;
        }
        let _ = name;
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        #[cfg(feature = "tracing")]
        crate::tracing::end("ssa", self.name, &[]);
    }
}

/// How many graphs have been traced, which numbers the next.
#[cfg(feature = "tracing")]
static TRACED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

impl Ssa {
    /// Trace the graph as `pass` left it, for the region `region` of the function at `line`: a
    /// `rebuild` event, then each node and instruction. A region's graphs, one per pass, follow
    /// each other in the trace (`tools/ssa_graph.py`).
    #[cfg(feature = "tracing")]
    pub fn trace(&self, region: u64, pass: &str, line: usize) {
        use crate::tracing::instant;
        let graph = TRACED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let entry = self.exposed[0].0;
        instant("ssa", "rebuild", &[
            ("graph", graph.into()),
            ("region", region.into()),
            ("pass", pass.into()),
            ("line", line.into()),
            ("entry", entry.into()),
            ("nodes", self.nodes.len().into()),
            ("insts", self.insts.len().into()),
        ]);
        let list = |values: &mut dyn Iterator<Item = String>| values.collect::<Vec<_>>().join(" ");
        for (node, n) in self.nodes.iter().enumerate() {
            let (kind, block, start, end) = match n.kind {
                NodeKind::Start => ("start", 0, 0, 0),
                NodeKind::Entry(block) => ("entry", block.0, 0, 0),
                NodeKind::Exit(block) => ("exit", block.0, 0, 0),
                NodeKind::Edge { from, to } => ("edge", 0, from, to),
                NodeKind::Ebb(Ebb { block, start, end }) => ("ebb", block.0, start, end),
            };
            let succs = list(&mut n.succs.iter().map(|succ| succ.to_string()));
            let labels = list(&mut n.labels.iter().map(|label| if label.is_empty() { "-".to_string() } else { label.clone() }));
            let bailout = matches!(n.kind, NodeKind::Exit(_))
                || n.insts.iter().any(|&inst| matches!(&self.insts[inst].op, JitResidual::Residual(res) if bails_out(res)));
            instant("ssa", "node", &[
                ("graph", graph.into()),
                ("node", node.into()),
                ("kind", kind.into()),
                ("block", block.into()),
                ("start", start.into()),
                ("end", end.into()),
                ("idom", self.idom[node].into()),
                ("succs", succs.as_str().into()),
                ("labels", labels.as_str().into()),
                ("bailout", (bailout as u64).into()),
            ]);
            for (index, &inst) in n.insts.iter().enumerate() {
                let inst = &self.insts[inst];
                let defs = list(&mut inst.defs.iter().map(|&(var, value)| format!("{value}={}:{var}", self.class(value))));
                let uses = list(&mut inst.uses.iter().map(|value| value.to_string()));
                let op = inst.op.to_string();
                instant("ssa", "inst", &[
                    ("graph", graph.into()),
                    ("node", node.into()),
                    ("position", index.into()),
                    ("defs", defs.as_str().into()),
                    ("op", op.as_str().into()),
                    ("uses", uses.as_str().into()),
                ]);
            }
        }
    }
}

/// A union-find over a graph's values, which grows as values are defined.
#[derive(Default)]
struct UnionFind {
    parent: Vec<u32>,
}

impl UnionFind {
    fn find(&mut self, value: Value) -> u32 {
        let mut at = value.0;
        while (at as usize) < self.parent.len() && self.parent[at as usize] != at {
            let up = self.parent[at as usize];
            self.parent[at as usize] = self.parent.get(up as usize).copied().unwrap_or(up);
            at = up;
        }
        at
    }

    fn union(&mut self, a: Value, b: Value) {
        let len = a.0.max(b.0) as usize + 1;
        while self.parent.len() < len {
            self.parent.push(self.parent.len() as u32);
        }
        let (a, b) = (self.find(a), self.find(b));
        self.parent[a.max(b) as usize] = a.min(b);
    }

    /// Each of `values` values' e-class, numbered densely in the order of each's first value.
    fn numbered(&mut self, values: usize) -> Vec<EClass> {
        let mut number: HashMap<u32, EClass, FxBuildHasher> = HashMap::default();
        (0..values as u32)
            .map(|value| {
                let root = self.find(Value(value));
                let next = EClass(number.len() as u32);
                *number.entry(root).or_insert(next)
            })
            .collect()
    }
}

/// Each node's immediate dominator, by Cooper, Harvey and Kennedy's iterative algorithm ("A Simple,
/// Fast Dominance Algorithm"). Every node is reachable from the start.
fn dominators(nodes: &[Node]) -> Vec<NodeId> {
    let mut order = Vec::with_capacity(nodes.len());
    let mut seen = vec![false; nodes.len()];
    let mut stack = vec![(START, 0)];
    seen[START] = true;
    while let Some((node, next)) = stack.last_mut() {
        let node = *node;
        match nodes[node].succs.get(*next) {
            Some(&succ) => {
                *next += 1;
                if !seen[succ] {
                    seen[succ] = true;
                    stack.push((succ, 0));
                }
            }
            None => {
                order.push(node);
                stack.pop();
            }
        }
    }
    assert_eq!(order.len(), nodes.len(), "every node reachable from the start");
    let mut rank = vec![0; nodes.len()];
    for (i, &node) in order.iter().enumerate() {
        rank[node] = i;
    }
    let mut idom = vec![usize::MAX; nodes.len()];
    idom[START] = START;
    let intersect = |idom: &[NodeId], mut a: NodeId, mut b: NodeId| {
        while a != b {
            while rank[a] < rank[b] {
                a = idom[a];
            }
            while rank[b] < rank[a] {
                b = idom[b];
            }
        }
        a
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &node in order.iter().rev().filter(|&&node| node != START) {
            let mut preds = nodes[node].preds.iter().copied().filter(|&p| idom[p] != usize::MAX);
            let first = preds.next().expect("a processed predecessor");
            let new = preds.fold(first, |dom, p| intersect(&idom, p, dom));
            if idom[node] != new {
                idom[node] = new;
                changed = true;
            }
        }
    }
    idom
}

/// Each node's dominance frontier.
fn frontiers(nodes: &[Node], idom: &[NodeId]) -> Vec<BTreeSet<NodeId>> {
    let mut frontiers = vec![BTreeSet::new(); nodes.len()];
    for (node, n) in nodes.iter().enumerate() {
        if n.preds.len() < 2 {
            continue;
        }
        for &pred in &n.preds {
            let mut runner = pred;
            while runner != idom[node] {
                frontiers[runner].insert(node);
                runner = idom[runner];
            }
        }
    }
    frontiers
}

impl std::fmt::Display for Ssa {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let list = |nodes: &[NodeId]| nodes.iter().map(|n| format!("n{n}")).collect::<Vec<_>>().join(" ");
        for (node, n) in self.nodes.iter().enumerate() {
            match n.kind {
                NodeKind::Start => write!(f, "n{node} start")?,
                NodeKind::Entry(block) => write!(f, "n{node} entry of block {}", block.0)?,
                NodeKind::Exit(block) => write!(f, "n{node} exit to block {}", block.0)?,
                NodeKind::Edge { from, to } => write!(f, "n{node} edge n{from} -> n{to}")?,
                NodeKind::Ebb(Ebb { block, start, end }) => write!(f, "n{node} block {} [{start}..{end})", block.0)?,
            }
            let succs = n.succs.iter().zip(&n.labels).map(|(succ, label)| if label.is_empty() { format!("n{succ}") } else { format!("n{succ}:{label}") });
            writeln!(f, " idom n{} <- [{}] -> [{}]", self.idom[node], list(&n.preds), succs.collect::<Vec<_>>().join(" "))?;
            for &inst in &n.insts {
                let inst = &self.insts[inst];
                let defs = inst.defs.iter().map(|&(var, value)| format!("{value}={}:{var}", self.class(value))).collect::<Vec<_>>().join(" ");
                let uses = inst.uses.iter().map(|value| value.to_string()).collect::<Vec<_>>().join(" ");
                writeln!(f, "    {defs}{}{} ({uses})", if defs.is_empty() { "" } else { " = " }, inst.op)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lboxed::LBoxed;
    use crate::specialize::{Specializer, ThunkRef};
    use crate::vm::{LType, RunState};
    use crate::window::{windowed, Window};
    use crate::Owner;
    use std::cell::RefCell;
    use std::rc::Rc;

    windowed!(Move, [], [], |owner, state, base| (a, out d) {
        *d = a;
    });
    windowed!(Bump, [], [], |owner, state, base| (inout a) {
        core::hint::black_box(a);
    });
    windowed!(writes Store, [], [], |owner, state, base| (a) {
        core::hint::black_box(a);
    });
    windowed!(reads Load, [], [], |owner, state, base| (out d) {
        *d = LBoxed::NIL;
    });

    fn exec(w: impl Window + 'static) -> Residual {
        Residual::ExecWindow(Rc::new(w))
    }

    fn thunk() -> Residual {
        Residual::Thunk(ThunkRef(Rc::new(RefCell::new(|_: &mut Specializer, _: &mut Owner, _: &mut RunState, _: usize| {}))))
    }

    fn guard(idx: usize) -> Residual {
        Residual::Guard { idx, expected: LType::Integer }
    }

    fn block(id: usize, residuals: &[Residual]) -> RegionBlock<'_> {
        RegionBlock { id: BlockId(id), pc: id, residuals, offset: 0, equal: Equal::from([]) }
    }

    /// A version whose context's slots have the classes `equal`.
    fn version<'a>(id: usize, residuals: &'a [Residual], equal: &[Option<u32>]) -> RegionBlock<'a> {
        RegionBlock { equal: Equal::from(equal), ..block(id, residuals) }
    }

    /// The node of the segment of `block` starting at `start`.
    fn segment(ssa: &Ssa, block: usize, start: usize) -> NodeId {
        ssa.nodes.iter().position(|n| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block) && ebb.start == start)).unwrap()
    }

    /// The instruction of the `nth` residual of a node.
    fn residual(ssa: &Ssa, node: NodeId, nth: usize) -> &Inst {
        ssa.nodes[node].insts.iter().map(|&i| &ssa.insts[i]).filter(|inst| matches!(inst.op, JitResidual::Residual(_))).nth(nth).unwrap()
    }

    /// The value of `var` an instruction uses.
    fn used(ssa: &Ssa, inst: &Inst, var: Var) -> Value {
        *inst.uses.iter().find(|&&value| ssa.values[value.0 as usize].1 == var).unwrap()
    }

    fn defined(inst: &Inst, var: Var) -> Value {
        inst.defs.iter().find(|&&(v, _)| v == var).unwrap().1
    }

    fn phi(ssa: &Ssa, node: NodeId, var: Var) -> Value {
        ssa.nodes[node].insts.iter().map(|&i| &ssa.insts[i]).find(|inst| matches!(inst.op, JitResidual::Phi(v) if v == var)).unwrap().defs[0].1
    }

    #[test]
    fn side_exit_sees_values_before_its_guard() {
        let residuals = [guard(0), thunk(), exec(Move::new(&[0, 1])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
        ssa.verify();
        let (pass, fail) = (segment(&ssa, 0, 2), segment(&ssa, 0, 1));
        assert!(!ssa.dominates(pass, fail));
        let moved = defined(residual(&ssa, pass, 0), Var::Slot(1));
        let entry = segment(&ssa, 0, 0);
        assert_eq!(used(&ssa, residual(&ssa, fail, 0), Var::Slot(1)), phi(&ssa, entry, Var::Slot(1)));
        assert_eq!(used(&ssa, residual(&ssa, pass, 1), Var::Slot(1)), moved);
    }

    #[test]
    fn loop_header_merges_its_back_edge() {
        let entry = [exec(Move::new(&[0, 1])), Residual::Jump(BlockId(1))];
        let body = [exec(Bump::new(&[1])), guard(1), thunk(), Residual::Jump(BlockId(1))];
        let ssa = Ssa::build(&[block(0, &entry), block(1, &body)]);
        ssa.verify();
        assert_eq!(ssa.exposed, vec![BlockId(0), BlockId(1)]);
        let header = segment(&ssa, 1, 0);
        let counter = phi(&ssa, header, Var::Slot(1));
        assert_eq!(used(&ssa, residual(&ssa, header, 0), Var::Slot(1)), counter);
        // Its virtual entry, the jump from the entry and the back edge store into it.
        let bumped = defined(residual(&ssa, header, 0), Var::Slot(1));
        let stored: Vec<Value> = ssa.upsilons()[&counter].iter().map(|&i| ssa.insts[i].uses[0]).collect();
        let moved = defined(residual(&ssa, segment(&ssa, 0, 0), 0), Var::Slot(1));
        assert_eq!(stored.len(), 3);
        assert!(stored.contains(&bumped) && stored.contains(&moved));
        // The back edge's Upsilons come before its jump.
        let back = segment(&ssa, 1, 3);
        let last = *ssa.nodes[back].insts.last().unwrap();
        assert!(matches!(ssa.insts[last].op, JitResidual::Residual(Residual::Jump(_))));
    }

    #[test]
    fn virtual_entry_stores_every_variable() {
        let residuals = [exec(Move::new(&[0, 3])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
        ssa.verify();
        assert_eq!(ssa.vars, vec![Var::Slot(0), Var::Slot(3), Var::State]);
        let entry = ssa.nodes.iter().position(|n| n.kind == NodeKind::Entry(BlockId(0))).unwrap();
        let ops: Vec<String> = ssa.nodes[entry].insts.iter().map(|&i| ssa.insts[i].op.to_string()).collect();
        assert_eq!(ops.iter().filter(|op| op.starts_with("incoming")).count(), 3);
        assert_eq!(ops.iter().filter(|op| op.starts_with("upsilon")).count(), 3);
    }

    #[test]
    fn state_orders_effects_and_bailouts() {
        let residuals = [exec(Store::new(&[0])), exec(Load::new(&[1])), exec(Move::new(&[1, 2])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
        ssa.verify();
        let node = segment(&ssa, 0, 0);
        let (store, load, moved, exit) = (residual(&ssa, node, 0), residual(&ssa, node, 1), residual(&ssa, node, 2), residual(&ssa, node, 3));
        let stored = defined(store, Var::State);
        assert_eq!(used(&ssa, store, Var::State), phi(&ssa, node, Var::State));
        assert_eq!(used(&ssa, load, Var::State), stored);
        assert!(load.defs.iter().all(|&(var, _)| var != Var::State));
        assert!(moved.uses.iter().all(|&value| ssa.values[value.0 as usize].1 != Var::State));
        assert_eq!(used(&ssa, exit, Var::State), stored);
        assert_eq!(exit.uses.len(), ssa.vars.len());
    }

    #[test]
    fn arrive_writes_only_the_results_it_pads() {
        let residuals = [exec(Move::new(&[0, 1])), Residual::Arrive { a: 2, c: 3 }, exec(Store::new(&[4])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
        ssa.verify();
        let node = segment(&ssa, 0, 0);
        let arrive = residual(&ssa, node, 1);
        let mut defined: Vec<Var> = arrive.defs.iter().map(|&(var, _)| var).collect();
        defined.sort();
        assert_eq!(defined, vec![Var::Slot(2), Var::Slot(3), Var::State]);
        // The slots below the call keep their values.
        let exit = residual(&ssa, node, 3);
        assert_eq!(used(&ssa, exit, Var::Slot(1)), self::defined(residual(&ssa, node, 0), Var::Slot(1)));
        // With C = 0 it keeps every result the callee returned, and touches nothing.
        let all = [Residual::Arrive { a: 2, c: 0 }, exec(Store::new(&[2])), thunk()];
        let ssa = Ssa::build(&[block(0, &all)]);
        let arrive = residual(&ssa, segment(&ssa, 0, 0), 0);
        assert!(arrive.defs.is_empty() && arrive.uses.is_empty());
    }

    #[test]
    fn lua_call_writes_its_frame_and_captured_slots_below() {
        // No cell is open onto slot 2, one below R(3).
        let mut apart = Slots::default();
        apart.insert(0);
        let call = Residual::LuaCall {
            entry: crate::specialize::CallEntry::Block(BlockId(9)),
            a: 3,
            b: 2,
            c: 2,
            stack: 4,
            vararg: false,
            callee: core::ptr::null(),
            apart: Rc::new(apart),
        };
        let residuals = [exec(Move::new(&[0, 1])), exec(Store::new(&[2])), call, exec(Store::new(&[5])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
        ssa.verify();
        assert_eq!(ssa.vars, [0, 1, 2, 3, 4, 5].map(Var::Slot).into_iter().chain([Var::State]).collect::<Vec<_>>());
        let call = residual(&ssa, segment(&ssa, 0, 0), 2);
        let vars = |values: &[Value]| values.iter().map(|&value| ssa.values[value.0 as usize].1).collect::<Vec<_>>();
        let defined: Vec<Var> = call.defs.iter().map(|&(var, _)| var).collect();
        assert_eq!(defined, [0, 1, 3, 4, 5].map(Var::Slot).into_iter().chain([Var::State]).collect::<Vec<_>>());
        assert_eq!(vars(&call.uses), [0, 1, 3, 4].map(Var::Slot).into_iter().chain([Var::State]).collect::<Vec<_>>());
    }

    #[test]
    fn unexposed_code_is_copied() {
        let entry = [Residual::Jump(BlockId(1))];
        let copied = [exec(Move::new(&[0, 1])), Residual::Jump(BlockId(2))];
        let exposed = [thunk()];
        let all = [&entry[..], &copied[..], &exposed[..]];
        let blocks = discover(BlockId(0), 0, |id| (id.0, all[id.0], Equal::from([])), |id| reach(false, id.0 != 0, id.0 == 2));
        assert_eq!(blocks.iter().map(|b| b.id).collect::<Vec<_>>(), vec![BlockId(0), BlockId(1)]);
        let ssa = Ssa::build(&blocks);
        ssa.verify();
        // The jump into the other region's exposed block is a bailout: an exit node using every
        // variable, after the jump.
        let node = segment(&ssa, 1, 0);
        assert!(residual(&ssa, node, 1).uses.is_empty());
        let exit = ssa.nodes.iter().position(|n| n.kind == NodeKind::Exit(BlockId(2))).unwrap();
        assert_eq!(ssa.nodes[node].succs, vec![exit]);
        let exit = &ssa.insts[ssa.nodes[exit].insts[0]];
        assert!(matches!(exit.op, JitResidual::Exit(BlockId(2))));
        assert_eq!(exit.uses.len(), ssa.vars.len());
        assert_eq!(used(&ssa, exit, Var::Slot(1)), defined(residual(&ssa, node, 0), Var::Slot(1)));
        assert_eq!(reach(true, false, false), Reach::Inside);
        assert_eq!(reach(false, false, false), Reach::Leaves);
    }

    /// A block's residual instructions, in order.
    fn insts_of(ssa: &Ssa, block: usize) -> Vec<InstId> {
        let in_block = |n: &&Node| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block));
        ssa.nodes.iter().filter(in_block).flat_map(|n| n.insts.iter().copied()).filter(|&i| matches!(ssa.insts[i].op, JitResidual::Residual(_))).collect()
    }

    /// A block's segments, by their residuals.
    fn segments(ssa: &Ssa, block: usize) -> Vec<(usize, usize)> {
        ssa.nodes.iter().filter_map(|n| match n.kind {
            NodeKind::Ebb(ebb) if ebb.block == BlockId(block) => Some((ebb.start, ebb.end)),
            _ => None,
        }).collect()
    }

    fn ops(ssa: &Ssa, block: usize) -> Vec<String> {
        insts_of(ssa, block).iter().map(|&i| ssa.insts[i].op.to_string()).collect()
    }

    fn blocks_of(ssa: &Ssa) -> Vec<usize> {
        ssa.blocks.iter().map(|block| block.id.0).collect()
    }

    fn guarded_block() -> [Residual; 5] {
        [exec(Move::new(&[0, 1])), guard(1), thunk(), exec(Move::new(&[1, 2])), thunk()]
    }

    #[test]
    fn insertion_lengthens_its_segment_and_moves_later_ones() {
        let residuals = guarded_block();
        let ssa = Ssa::build(&[block(0, &residuals)]);
        assert_eq!(segments(&ssa, 0), vec![(0, 2), (2, 3), (3, 5)]);
        let mut rewriter = Rewriter::default();
        rewriter.insert_before(insts_of(&ssa, 0)[0], exec(Move::new(&[0, 3])));
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(segments(&rebuilt, 0), vec![(0, 3), (3, 4), (4, 6)]);
        // The guard's side exit sees what the insertion defined.
        let insts = insts_of(&rebuilt, 0);
        let moved = defined(&rebuilt.insts[insts[0]], Var::Slot(3));
        assert_eq!(used(&rebuilt, &rebuilt.insts[insts[3]], Var::Slot(3)), moved);
    }

    #[test]
    fn inserted_guard_adds_segments() {
        let residuals = guarded_block();
        let ssa = Ssa::build(&[block(0, &residuals)]);
        let mut rewriter = Rewriter::default();
        rewriter.insert_guard_before(insts_of(&ssa, 0)[3], guard(2), thunk());
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(segments(&rebuilt, 0), vec![(0, 2), (2, 3), (3, 4), (4, 5), (5, 7)]);
        // The move past the new guard doesn't dominate its side exit.
        let (exit, after) = (segment(&rebuilt, 0, 4), segment(&rebuilt, 0, 5));
        assert!(!rebuilt.dominates(after, exit));
    }

    #[test]
    fn nop_removes_an_instruction() {
        let residuals = guarded_block();
        let ssa = Ssa::build(&[block(0, &residuals)]);
        let mut rewriter = Rewriter::default();
        rewriter.remove(insts_of(&ssa, 0)[3]);
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(segments(&rebuilt, 0), vec![(0, 2), (2, 3), (3, 4)]);
        assert!(rebuilt.insts.iter().all(|inst| !matches!(inst.op, JitResidual::Nop)));
        assert!(!rebuilt.vars.contains(&Var::Slot(2)));
    }

    #[test]
    fn removed_guard_drops_the_block_it_exited_to() {
        let entry = [guard(0), Residual::Jump(BlockId(1)), Residual::Jump(BlockId(2))];
        let (exited, passed) = ([thunk()], [thunk()]);
        let ssa = Ssa::build(&[block(0, &entry), block(1, &exited), block(2, &passed)]);
        assert_eq!(blocks_of(&ssa), vec![0, 1, 2]);
        let insts = insts_of(&ssa, 0);
        let mut rewriter = Rewriter::default();
        rewriter.remove_guard(insts[0], insts[1]);
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(blocks_of(&rebuilt), vec![0, 2]);
        assert!(segments(&rebuilt, 1).is_empty());
        assert_eq!(segments(&rebuilt, 0), vec![(0, 1)]);
    }

    #[test]
    fn redirected_jump_drops_the_block_it_reached() {
        let entry = [Residual::Jump(BlockId(1))];
        let middle = [exec(Move::new(&[0, 1])), Residual::Jump(BlockId(2))];
        let last = [thunk()];
        let ssa = Ssa::build(&[block(0, &entry), block(1, &middle), block(2, &last)]);
        let mut rewriter = Rewriter::default();
        rewriter.replace(insts_of(&ssa, 0)[0], JitResidual::Residual(Residual::Jump(BlockId(2))));
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(blocks_of(&rebuilt), vec![0, 2]);
        assert!(!rebuilt.vars.contains(&Var::Slot(1)));
    }

    #[test]
    fn code_past_a_rewritten_jump_is_dropped() {
        let residuals = [exec(Move::new(&[0, 1])), guard(1), Residual::Jump(BlockId(1)), exec(Move::new(&[1, 2])), thunk()];
        let others = [thunk()];
        let ssa = Ssa::build(&[block(0, &residuals), block(1, &others)]);
        let mut rewriter = Rewriter::default();
        rewriter.replace(insts_of(&ssa, 0)[0], JitResidual::Residual(Residual::Jump(BlockId(1))));
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(ops(&rebuilt, 0), vec!["jump(1)".to_string()]);
        assert_eq!(blocks_of(&rebuilt), vec![0, 1]);
    }

    #[test]
    fn insertions_before_one_instruction_keep_their_order() {
        let residuals = [exec(Move::new(&[0, 1])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
        let at = insts_of(&ssa, 0)[0];
        let mut rewriter = Rewriter::default();
        rewriter.insert_before(at, exec(Move::new(&[0, 5])));
        rewriter.insert_before(at, exec(Move::new(&[5, 6])));
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        let insts = insts_of(&rebuilt, 0);
        assert_eq!(used(&rebuilt, &rebuilt.insts[insts[1]], Var::Slot(5)), defined(&rebuilt.insts[insts[0]], Var::Slot(5)));
        assert_eq!(segments(&rebuilt, 0), vec![(0, 4)]);
    }

    #[test]
    #[should_panic(expected = "an insertion before a guard's side exit")]
    fn insertion_before_a_side_exit_is_refused() {
        let residuals = guarded_block();
        let ssa = Ssa::build(&[block(0, &residuals)]);
        let mut rewriter = Rewriter::default();
        rewriter.insert_before(insts_of(&ssa, 0)[2], exec(Move::new(&[0, 3])));
        ssa.rebuild(&rewriter);
    }

    #[test]
    #[should_panic(expected = "its side exit kept")]
    fn guard_removed_without_its_side_exit_is_refused() {
        let residuals = guarded_block();
        let ssa = Ssa::build(&[block(0, &residuals)]);
        let mut rewriter = Rewriter::default();
        rewriter.remove(insts_of(&ssa, 0)[1]);
        ssa.rebuild(&rewriter);
    }

    #[test]
    #[should_panic(expected = "insert the guard with its side exit")]
    fn residual_replaced_by_a_guard_is_refused() {
        let residuals = guarded_block();
        let ssa = Ssa::build(&[block(0, &residuals)]);
        let mut rewriter = Rewriter::default();
        rewriter.replace(insts_of(&ssa, 0)[0], JitResidual::Residual(guard(0)));
        ssa.rebuild(&rewriter);
    }

    #[test]
    #[should_panic(expected = "without its side exit")]
    fn guard_inserted_alone_is_refused() {
        Rewriter::default().insert_before(0, guard(0));
    }

    #[test]
    fn move_shares_its_source_eclass_and_an_output_starts_its_own() {
        let residuals = [exec(Move::new(&[0, 1])), exec(Bump::new(&[0])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
        ssa.verify();
        let node = segment(&ssa, 0, 0);
        let incoming = phi(&ssa, node, Var::Slot(0));
        let moved = defined(residual(&ssa, node, 0), Var::Slot(1));
        assert_eq!(ssa.class(moved), ssa.class(incoming));
        let bumped = defined(residual(&ssa, node, 1), Var::Slot(0));
        assert_ne!(ssa.class(bumped), ssa.class(incoming));
    }

    #[test]
    fn version_unions_its_equal_slots_at_its_offset() {
        let residuals = [exec(Store::new(&[0])), exec(Store::new(&[1])), exec(Store::new(&[2])), thunk()];
        let entry = RegionBlock { offset: 2, ..version(0, &residuals, &[Some(0), Some(0), Some(1)]) };
        let ssa = Ssa::build(&[entry]);
        ssa.verify();
        let node = segment(&ssa, 0, 0);
        let (a, b, c) = (phi(&ssa, node, Var::Slot(2)), phi(&ssa, node, Var::Slot(3)), phi(&ssa, node, Var::Slot(4)));
        assert_eq!(ssa.class(a), ssa.class(b));
        assert_ne!(ssa.class(a), ssa.class(c));
        // The virtual entry's Incomings too: every jump in delivers the equal slots as one value.
        let entry = ssa.nodes.iter().position(|n| n.kind == NodeKind::Entry(BlockId(0))).unwrap();
        let incoming = |var: Var| ssa.nodes[entry].insts.iter().map(|&i| &ssa.insts[i]).find(|inst| matches!(inst.op, JitResidual::Incoming(v) if v == var)).unwrap().defs[0].1;
        assert_eq!(ssa.class(incoming(Var::Slot(2))), ssa.class(incoming(Var::Slot(3))));
        assert_ne!(ssa.class(incoming(Var::Slot(2))), ssa.class(incoming(Var::Slot(4))));
    }

    #[test]
    fn subblock_unions_nothing() {
        let residuals = [exec(Store::new(&[0])), exec(Store::new(&[1])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
        let node = segment(&ssa, 0, 0);
        assert_ne!(ssa.class(phi(&ssa, node, Var::Slot(0))), ssa.class(phi(&ssa, node, Var::Slot(1))));
    }

    /// A diamond: block 0 branches to 1 and 2, which each load slot 1 and copy it to slot 2, and
    /// meet at 3, a version whose context's slots have the classes `merge`.
    fn diamond(merge: &[Option<u32>], check: impl Fn(&Ssa)) {
        let entry = [guard(0), Residual::Jump(BlockId(1)), Residual::Jump(BlockId(2))];
        let left = [exec(Load::new(&[1])), exec(Move::new(&[1, 2])), Residual::Jump(BlockId(3))];
        let right = [exec(Load::new(&[1])), exec(Move::new(&[1, 2])), Residual::Jump(BlockId(3))];
        let meet = [exec(Store::new(&[1])), exec(Store::new(&[2])), thunk()];
        let ssa = Ssa::build(&[block(0, &entry), block(1, &left), block(2, &right), version(3, &meet, merge)]);
        ssa.verify();
        check(&ssa);
    }

    #[test]
    fn merge_keeps_its_phi_apart_from_its_arguments() {
        diamond(&[], |ssa| {
            let (left, right) = (defined(residual(ssa, segment(ssa, 1, 0), 0), Var::Slot(1)), defined(residual(ssa, segment(ssa, 2, 0), 0), Var::Slot(1)));
            let merged = phi(ssa, segment(ssa, 3, 0), Var::Slot(1));
            assert_ne!(ssa.class(left), ssa.class(right));
            assert_ne!(ssa.class(merged), ssa.class(left));
            assert_ne!(ssa.class(merged), ssa.class(right));
            // Unknown to the merge's context, the copies' Phi stays apart too.
            assert_ne!(ssa.class(merged), ssa.class(phi(ssa, segment(ssa, 3, 0), Var::Slot(2))));
        });
    }

    #[test]
    fn merge_context_unions_its_equal_phis() {
        diamond(&[None, Some(0), Some(0)], |ssa| {
            let meet = segment(ssa, 3, 0);
            let (loaded, copied) = (phi(ssa, meet, Var::Slot(1)), phi(ssa, meet, Var::Slot(2)));
            assert_eq!(ssa.class(loaded), ssa.class(copied));
            let left = defined(residual(ssa, segment(ssa, 1, 0), 0), Var::Slot(1));
            let right = defined(residual(ssa, segment(ssa, 2, 0), 0), Var::Slot(1));
            assert_ne!(ssa.class(left), ssa.class(right));
            assert_ne!(ssa.class(loaded), ssa.class(left));
            assert_ne!(ssa.class(loaded), ssa.class(right));
        });
    }
}
