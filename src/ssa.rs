//! A region's residuals in SSA form, with Phis and Upsilons. See Note [Region SSA] and
//! docs/jit-ssa.md.

use std::collections::{HashMap, VecDeque};
use std::ops::Range;

use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use crate::jit::{cell_homes, guarded_slot, inline_guard, inline_kills, inline_shift, is_guard, jump_targets, keeps_frame, offset_past, runs_to};
use crate::specialize::Residual;
use crate::vm::{BlockId, Location};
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
//
// The slots are memory, which the SSA versions. A residual with a window form runs on its operands
// wherever they are, so it is lifted to operate on vregs, values of no slot: a load of each slot it
// reads, then the op, defining a vreg for each slot it writes, then a store of each. Two vregs of
// one slot don't conflict, as only a store changes the slot. Any other residual, and an exit,
// observes the slots' memory itself. Merges are of memory only; a later pass forwards values
// through the stores and loads around them.
//
// A graph is arrays: its nodes in the order a walk from its start reaches them, each node's
// instructions contiguous, and each instruction's uses and definitions ranges of shared lists. It
// is built once from the region's residuals. A rewrite of it is a walk copying it into a new graph,
// rewriting as it goes, so nothing is edited in place and what the walk doesn't reach is gone. A
// value keeps naming what it named across the copy, so a rewrite must keep each use dominated by
// its definition: removing an edge always does, and an edge added must reach only what its source
// dominates or store into the Phis it reaches.

/// A variable: a slot of the region's frame, or its state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Var {
    Slot(usize),
    State,
    /// A vreg: a value no slot holds, which a lifted window op uses or defines.
    Reg,
}

impl std::fmt::Display for Var {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Var::Slot(slot) => write!(f, "s{slot}"),
            Var::State => write!(f, "state"),
            Var::Reg => write!(f, "r"),
        }
    }
}

/// The class of each of a block's frame's slots' values in its context, if it knows one: slots of
/// one class hold one value whenever the block is entered. None for a block that isn't a version.
pub type Equal = std::rc::Rc<[Option<u32>]>;

/// An SSA value, which one instruction defines.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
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
    /// A residual whose code records no location of its own.
    Residual(Residual),
    /// A residual whose code records its location, `at`: where the interpreter takes over when it
    /// bails out or traps. A pass rewrites one only by matching it as such.
    Bailing { res: Residual, at: Location },
    /// The variable's value as its virtual entry is entered.
    Incoming(Var),
    /// The variable's value its shadow variable holds.
    Phi(Var),
    /// Stores the value it uses into the shadow variable of `phi`, which it doesn't use.
    Upsilon { phi: Value },
    /// A bailout to the interpreter at `at`, using every variable: an edge leaving the region, or a
    /// thunk, whose code its forcing may later link in place of the exit, or a trip.
    Exit { at: Location, thunk: bool },
    /// Nothing: what a removed instruction is replaced by, which a rebuild drops.
    Nop,
    /// The value in the region's slot, as the memory it uses holds it: a vreg.
    Load(usize),
    /// The vreg it uses, stored into the region's slot: the slot's memory from here on.
    Store(usize),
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

    /// The residual it is, located or not.
    pub fn residual(&self) -> Option<&Residual> {
        match self {
            JitResidual::Residual(res) | JitResidual::Bailing { res, .. } => Some(res),
            _ => None,
        }
    }

    /// Whether it is code the region's residuals had: a residual, or an exit from one.
    pub fn is_residual(&self) -> bool {
        matches!(self, JitResidual::Residual(_) | JitResidual::Bailing { .. } | JitResidual::Exit { .. })
    }

    /// Whether it ends its node: control goes somewhere other than the instruction after it.
    fn ends_segment(&self) -> bool {
        matches!(self, JitResidual::Exit { .. }) || self.residual().is_some_and(ends_segment)
    }

    /// Whether it leaves the region, observing every slot's memory: an exit, or a residual that
    /// bails out (`bails_out`).
    pub fn leaves(&self) -> bool {
        match self {
            JitResidual::Exit { .. } => true,
            JitResidual::Residual(res) | JitResidual::Bailing { res, .. } => bails_out(res),
            _ => false,
        }
    }

    pub(crate) fn is_guard(&self) -> bool {
        self.residual().is_some_and(is_guard)
    }
}

impl std::fmt::Display for JitResidual {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            JitResidual::Residual(res) => write!(f, "{res}"),
            JitResidual::Bailing { res, at: Location(block, off) } => write!(f, "{res} @{}:{off}", block.0),
            JitResidual::Incoming(var) => write!(f, "incoming {var}"),
            JitResidual::Phi(var) => write!(f, "phi {var}"),
            JitResidual::Upsilon { phi } => write!(f, "upsilon ^{phi}"),
            JitResidual::Exit { at: Location(block, off), thunk: true } => write!(f, "thunk @{}:{off}", block.0),
            JitResidual::Exit { at: Location(block, off), thunk: false } => write!(f, "exit({}:{off})", block.0),
            JitResidual::Nop => write!(f, "nop"),
            JitResidual::Load(slot) => write!(f, "load s{slot}"),
            JitResidual::Store(slot) => write!(f, "store s{slot}"),
        }
    }
}

/// An instruction: what it does, in which node, the values it uses (a range of the graph's uses)
/// and those it defines (a range of its values, each of a variable).
#[derive(Debug, Clone)]
pub struct Inst {
    pub op: JitResidual,
    pub node: NodeId,
    pub uses: Range<u32>,
    pub defs: Range<u32>,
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

/// A node: its instructions, and its edges, ranges of the graph's lists.
#[derive(Debug, Clone)]
pub struct Node {
    pub kind: NodeKind,
    pub insts: Range<u32>,
    pub succs: Range<u32>,
    pub preds: Range<u32>,
}

/// An edge to a node, with its label as the `graph` feature labels edges: empty for none.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Edge {
    pub to: NodeId,
    pub label: &'static str,
}

/// A block of a region: its residuals that run, its frame's offset (`offset_past`) where it is
/// entered, its context's equal slots, and where each of its jumps' targets is, in order: the
/// region's block at that position, or none for one leaving the region.
#[derive(Debug, Clone)]
pub struct RegionBlock<'a> {
    pub id: BlockId,
    pub pc: usize,
    pub residuals: &'a [Residual],
    pub offset: usize,
    pub equal: Equal,
    pub targets: Vec<Option<usize>>,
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
/// reach without leaving, the entry first, each jump's targets their positions.
pub fn discover<'a>(
    entry: BlockId,
    offset: usize,
    block: impl Fn(BlockId) -> (usize, &'a [Residual], Equal),
    reach: impl Fn(BlockId) -> Reach,
) -> Vec<RegionBlock<'a>> {
    let region_block = |id: BlockId, offset: usize| {
        let (pc, residuals, equal) = block(id);
        RegionBlock { id, pc, residuals: &residuals[..runs_to(residuals)], offset, equal, targets: Vec::new() }
    };
    let mut blocks = vec![region_block(entry, offset)];
    let mut position: HashMap<BlockId, usize, FxBuildHasher> = HashMap::default();
    position.insert(entry, 0);
    let mut next = 0;
    while let Some(&RegionBlock { residuals, offset, .. }) = blocks.get(next) {
        let mut offset = offset;
        let mut targets = Vec::new();
        for res in residuals {
            offset = offset_past(res, offset);
            for target in jump_targets(res) {
                targets.push(match position.get(&target) {
                    Some(&at) => Some(at),
                    None if reach(target) == Reach::Inside => {
                        position.insert(target, blocks.len());
                        blocks.push(region_block(target, offset));
                        Some(blocks.len() - 1)
                    }
                    None => None,
                });
            }
        }
        blocks[next].targets = targets;
        next += 1;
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

/// A jump's, select's or branch's targets with their edges' labels, as the `graph` feature labels
/// them: a select's target's name, a branch's `hot` or `cold`, none for a jump.
fn labelled_targets(res: &Residual) -> SmallVec<[(BlockId, &'static str); 2]> {
    match res {
        Residual::Select(targets) => targets.iter().map(|&(name, target)| (target, name)).collect(),
        Residual::Branch { hot, cold } => smallvec::smallvec![(*hot, "hot"), (*cold, "cold")],
        res => jump_targets(res).into_iter().map(|target| (target, "")).collect(),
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
                Var::Reg => unreachable!("a vreg is no variable"),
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

    /// The variables it uses and defines, into `uses` and `defs` in order: each slot's variable
    /// is `slot_var`'s, of `vars` variables the last of which is the state.
    fn variables(&self, slot_var: &[Option<usize>; 256], vars: usize, uses: &mut Vec<usize>, defs: &mut Vec<usize>) {
        uses.clear();
        defs.clear();
        if self.opaque {
            uses.extend(0..vars);
            defs.extend(0..vars);
            return;
        }
        if self.bailout {
            uses.extend(0..vars);
            return;
        }
        let named = |slots: &Slots, into: &mut Vec<usize>| into.extend(slots.iter().filter_map(|slot| slot_var[slot]));
        let from = |start: Option<usize>, into: &mut Vec<usize>| {
            if let Some(start) = start {
                into.extend((start.min(256)..256).filter_map(|slot| slot_var[slot]));
            }
        };
        named(&self.reads, uses);
        named(&self.homes, uses);
        from(self.reads_from, uses);
        named(&self.writes, defs);
        from(self.writes_from, defs);
        if self.homes_written {
            named(&self.homes, defs);
        }
        if self.state.is_some() {
            uses.push(vars - 1);
        }
        if self.state.is_some_and(Access::writes) {
            defs.push(vars - 1);
        }
        for list in [uses, defs] {
            list.sort_unstable();
            list.dedup();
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

/// A residual's operands and how it accesses each, into `into`, if it has a window form: it runs
/// on its operands wherever they are, which lifting makes vregs. A window op that may reach the
/// whole frame hasn't one. See Note [Region SSA].
fn window_operands(res: &Residual, into: &mut Vec<(usize, Access)>) -> bool {
    into.clear();
    match res {
        Residual::ExecWindow(w) if w.memory() != Memory::Frame => into.extend(w.operands().iter().copied().zip(w.accesses().iter().copied())),
        Residual::Emit(e) => into.extend(e.operands().iter().copied().zip(e.accesses().iter().copied())),
        res if inline_guard(res) => into.push((guarded_slot(res), Access::Read)),
        _ => return false,
    }
    true
}

/// Where a lifted residual's instructions go: a graph being built, or a rewriter's insertions.
trait Emitter {
    /// The value variable `var` (its position among the graph's variables) holds here.
    fn current(&mut self, var: usize) -> Value;
    /// Emit an instruction at frame offset `offset`, defining a value of each of `defs`: their
    /// values.
    fn emit(&mut self, op: JitResidual, uses: &[Value], defs: &[Var], offset: usize) -> Range<u32>;
    /// Variable `var` holds `value` from here on.
    fn define(&mut self, var: usize, value: Value);
}

/// Buffers `lift` reuses.
#[derive(Default)]
struct Lift {
    operands: Vec<(usize, Access)>,
    use_vars: Vec<usize>,
    def_vars: Vec<usize>,
    uses: Vec<Value>,
    defs: Vec<Var>,
}

/// Whether a residual is a `Move`, `R(to) := R(from)`: a copy of one slot into another.
fn is_move(res: &Residual) -> bool {
    matches!(res, Residual::ExecWindow(w) if w.name() == "Move" && w.accesses() == [Access::Read, Access::Write])
}

/// Lift `res`, at frame offset `offset`, into `e`, the graph's variables `vars`, each slot's
/// `slot_var`'s. A residual with a window form is a load of each slot it reads, its op on the
/// loaded vregs, defining a vreg for each slot it writes, and a store of each of those, in order;
/// what it reaches otherwise, through cells and the state, it uses and defines itself. A move is
/// only its load and store, of the copy. Any other residual uses and defines its slots' memory. A
/// residual ending its segment is returned with its uses rather than emitted, as it goes after the
/// segment's Upsilons. See Note [Region SSA].
fn lift(e: &mut impl Emitter, res: &Residual, offset: usize, at: Option<Location>, slot_var: &[Option<usize>; 256], vars: &[Var], scratch: &mut Lift) -> Option<(JitResidual, Vec<Value>)> {
    let mut touched = touch(res, offset);
    let Lift { operands, use_vars, def_vars, uses, defs } = scratch;
    uses.clear();
    defs.clear();
    let var_of = |slot: usize| slot_var[slot].expect("a variable for each slot an operand names");
    if window_operands(res, operands) {
        for &(slot, access) in operands.iter().filter(|(_, access)| access.reads()) {
            let slot = slot.wrapping_add(offset);
            let memory = e.current(var_of(slot));
            uses.push(Value(e.emit(JitResidual::Load(slot), &[memory], &[Var::Reg], offset).start));
            let _ = access;
        }
        // Only what it reaches besides its operands is memory.
        touched.reads = Slots::default();
        touched.writes = Slots::default();
        defs.extend(operands.iter().filter(|(_, access)| access.writes()).map(|_| Var::Reg));
    } else {
        operands.clear();
    }
    if is_move(res) {
        let to = operands[1].0.wrapping_add(offset);
        let stored = e.emit(JitResidual::Store(to), &[uses[0]], &[Var::Slot(to)], offset).start;
        e.define(var_of(to), Value(stored));
        return None;
    }
    let outputs = defs.len();
    touched.variables(slot_var, vars.len(), use_vars, def_vars);
    for &var in use_vars.iter() {
        uses.push(e.current(var));
    }
    defs.extend(def_vars.iter().map(|&var| vars[var]));
    if ends_segment(res) {
        debug_assert!(defs.is_empty(), "a residual ending its segment defines a value: {res}");
        return Some((lifted(res, at), uses.clone()));
    }
    let values = e.emit(lifted(res, at), uses, defs, offset);
    for (value, &var) in values.clone().skip(outputs).zip(def_vars.iter()) {
        e.define(var, Value(value));
    }
    for (output, &(slot, _)) in values.zip(operands.iter().filter(|(_, access)| access.writes())) {
        let slot = slot.wrapping_add(offset);
        let stored = e.emit(JitResidual::Store(slot), &[Value(output)], &[Var::Slot(slot)], offset).start;
        e.define(var_of(slot), Value(stored));
    }
    None
}

/// Whether a residual's code records its own location: it isn't one of those that never do.
fn locates(res: &Residual) -> bool {
    !(inline_guard(res)
        || matches!(
            res,
            Residual::ExecWindow(_)
                | Residual::GuardDynamic(_)
                | Residual::Emit(_)
                | Residual::Guard { .. }
                | Residual::GuardWitness { .. }
                | Residual::EpochCheck { .. }
                | Residual::HashGuard { .. }
                | Residual::ReturnedFrom(_)
                | Residual::Arrive { .. }
                | Residual::Arrived { .. }
                | Residual::Jump(_)
                | Residual::Branch { .. }
                | Residual::Select(_)
                | Residual::Inline { .. }
                | Residual::Enter(_)
                | Residual::Leave(_)
                | Residual::InlineReturn { .. }
                | Residual::GC
                | Residual::TailCall { .. }
        ))
}

/// A residual as an instruction, at location `at`, which one recording its location must have: a
/// thunk or a trip an exit, one recording its location bailing, any other as it is.
fn lifted(res: &Residual, at: Option<Location>) -> JitResidual {
    let at = || at.unwrap_or_else(|| panic!("{res}, which records its location, lifted without one"));
    match res {
        Residual::Thunk(_) => JitResidual::Exit { at: at(), thunk: true },
        Residual::Tripped(_) => JitResidual::Exit { at: at(), thunk: false },
        res if locates(res) => JitResidual::Bailing { res: res.clone(), at: at() },
        res => JitResidual::Residual(res.clone()),
    }
}

/// The graph being built, as `lift` emits into it.
struct Building<'a> {
    graph: &'a mut Builder,
    current: &'a mut [Vec<Value>],
    pushed: &'a mut Vec<usize>,
}

impl Emitter for Building<'_> {
    fn current(&mut self, var: usize) -> Value {
        *self.current[var].last().expect("a value for every variable")
    }

    fn emit(&mut self, op: JitResidual, uses: &[Value], defs: &[Var], offset: usize) -> Range<u32> {
        let inst = self.graph.emit(op, uses.iter().copied(), defs.iter().copied());
        self.graph.insts[inst].offset = offset;
        self.graph.insts[inst].defs.clone()
    }

    fn define(&mut self, var: usize, value: Value) {
        self.current[var].push(value);
        self.pushed.push(var);
    }
}

/// A region's residuals in SSA form. See Note [Region SSA].
pub struct Ssa {
    pub nodes: Vec<Node>,
    pub insts: Vec<Inst>,
    /// Every instruction's uses, each's a range of it.
    pub uses: Vec<Value>,
    /// Each value's instruction and variable.
    pub values: Vec<(InstId, Var)>,
    /// Every node's successors, each's a range of it.
    pub edges: Vec<Edge>,
    /// Every node's predecessors, each's a range of it.
    pub preds: Vec<NodeId>,
    /// Each node's immediate dominator; the start's is itself.
    pub idom: Vec<NodeId>,
    /// The variables, in order: the stack slots, then the state.
    pub vars: Vec<Var>,
    /// The blocks other regions may enter: the entry and the loop headers.
    pub exposed: Vec<BlockId>,
}

const START: NodeId = 0;

/// A graph's arrays and a rebuild's, emptied, to build the next graph in: a rebuild fills one set
/// and gives back that of the graph it drained, so two sets take turns.
#[derive(Default)]
pub struct Buffers {
    nodes: Vec<Node>,
    insts: Vec<Inst>,
    uses: Vec<Value>,
    values: Vec<(InstId, Var)>,
    edges: Vec<Edge>,
    preds: Vec<NodeId>,
    /// A builder's edges as it makes them.
    made: Vec<(NodeId, NodeId, &'static str)>,
    /// A rebuild's: the old instructions' ops and which are Phis, each one's rewrite, and each old
    /// value's and node's new one.
    ops: Vec<JitResidual>,
    is_phi: Vec<bool>,
    actions: Vec<u32>,
    new_value: Vec<u32>,
    new_node: Vec<NodeId>,
}

/// A graph as it is emitted: a node's instructions all at once, its edges in any order.
#[derive(Default)]
struct Builder {
    nodes: Vec<Node>,
    insts: Vec<Inst>,
    uses: Vec<Value>,
    values: Vec<(InstId, Var)>,
    /// Each edge's source, target and label, in the order they were made.
    edges: Vec<(NodeId, NodeId, &'static str)>,
    /// The node being emitted.
    at: NodeId,
}

impl Builder {
    fn node(&mut self, kind: NodeKind) -> NodeId {
        self.nodes.push(Node { kind, insts: 0..0, succs: 0..0, preds: 0..0 });
        self.nodes.len() - 1
    }

    /// Emit `node`'s instructions from here on.
    fn begin(&mut self, node: NodeId) {
        self.at = node;
        let at = self.insts.len() as u32;
        self.nodes[node].insts = at..at;
    }

    fn end(&mut self) {
        self.nodes[self.at].insts.end = self.insts.len() as u32;
    }

    /// A value of `var`, its instruction emitted later.
    fn value(&mut self, var: Var) -> Value {
        self.values.push((usize::MAX, var));
        Value(self.values.len() as u32 - 1)
    }

    /// Emit an instruction defining a new value of each of `vars`.
    fn emit(&mut self, op: JitResidual, uses: impl IntoIterator<Item = Value>, vars: impl IntoIterator<Item = Var>) -> InstId {
        let id = self.insts.len();
        let from = self.uses.len() as u32;
        self.uses.extend(uses);
        let first = self.values.len() as u32;
        self.values.extend(vars.into_iter().map(|var| (id, var)));
        self.insts.push(Inst { op, node: self.at, uses: from..self.uses.len() as u32, defs: first..self.values.len() as u32, offset: 0 });
        id
    }

    /// Emit an instruction whose uses are those pushed onto the uses from `from` on, defining a new
    /// value of each of `vars`.
    fn emit_used(&mut self, op: JitResidual, from: u32, vars: impl IntoIterator<Item = Var>) -> InstId {
        let id = self.insts.len();
        let first = self.values.len() as u32;
        self.values.extend(vars.into_iter().map(|var| (id, var)));
        self.insts.push(Inst { op, node: self.at, uses: from..self.uses.len() as u32, defs: first..self.values.len() as u32, offset: 0 });
        id
    }

    /// Emit a Phi, or another instruction using nothing, defining `value`, made already.
    fn emit_defining(&mut self, op: JitResidual, value: Value) -> InstId {
        let id = self.insts.len();
        let at = self.uses.len() as u32;
        self.values[value.0 as usize].0 = id;
        self.insts.push(Inst { op, node: self.at, uses: at..at, defs: value.0..value.0 + 1, offset: 0 });
        id
    }

    fn edge(&mut self, from: NodeId, to: NodeId, label: &'static str) {
        self.edges.push((from, to, label));
    }

    /// Lay the edges out: each node's successors and predecessors ranges of two lists.
    fn lay_out(&mut self) -> (Vec<Edge>, Vec<NodeId>) {
        self.lay_out_into(Vec::new(), Vec::new())
    }

    /// `lay_out`, into `edges` and `preds`, emptied.
    fn lay_out_into(&mut self, mut edges: Vec<Edge>, mut preds: Vec<NodeId>) -> (Vec<Edge>, Vec<NodeId>) {
        let n = self.nodes.len();
        let (succ_start, order) = grouped(n, self.edges.iter().enumerate().map(|(i, &(from, _, _))| (from, i)));
        edges.clear();
        edges.extend(order.iter().map(|&i| Edge { to: self.edges[i].1, label: self.edges[i].2 }));
        let (pred_start, list) = grouped(n, order.iter().map(|&i| (self.edges[i].1, self.edges[i].0)));
        preds.clear();
        preds.extend_from_slice(&list);
        for (node, entry) in self.nodes.iter_mut().enumerate() {
            entry.succs = succ_start[node]..succ_start[node + 1];
            entry.preds = pred_start[node]..pred_start[node + 1];
        }
        (edges, preds)
    }
}

/// `pairs` grouped by their first, `keys` of them: where each key's start in the list of seconds,
/// and that list, each key's in the order given.
fn grouped(keys: usize, pairs: impl Iterator<Item = (usize, usize)> + Clone) -> (Vec<u32>, Vec<usize>) {
    let mut start = vec![0u32; keys + 1];
    for (key, _) in pairs.clone() {
        start[key + 1] += 1;
    }
    for key in 0..keys {
        start[key + 1] += start[key];
    }
    let mut fill = start.clone();
    let mut list = vec![0; start[keys] as usize];
    for (key, item) in pairs {
        list[fill[key] as usize] = item;
        fill[key] += 1;
    }
    (start, list)
}

/// A bit for each of a number of columns, for each row.
struct Bits {
    words: usize,
    bits: Vec<u64>,
}

impl Bits {
    fn new(rows: usize, columns: usize) -> Self {
        let words = columns.div_ceil(64).max(1);
        Bits { words, bits: vec![0; rows * words] }
    }

    fn get(&self, row: usize, column: usize) -> bool {
        self.bits[row * self.words + column / 64] & (1 << (column % 64)) != 0
    }

    /// Set the bit: whether it wasn't.
    fn set(&mut self, row: usize, column: usize) -> bool {
        let word = &mut self.bits[row * self.words + column / 64];
        let was = *word & (1 << (column % 64)) != 0;
        *word |= 1 << (column % 64);
        !was
    }

    /// A row's set columns, in order.
    fn row(&self, row: usize) -> impl Iterator<Item = usize> + '_ {
        self.bits[row * self.words..(row + 1) * self.words].iter().enumerate().flat_map(|(word, &bits)| {
            let mut bits = bits;
            std::iter::from_fn(move || {
                if bits == 0 {
                    return None;
                }
                let column = word * 64 + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                Some(column)
            })
        })
    }
}

impl Ssa {
    /// The SSA form of the region of `blocks`, the entry first, as `discover` finds them.
    pub fn build(blocks: &[RegionBlock]) -> Ssa {
        let mut stage = Stage::new("lift");
        // The exposed blocks: the entry and the targets of retreating edges. See Note [Region root].
        let mut block_succs: Vec<SmallVec<[usize; 2]>> = vec![SmallVec::new(); blocks.len()];
        let mut block_preds: Vec<SmallVec<[usize; 2]>> = vec![SmallVec::new(); blocks.len()];
        for (b, block) in blocks.iter().enumerate() {
            for &target in block.targets.iter().flatten() {
                if !block_succs[b].contains(&target) {
                    block_succs[b].push(target);
                    block_preds[target].push(b);
                }
            }
        }
        let walk = crate::trace::walk(&block_succs, &block_preds, |b| (blocks[b].pc, blocks[b].id.0));
        let mut exposed = vec![0];
        for &(_, header) in &walk.retreating {
            if !exposed.contains(&header) {
                exposed.push(header);
            }
        }

        // The nodes: the start, each exposed block's virtual entry, then each block's segments,
        // consecutive, with where each's frame is where it starts and what its residuals define.
        // What a residual touches is folded in as it is read, and never kept.
        let mut graph = Builder::default();
        graph.node(NodeKind::Start);
        let entries: Vec<NodeId> = exposed.iter().map(|&b| graph.node(NodeKind::Entry(blocks[b].id))).collect();
        // Each node's block, frame offset, and what it defines.
        let mut node_block = vec![usize::MAX; graph.nodes.len()];
        let mut node_offset = vec![0; graph.nodes.len()];
        let mut node_defs = vec![Defined::default(); graph.nodes.len()];
        let mut segments = Vec::with_capacity(blocks.len());
        // Every slot a residual names: the variables, with the state.
        let mut named = Slots::default();
        let mut starts = Vec::new();
        for (b, block) in blocks.iter().enumerate() {
            let residuals = block.residuals;
            starts.clear();
            starts.push(0);
            for (off, res) in residuals.iter().enumerate() {
                if ends_segment(res) {
                    starts.push(off + 1);
                }
                if is_guard(res) {
                    starts.push(off + 2);
                }
            }
            starts.retain(|&start| start < residuals.len());
            starts.dedup();
            segments.push(graph.nodes.len()..graph.nodes.len() + starts.len());
            let mut offset = block.offset;
            for (i, &start) in starts.iter().enumerate() {
                let end = starts.get(i + 1).copied().unwrap_or(residuals.len());
                graph.node(NodeKind::Ebb(Ebb { block: block.id, start, end }));
                node_block.push(b);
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

        // The edges. A block's segments are consecutive: a guard ending one fails to the next and
        // passes to the one after.
        for (&entry, &b) in entries.iter().zip(&exposed) {
            graph.edge(START, entry, "");
            graph.edge(entry, segments[b].start, "");
        }
        for (b, block) in blocks.iter().enumerate() {
            let mut targets = block.targets.iter();
            for node in segments[b].clone() {
                let NodeKind::Ebb(Ebb { end, .. }) = graph.nodes[node].kind else { unreachable!() };
                let last = &block.residuals[end - 1];
                if is_guard(last) {
                    // Failing to the residual after it, passing to the one after that.
                    for (step, label) in [(1, "fail"), (2, "pass")] {
                        if node + step < segments[b].end {
                            graph.edge(node, node + step, label);
                        }
                    }
                } else if ends_segment(last) {
                    for (target, label) in labelled_targets(last) {
                        let to = match targets.next().copied().flatten() {
                            Some(at) => segments[at].start,
                            None => {
                                node_block.push(usize::MAX);
                                node_offset.push(0);
                                node_defs.push(Defined::default());
                                graph.node(NodeKind::Exit(target))
                            }
                        };
                        graph.edge(node, to, label);
                    }
                } else if node + 1 < segments[b].end {
                    graph.edge(node, node + 1, "");
                }
            }
        }
        let n = graph.nodes.len();

        // The variables: every slot a residual names, then the state.
        let mut vars: Vec<Var> = named.iter().map(Var::Slot).collect();
        vars.push(Var::State);
        let mut slot_var = [None; 256];
        for (i, &var) in vars.iter().enumerate() {
            if let Var::Slot(slot) = var {
                slot_var[slot] = Some(i);
            }
        }

        stage.next("dominance");
        let (edges, preds) = graph.lay_out();
        let ranges: Vec<(Range<u32>, Range<u32>)> = graph.nodes.iter().map(|node| (node.succs.clone(), node.preds.clone())).collect();
        let succs = |node: NodeId| &edges[ranges[node].0.start as usize..ranges[node].0.end as usize];
        let preds_of = |node: NodeId| &preds[ranges[node].1.start as usize..ranges[node].1.end as usize];
        let idom = dominators(n, |node| succs(node).iter().map(|edge| edge.to), preds_of);
        let (frontier_start, frontier_list) = frontiers(n, preds_of, &idom);

        stage.next("phis");
        // Phis: one for every variable at each exposed block, and at the iterated dominance
        // frontier of each variable's definitions.
        let mut phis = Bits::new(n, vars.len());
        for &b in &exposed {
            (0..vars.len()).for_each(|var| _ = phis.set(segments[b].start, var));
        }
        let mut defines = vec![false; n];
        let mut work = Vec::new();
        for (var, &v) in vars.iter().enumerate() {
            defines.fill(false);
            work.clear();
            for node in 0..n {
                if entries.contains(&node) || node_defs[node].defines(v) || phis.get(node, var) {
                    defines[node] = true;
                    work.push(node);
                }
            }
            while let Some(node) = work.pop() {
                for &at in &frontier_list[frontier_start[node] as usize..frontier_start[node + 1] as usize] {
                    if phis.set(at, var) && !defines[at] {
                        defines[at] = true;
                        work.push(at);
                    }
                }
            }
        }
        // Each Phi's value, made before any Upsilon names it.
        let mut phi_value = vec![u32::MAX; n * vars.len()];
        for node in 0..n {
            for var in phis.row(node) {
                phi_value[node * vars.len() + var] = graph.value(vars[var]).0;
            }
        }

        stage.next("rename");
        // Rename along the dominator tree, each variable's current value on top of its stack, each
        // node's instructions emitted at once.
        let top = |current: &[Vec<Value>], var: usize| *current[var].last().expect("a value for every variable");
        let (child_start, child_list) = grouped(n, (1..n).map(|node| (idom[node], node)));
        let mut current: Vec<Vec<Value>> = vec![Vec::new(); vars.len()];
        let mut pushed: Vec<usize> = Vec::new();
        let mut marks = vec![0; n];
        let mut scratch = Lift::default();
        let mut walk = vec![(START, false)];
        while let Some((node, done)) = walk.pop() {
            if done {
                while pushed.len() > marks[node] {
                    current[pushed.pop().unwrap()].pop();
                }
                continue;
            }
            marks[node] = pushed.len();
            graph.begin(node);
            for var in phis.row(node) {
                let value = Value(phi_value[node * vars.len() + var]);
                graph.emit_defining(JitResidual::Phi(vars[var]), value);
                current[var].push(value);
                pushed.push(var);
            }
            let mut control = None;
            match graph.nodes[node].kind {
                NodeKind::Entry(_) => {
                    for (var, &v) in vars.iter().enumerate() {
                        let inst = graph.emit(JitResidual::Incoming(v), [], [v]);
                        current[var].push(Value(graph.insts[inst].defs.start));
                        pushed.push(var);
                    }
                }
                NodeKind::Exit(target) => {
                    let all: Vec<Value> = (0..vars.len()).map(|var| top(&current, var)).collect();
                    graph.emit(JitResidual::Exit { at: Location(target, 0), thunk: false }, all, []);
                }
                NodeKind::Ebb(Ebb { start, end, .. }) => {
                    let block = &blocks[node_block[node]];
                    let mut offset = node_offset[node];
                    for (k, res) in block.residuals[start..end].iter().enumerate() {
                        let mut building = Building { graph: &mut graph, current: &mut current, pushed: &mut pushed };
                        let at = Location(block.id, start + k);
                        if let Some((op, uses)) = lift(&mut building, res, offset, Some(at), &slot_var, &vars, &mut scratch) {
                            // Emitted after the Upsilons.
                            control = Some((op, offset, uses));
                            break;
                        }
                        offset = offset_past(res, offset);
                    }
                }
                NodeKind::Start | NodeKind::Edge { .. } => {}
            }
            for edge in succs(node) {
                for var in phis.row(edge.to) {
                    let phi = Value(phi_value[edge.to * vars.len() + var]);
                    graph.emit(JitResidual::Upsilon { phi }, [top(&current, var)], []);
                }
            }
            if let Some((op, offset, uses)) = control {
                let inst = graph.emit(op, uses, []);
                graph.insts[inst].offset = offset;
            }
            graph.end();
            walk.push((node, true));
            let children = &child_list[child_start[node] as usize..child_start[node + 1] as usize];
            walk.extend(children.iter().rev().map(|&child| (child, false)));
        }
        drop(stage);
        Ssa {
            nodes: graph.nodes,
            insts: graph.insts,
            uses: graph.uses,
            values: graph.values,
            edges,
            preds,
            idom,
            vars,
            exposed: exposed.iter().map(|&b| blocks[b].id).collect(),
        }
    }

    pub fn uses(&self, inst: InstId) -> &[Value] {
        let range = &self.insts[inst].uses;
        &self.uses[range.start as usize..range.end as usize]
    }

    /// The values an instruction defines, each with its variable.
    pub fn defs(&self, inst: InstId) -> impl Iterator<Item = (Var, Value)> + '_ {
        self.insts[inst].defs.clone().map(|value| (self.values[value as usize].1, Value(value)))
    }

    /// The value an instruction defines of `var`.
    pub fn def(&self, inst: InstId, var: Var) -> Option<Value> {
        self.defs(inst).find(|&(v, _)| v == var).map(|(_, value)| value)
    }

    pub fn succs(&self, node: NodeId) -> &[Edge] {
        let range = &self.nodes[node].succs;
        &self.edges[range.start as usize..range.end as usize]
    }

    pub fn preds(&self, node: NodeId) -> &[NodeId] {
        let range = &self.nodes[node].preds;
        &self.preds[range.start as usize..range.end as usize]
    }

    /// A node's instructions.
    pub fn insts_of(&self, node: NodeId) -> Range<InstId> {
        let range = &self.nodes[node].insts;
        range.start as usize..range.end as usize
    }

    pub fn node_of(&self, inst: InstId) -> NodeId {
        self.insts[inst].node
    }

    /// The vreg a lifted residual reads as its `operand`th operand, if it reads it. See `lift`.
    pub fn operand_value(&self, inst: InstId, operand: usize) -> Option<Value> {
        let JitResidual::Residual(res) = &self.insts[inst].op else { return None };
        let mut operands = Vec::new();
        if !window_operands(res, &mut operands) || !operands.get(operand)?.1.reads() {
            return None;
        }
        let read = operands[..operand].iter().filter(|(_, access)| access.reads()).count();
        Some(self.uses(inst)[read])
    }

    /// The value `var` holds just before instruction `at`: the last definition of it before `at` in
    /// its node, else the last in its node's immediate dominator, and so on up. A node without a
    /// Phi of `var` is reached by one value of it, which its immediate dominator has last.
    pub fn value_before(&self, at: InstId, var: Var) -> Value {
        let mut node = self.node_of(at);
        let mut insts = self.insts_of(node).start..at;
        loop {
            if let Some(value) = insts.clone().rev().find_map(|inst| self.def(inst, var)) {
                return value;
            }
            assert_ne!(node, START, "no value of {var} before instruction {at}");
            node = self.idom[node];
            insts = self.insts_of(node);
        }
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

    /// The Upsilon into `phi` on the edge from `pred`: in `pred`, or for a block on an edge, in it
    /// or in the node the edge is from.
    fn upsilon_from(&self, pred: NodeId, phi: Value) -> Option<InstId> {
        let mut at = pred;
        loop {
            if let Some(upsilon) = self.insts_of(at).find(|&inst| self.insts[inst].op.upsilon_phi() == Some(phi)) {
                return Some(upsilon);
            }
            match self.nodes[at].kind {
                NodeKind::Edge { .. } => at = self.preds(at)[0],
                _ => return None,
            }
        }
    }

    /// Check the invariants of the form: each use dominated by its definition, each Phi stored
    /// into on every edge into its node, each Upsilon storing into a Phi, and the state used by
    /// whatever defines it.
    pub fn verify(&self) {
        for node in 0..self.nodes.len() {
            for inst in self.insts_of(node) {
                assert_eq!(self.insts[inst].node, node, "instruction {inst} in node {node}");
            }
        }
        // Each node's interval in a walk of the dominator tree: a node dominates those within its own.
        let n = self.nodes.len();
        let (child_start, child_list) = grouped(n, (1..n).map(|node| (self.idom[node], node)));
        let (mut enter, mut exit) = (vec![0; n], vec![0; n]);
        let (mut clock, mut walk) = (0, vec![(START, false)]);
        while let Some((node, done)) = walk.pop() {
            clock += 1;
            if done {
                exit[node] = clock;
                continue;
            }
            enter[node] = clock;
            walk.push((node, true));
            walk.extend(child_list[child_start[node] as usize..child_start[node + 1] as usize].iter().map(|&child| (child, false)));
        }
        for (id, inst) in self.insts.iter().enumerate() {
            for &value in self.uses(id) {
                let def = self.values[value.0 as usize].0;
                assert_ne!(def, usize::MAX, "{value}, used by {}, is never defined", inst.op);
                let def_node = self.insts[def].node;
                let dominated = if def_node == inst.node { def < id } else { enter[def_node] < enter[inst.node] && exit[inst.node] < exit[def_node] };
                assert!(dominated, "{value}, used by {} in node {}, isn't dominated by its definition in node {def_node}", inst.op, inst.node);
            }
            if let Some(phi) = inst.op.upsilon_phi() {
                assert!(self.insts[self.values[phi.0 as usize].0].op.is_phi(), "{} stores into {phi}, not a Phi", inst.op);
            }
            if inst.op.is_phi() {
                let phi = Value(inst.defs.start);
                for &pred in self.preds(inst.node) {
                    assert!(self.upsilon_from(pred, phi).is_some(), "{phi}, a Phi of node {}, stored into by nothing on the edge from node {pred}", inst.node);
                }
            }
            let defines_state = self.defs(id).any(|(var, _)| var == Var::State);
            if defines_state && !matches!(inst.op, JitResidual::Phi(_) | JitResidual::Incoming(_)) {
                assert!(self.uses(id).iter().any(|&value| self.values[value.0 as usize].1 == Var::State), "{} defines the state without using it", inst.op);
            }
        }
    }
}

/// Where an instruction is inserted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Place {
    /// Before the instruction, after what was inserted there already.
    Before(InstId),
    /// At the node's start: a Phi among its Phis, anything else after them.
    Start(NodeId),
    /// At the node's end, before the residual ending it.
    End(NodeId),
    /// On the edge from the first node to the second: at the end of the first if the edge is its
    /// only one, else in a block on the edge.
    Edge(NodeId, NodeId),
}

/// What a `Rewriter` does to an instruction.
#[derive(Debug, Clone)]
pub(crate) enum Action {
    /// The instruction, an op using the values given, defining what it did if `defines`, else
    /// nothing.
    Replace { op: JitResidual, uses: Vec<Value>, defines: bool },
    /// Its one definition is the value: it is gone, and its uses use the value.
    Identity(Value),
}

/// An instruction inserted: the values it uses, which may be those an insertion defines, the
/// variables it defines, numbered from `fresh` on past the graph's own values, and for each of its
/// definitions of a variable, the value it replaces where it dominates.
#[derive(Debug, Clone)]
pub(crate) struct Inserted {
    pub(crate) op: JitResidual,
    uses: Vec<Value>,
    defs: Vec<Var>,
    fresh: u32,
    shadows: Vec<(u32, Value)>,
    offset: usize,
}

/// Rewrites of a graph, held until a rebuild copies the graph applying them all in one walk. See
/// Note [Region SSA] and docs/jit-ssa-rewriter.md.
#[derive(Default)]
pub struct Rewriter {
    pub(crate) actions: Vec<(InstId, Action)>,
    pub(crate) inserts: Vec<(Place, Inserted)>,
    /// The number of the graph's own values, past which insertions' values are numbered.
    base: u32,
    /// Each inserted value's variable, and whether a Phi defines it.
    fresh: Vec<(Var, bool)>,
}

/// A rewriter's insertions before an instruction, as `lift` emits into them.
struct Inserting<'a> {
    ssa: &'a Ssa,
    at: InstId,
    rewriter: &'a mut Rewriter,
}

impl Emitter for Inserting<'_> {
    fn current(&mut self, var: usize) -> Value {
        self.ssa.value_before(self.at, self.ssa.vars[var])
    }

    fn emit(&mut self, op: JitResidual, uses: &[Value], defs: &[Var], offset: usize) -> Range<u32> {
        let values = self.rewriter.insert(self.ssa, Place::Before(self.at), op, uses.to_vec(), defs, &[], offset);
        values.first().map_or(0..0, |first| first.0..first.0 + values.len() as u32)
    }

    fn define(&mut self, var: usize, value: Value) {
        let shadowed = self.ssa.value_before(self.at, self.ssa.vars[var]);
        let inserted = &mut self.rewriter.inserts.last_mut().expect("an insertion defining it").1;
        inserted.shadows.push((value.0 - inserted.fresh, shadowed));
    }
}

impl Rewriter {
    /// Insert `op`, using `uses` and at frame offset `offset`, at `place`: its values, one of each
    /// of `defs`, numbered past the graph's. Other insertions may use them. Each of `replaces`, one
    /// for each of `defs` if any, is the value its definition replaces in the uses it dominates;
    /// an insertion on an edge replaces none.
    pub fn insert(&mut self, ssa: &Ssa, place: Place, op: JitResidual, uses: Vec<Value>, defs: &[Var], replaces: &[Value], offset: usize) -> Vec<Value> {
        assert!(replaces.is_empty() || replaces.len() == defs.len(), "a replaced value for each definition, or none");
        assert!(replaces.is_empty() || !matches!(place, Place::Edge(..)), "an insertion on an edge replacing a value");
        if self.base == 0 {
            self.base = ssa.values.len() as u32;
        }
        let fresh = self.base + self.fresh.len() as u32;
        self.fresh.extend(defs.iter().map(|&var| (var, op.is_phi())));
        let shadows = replaces.iter().enumerate().map(|(k, &value)| (k as u32, value)).collect();
        self.inserts.push((place, Inserted { op, uses, defs: defs.to_vec(), fresh, shadows, offset }));
        (fresh..fresh + defs.len() as u32).map(Value).collect()
    }

    /// Insert residual `res`, lifted (`lift`), before instruction `at`, using what reaches `at`. A
    /// guard goes in with its side exit, by `insert_guard_before`.
    pub fn insert_before(&mut self, ssa: &Ssa, at: InstId, res: Residual) {
        assert!(!is_guard(&res), "a guard inserted without its side exit: {res}");
        self.insert_lifted(ssa, at, res, None);
    }

    /// `insert_before`, the residual at location `resume` if its code records it.
    fn insert_lifted(&mut self, ssa: &Ssa, at: InstId, res: Residual, resume: Option<Location>) {
        let mut slot_var = [None; 256];
        for (i, &var) in ssa.vars.iter().enumerate() {
            if let Var::Slot(slot) = var {
                slot_var[slot] = Some(i);
            }
        }
        let touched = touch(&res, ssa.insts[at].offset);
        for slot in touched.reads.iter().chain(touched.writes.iter()) {
            assert!(slot_var[slot].is_some(), "{res} names slot {slot}, which isn't a variable");
        }
        let offset = ssa.insts[at].offset;
        let mut inserting = Inserting { ssa, at, rewriter: self };
        if let Some((op, uses)) = lift(&mut inserting, &res, offset, resume, &slot_var, &ssa.vars, &mut Lift::default()) {
            inserting.emit(op, &uses, &[], offset);
        }
    }

    /// Insert `guard` and its side exit `exit` before instruction `at`, the exit resuming the
    /// interpreter at `resume`.
    pub fn insert_guard_before(&mut self, ssa: &Ssa, at: InstId, guard: Residual, exit: Residual, resume: Location) {
        assert!(is_guard(&guard), "not a guard: {guard}");
        self.insert_lifted(ssa, at, guard, None);
        self.insert_lifted(ssa, at, exit, Some(resume));
    }

    /// Replace instruction `at` with residual `res`, one without a window form, using what reaches
    /// `at`. It defines what `at` did, or nothing. A window op's replacement names its vregs, by
    /// `replace_with`.
    pub fn replace(&mut self, ssa: &Ssa, at: InstId, res: Residual) {
        assert!(!window_operands(&res, &mut Vec::new()), "{res} replaces by its slots, not its vregs");
        let (uses, defs) = ssa.reaching(at, &res);
        let defines = !defs.is_empty();
        assert!(!defines || ssa.defs(at).map(|(var, _)| var).eq(defs.iter().copied()), "{res} defines other than what it replaces did");
        // At the location of what it replaces, if that has one.
        let location = match ssa.insts[at].op {
            JitResidual::Bailing { at, .. } | JitResidual::Exit { at, .. } => Some(at),
            _ => None,
        };
        self.actions.push((at, Action::Replace { op: lifted(&res, location), uses, defines }));
    }

    /// Replace instruction `at` with `op` using `uses`, defining what it did.
    pub fn replace_with(&mut self, at: InstId, op: JitResidual, uses: Vec<Value>) {
        self.actions.push((at, Action::Replace { op, uses, defines: true }));
    }

    /// Instruction `at`'s one definition is `value`, which must dominate its uses: `at` is gone, and
    /// what used its definition uses `value`. A Phi's Upsilons go with it.
    pub fn identity(&mut self, at: InstId, value: Value) {
        self.actions.push((at, Action::Identity(value)));
    }

    pub fn remove(&mut self, at: InstId) {
        self.actions.push((at, Action::Replace { op: JitResidual::Nop, uses: Vec::new(), defines: false }));
    }

    /// Remove the guard `at` and its side exit, `exit`.
    pub fn remove_guard(&mut self, at: InstId, exit: InstId) {
        self.remove(at);
        self.remove(exit);
    }

    /// Empty it of its rewrites, its lists keeping their room.
    pub fn clear(&mut self) {
        self.actions.clear();
        self.inserts.clear();
        self.fresh.clear();
        self.base = 0;
    }

    /// Whether it holds no rewrite.
    pub fn is_empty(&self) -> bool {
        self.actions.is_empty() && self.inserts.is_empty()
    }
}

/// A cycle of a graph's nodes: a strongly connected component with an edge inside it. Its entries
/// are the edges into it from outside; its header, if they all reach one node, is that node, which
/// then dominates every node of it.
#[derive(Debug, Clone)]
pub struct Cycle {
    /// Its nodes, in order.
    pub nodes: Vec<NodeId>,
    pub entries: Vec<(NodeId, NodeId)>,
    pub header: Option<NodeId>,
}

impl Cycle {
    pub fn contains(&self, node: NodeId) -> bool {
        self.nodes.binary_search(&node).is_ok()
    }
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
                match self.succs(node).get(*next) {
                    Some(edge) => {
                        *next += 1;
                        if !seen[edge.to] {
                            seen[edge.to] = true;
                            stack.push((edge.to, 0));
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
            let mut nodes = Vec::new();
            let mut work = vec![root];
            component[root] = root;
            while let Some(node) = work.pop() {
                nodes.push(node);
                for &pred in self.preds(node) {
                    if component[pred] == usize::MAX {
                        component[pred] = root;
                        work.push(pred);
                    }
                }
            }
            nodes.sort_unstable();
            let cyclic = nodes.len() > 1 || self.succs(root).iter().any(|edge| edge.to == root);
            if !cyclic {
                continue;
            }
            let entries: Vec<(NodeId, NodeId)> = nodes
                .iter()
                .flat_map(|&node| self.preds(node).iter().filter(|pred| nodes.binary_search(pred).is_err()).map(move |&pred| (pred, node)))
                .collect();
            let header = entries.first().map(|&(_, header)| header).filter(|&header| entries.iter().all(|&(_, to)| to == header));
            cycles.push(Cycle { nodes, entries, header });
        }
        cycles
    }

    /// The values `res`, at instruction `at`'s frame offset, uses as they reach `at`, and the
    /// variables it defines. It names only slots that are variables already: a rewrite adds none.
    fn reaching(&self, at: InstId, res: &Residual) -> (Vec<Value>, Vec<Var>) {
        let mut slot_var = [None; 256];
        for (i, &var) in self.vars.iter().enumerate() {
            if let Var::Slot(slot) = var {
                slot_var[slot] = Some(i);
            }
        }
        let touched = touch(res, self.insts[at].offset);
        for slot in touched.reads.iter().chain(touched.writes.iter()) {
            assert!(slot_var[slot].is_some(), "{res} names slot {slot}, which isn't a variable");
        }
        let (mut uses, mut defs) = (Vec::new(), Vec::new());
        touched.variables(&slot_var, self.vars.len(), &mut uses, &mut defs);
        (uses.iter().map(|&var| self.value_before(at, self.vars[var])).collect(), defs.iter().map(|&var| self.vars[var]).collect())
    }

    /// The first node of block `block`.
    fn node_of_block(&self, block: BlockId) -> Option<NodeId> {
        self.nodes.iter().position(|n| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == block && ebb.start == 0))
    }

    /// The value the Upsilon into `phi` on the edge from `pred` stores.
    pub fn edge_value(&self, pred: NodeId, phi: Value) -> Value {
        let upsilon = self.upsilon_from(pred, phi).unwrap_or_else(|| panic!("no Upsilon into {phi} on the edge from node {pred}"));
        self.uses(upsilon)[0]
    }

    /// The graph `rewriter`'s rewrites make of this one, which it drains: a walk from the start
    /// moving each node it reaches into a new graph, in the order it reaches them, rewriting their
    /// instructions as it goes. A node the walk doesn't reach is gone, and so is code past a jump
    /// rewritten into a node. See Note [Region SSA].
    pub fn rebuild(self, rewriter: &Rewriter) -> Ssa {
        self.rebuild_into(rewriter, &mut Buffers::default())
    }

    /// `rebuild`, into `spare`'s arrays, which then hold this graph's, emptied.
    pub fn rebuild_into(mut self, rewriter: &Rewriter, spare: &mut Buffers) -> Ssa {
        let mut actions = std::mem::take(&mut spare.actions);
        actions.clear();
        actions.resize(self.insts.len(), u32::MAX);
        for (i, (at, _)) in rewriter.actions.iter().enumerate() {
            actions[*at] = i as u32;
        }
        let action = |inst: InstId| rewriter.actions.get(actions[inst] as usize).map(|(_, action)| action);
        let n = self.nodes.len();
        let placed = |place: fn(&Place) -> Option<usize>, keys: usize| {
            grouped(keys, rewriter.inserts.iter().enumerate().filter_map(|(i, (at, _))| place(at).map(|key| (key, i))))
        };
        let before = placed(|place| if let Place::Before(at) = place { Some(*at) } else { None }, self.insts.len());
        let start = placed(|place| if let Place::Start(node) = place { Some(*node) } else { None }, n);
        let end = placed(|place| if let Place::End(node) = place { Some(*node) } else { None }, n);
        let edge = placed(|place| if let Place::Edge(from, _) = place { Some(*from) } else { None }, n);
        self.check_guards(rewriter, action, &before);
        // Each instruction's op, moved out to be moved into the new graph, and which are Phis.
        let (mut is_phi, mut ops) = (std::mem::take(&mut spare.is_phi), std::mem::take(&mut spare.ops));
        is_phi.clear();
        is_phi.extend(self.insts.iter().map(|inst| inst.op.is_phi()));
        ops.clear();
        ops.extend(self.insts.iter_mut().map(|inst| std::mem::replace(&mut inst.op, JitResidual::Nop)));
        let (mut new_value, mut new_node) = (std::mem::take(&mut spare.new_value), std::mem::take(&mut spare.new_node));
        new_value.clear();
        new_value.resize(self.values.len() + rewriter.fresh.len(), u32::MAX);
        new_node.clear();
        new_node.resize(n, usize::MAX);
        let old = &self;
        let (enter, exit) = old.tree_clocks();
        let graph = Builder {
            nodes: std::mem::take(&mut spare.nodes),
            insts: std::mem::take(&mut spare.insts),
            uses: std::mem::take(&mut spare.uses),
            values: std::mem::take(&mut spare.values),
            edges: std::mem::take(&mut spare.made),
            at: 0,
        };
        let mut copy = Copy {
            old,
            ops,
            is_phi,
            enter,
            exit,
            rewriter,
            actions,
            before: &before,
            start: &start,
            end: &end,
            edge: &edge,
            graph,
            new_value,
            new_node,
            queue: VecDeque::new(),
            replaced: HashMap::default(),
            items: Vec::new(),
            pieces: Vec::new(),
            piece_nodes: Vec::new(),
            succs: Vec::new(),
        };
        copy.reach(START);
        while let Some(node) = copy.queue.pop_front() {
            copy.node(node);
        }
        let rebuilt = copy.finish(std::mem::take(&mut spare.edges), std::mem::take(&mut spare.preds));
        // This graph's arrays, emptied, are the next rebuild's.
        let Copy { ops, is_phi, actions, new_value, new_node, graph, .. } = copy;
        (spare.ops, spare.is_phi, spare.actions, spare.new_value, spare.new_node, spare.made) = (ops, is_phi, actions, new_value, new_node, graph.edges);
        let Ssa { mut nodes, mut insts, mut uses, mut values, mut edges, mut preds, .. } = self;
        nodes.clear();
        insts.clear();
        uses.clear();
        values.clear();
        edges.clear();
        preds.clear();
        (spare.nodes, spare.insts, spare.uses, spare.values, spare.edges, spare.preds) = (nodes, insts, uses, values, edges, preds);
        rebuilt
    }

    /// Each node's entry and its subtree's exit in a walk of the dominator tree: a node dominates
    /// those entered within its own.
    fn tree_clocks(&self) -> (Vec<u32>, Vec<u32>) {
        let n = self.nodes.len();
        let (child_start, child_list) = grouped(n, (1..n).map(|node| (self.idom[node], node)));
        let (mut enter, mut exit) = (vec![0; n], vec![0; n]);
        let (mut clock, mut walk) = (0, vec![(START, false)]);
        while let Some((node, done)) = walk.pop() {
            clock += 1;
            if done {
                exit[node] = clock;
                continue;
            }
            enter[node] = clock;
            walk.push((node, true));
            walk.extend(child_list[child_start[node] as usize..child_start[node + 1] as usize].iter().map(|&child| (child, false)));
        }
        (enter, exit)
    }

    /// The guard rules a rebuild keeps: no residual before a guard's side exit, a guard removed or made
    /// another op only with its side exit, and nothing made a guard but by inserting it with its
    /// side exit. See docs/jit-ssa-rewriter.md.
    fn check_guards<'r>(&self, rewriter: &'r Rewriter, action: impl Fn(InstId) -> Option<&'r Action>, before: &(Vec<u32>, Vec<usize>)) {
        let first_residual = |node: NodeId| self.insts_of(node).find(|&inst| self.insts[inst].op.is_residual());
        for node in 0..self.nodes.len() {
            let Some(guard) = self.insts_of(node).last().filter(|&inst| self.insts[inst].op.is_guard()) else { continue };
            let exit = self.succs(node).iter().find(|edge| edge.label == "fail").and_then(|edge| first_residual(edge.to));
            if let Some(exit) = exit {
                let inserted = before.1[before.0[exit] as usize..before.0[exit + 1] as usize].iter().map(|&i| &rewriter.inserts[i].1.op);
                assert!(!inserted.into_iter().any(JitResidual::is_residual), "a residual inserted before a guard's side exit: {}", self.insts[exit].op);
            }
            let exit_removed = exit.is_some_and(|exit| matches!(action(exit), Some(Action::Replace { op: JitResidual::Nop, .. })));
            if let Some(Action::Replace { op, .. }) = action(guard)
                && !op.is_guard()
            {
                assert!(exit_removed, "{} replaced by {op}, its side exit kept", self.insts[guard].op)
            }
        }
        for (inst, _) in &rewriter.actions {
            if let Some(Action::Replace { op, .. }) = action(*inst) {
                let inst = *inst;
                assert!(self.insts[inst].op.is_guard() || !op.is_guard(), "{} replaced by a guard, {op}: insert the guard with its side exit", self.insts[inst].op);
            }
        }
    }
}

/// An instruction of a node being copied, as the rewrites leave it.
#[derive(Clone, Copy)]
enum Item<'a> {
    Old(InstId),
    Replaced(InstId, &'a JitResidual, &'a [Value], bool),
    Inserted(&'a Place, &'a Inserted),
}

/// A rebuild's walk: the old graph, drained of its ops as they move into the new graph, and its
/// rewrites, the new graph, and what of the old it has moved.
struct Copy<'a> {
    old: &'a Ssa,
    /// Each old instruction's op, until it moves into the new graph, and whether it is a Phi.
    ops: Vec<JitResidual>,
    is_phi: Vec<bool>,
    /// The old graph's dominator tree's clocks (`tree_clocks`).
    enter: Vec<u32>,
    exit: Vec<u32>,
    rewriter: &'a Rewriter,
    /// Each old instruction's rewrite, by its position in the rewriter's, if any.
    actions: Vec<u32>,
    /// The insertions at each place, grouped: before each old instruction, at each old node's start
    /// and end, and on each edge from each old node.
    before: &'a (Vec<u32>, Vec<usize>),
    start: &'a (Vec<u32>, Vec<usize>),
    end: &'a (Vec<u32>, Vec<usize>),
    edge: &'a (Vec<u32>, Vec<usize>),
    graph: Builder,
    /// Each old or inserted value's new one, and each old node's.
    new_value: Vec<u32>,
    new_node: Vec<NodeId>,
    queue: VecDeque<NodeId>,
    /// For each old value an inserted definition replaces, each such: its value, and where it is:
    /// the old node, and the first of the node's old instructions it comes before.
    replaced: HashMap<u32, Vec<(Value, NodeId, InstId)>, FxBuildHasher>,
    /// A node's items, pieces, their nodes, and successors, kept from node to node.
    items: Vec<(Item<'a>, Option<InstId>)>,
    pieces: Vec<Range<usize>>,
    piece_nodes: Vec<NodeId>,
    succs: Vec<Edge>,
}

/// What a node's walk needs of an item's op.
#[derive(Clone, Copy)]
struct Facts {
    ends: bool,
    guard: bool,
    upsilon: Option<Value>,
}

impl<'a> Copy<'a> {
    /// The insertions grouped at `key`.
    fn placed(&self, group: &'a (Vec<u32>, Vec<usize>), key: usize) -> impl Iterator<Item = &'a (Place, Inserted)> + 'a {
        let inserts = &self.rewriter.inserts;
        group.1[group.0[key] as usize..group.0[key + 1] as usize].iter().map(move |&i| &inserts[i])
    }

    /// The new value an instruction at old instruction `at`, if any, uses for `value`: the latest
    /// insertion replacing it whose place dominates `at`, else its copy.
    fn use_at(&mut self, value: Value, at: Option<InstId>) -> Value {
        if let Some(at) = at
            && let Some(replacing) = self.replaced.get(&value.0)
        {
            let node = self.old.node_of(at);
            let dominating = replacing.iter().rev().find(|&&(_, by, first)| {
                if by == node { first <= at } else { self.enter[by] <= self.enter[node] && self.exit[node] <= self.exit[by] }
            });
            if let Some(&(new, _, _)) = dominating {
                return new;
            }
        }
        self.value(value)
    }

    /// An old node's new one, made and queued when first reached.
    fn reach(&mut self, node: NodeId) -> NodeId {
        if self.new_node[node] == usize::MAX {
            self.new_node[node] = self.graph.node(self.old.nodes[node].kind);
            self.queue.push_back(node);
        }
        self.new_node[node]
    }

    /// An old instruction's rewrite, if any.
    fn action(&self, inst: InstId) -> Option<&'a Action> {
        self.rewriter.actions.get(self.actions[inst] as usize).map(|(_, action)| action)
    }

    /// The instruction defining an old value, if it is gone into an identity: the value it is.
    fn identity_of(&self, value: Value) -> Option<Value> {
        let def = self.old.values.get(value.0 as usize)?.0;
        match self.action(def) {
            Some(Action::Identity(of)) => Some(*of),
            _ => None,
        }
    }

    /// Whether the Phi defining an old value is gone: into an identity, or removed.
    fn phi_gone(&self, phi: Value) -> bool {
        let def = self.old.values[phi.0 as usize].0;
        matches!(self.action(def), Some(Action::Identity(_) | Action::Replace { op: JitResidual::Nop, .. }))
    }

    /// An old or inserted value's new one, through the identities it is. A Phi's is made when first
    /// named, as an Upsilon can name it before the walk reaches its node.
    fn value(&mut self, mut value: Value) -> Value {
        let mut steps = 0;
        while let Some(of) = self.identity_of(value) {
            value = of;
            steps += 1;
            assert!(steps <= self.old.insts.len(), "a cycle of identities through {value}");
        }
        if self.new_value[value.0 as usize] == u32::MAX {
            let (var, phi) = match self.old.values.get(value.0 as usize) {
                Some(&(inst, var)) => (var, self.is_phi[inst]),
                None => self.rewriter.fresh[value.0 as usize - self.old.values.len()],
            };
            assert!(phi, "{value} used before the walk reached its definition");
            self.new_value[value.0 as usize] = self.graph.value(var).0;
        }
        Value(self.new_value[value.0 as usize])
    }

    fn op(&self, item: Item<'a>) -> &JitResidual {
        match item {
            Item::Old(inst) => &self.ops[inst],
            Item::Replaced(_, op, ..) => op,
            Item::Inserted(_, inserted) => &inserted.op,
        }
    }

    fn facts(&self, item: Item<'a>) -> Facts {
        let op = self.op(item);
        Facts { ends: op.ends_segment(), guard: op.is_guard(), upsilon: op.upsilon_phi() }
    }

    /// Emit `op`, using the new values of `uses` at old instruction `at`, defining a value of each
    /// of `vars`, at frame offset `offset`.
    fn emit_op(&mut self, op: JitResidual, uses: &[Value], at: Option<InstId>, vars: impl IntoIterator<Item = Var>, offset: usize) -> InstId {
        let op = match op {
            JitResidual::Upsilon { phi } => JitResidual::Upsilon { phi: self.value(phi) },
            op => op,
        };
        let from = self.graph.uses.len();
        for &value in uses {
            let new = self.use_at(value, at);
            self.graph.uses.push(new);
        }
        let new = self.graph.emit_used(op, from as u32, vars);
        self.graph.insts[new].offset = offset;
        new
    }

    /// Emit an item into the node being emitted, its old definitions' new values its own. `at` is
    /// the old instruction it is at or inserted before, if any.
    fn emit(&mut self, item: Item<'a>, at: Option<InstId>) {
        let old = self.old;
        match item {
            Item::Old(inst) if self.is_phi[inst] => {
                let value = self.value(Value(old.insts[inst].defs.start));
                let op = std::mem::replace(&mut self.ops[inst], JitResidual::Nop);
                self.graph.emit_defining(op, value);
            }
            Item::Old(inst) | Item::Replaced(inst, _, _, true) => {
                let (op, uses) = match item {
                    Item::Replaced(_, op, uses, _) => (op.clone(), uses),
                    _ => (std::mem::replace(&mut self.ops[inst], JitResidual::Nop), old.uses(inst)),
                };
                let new = self.emit_op(op, uses, at, old.defs(inst).map(|(var, _)| var), old.insts[inst].offset);
                for (old_value, new_value) in old.insts[inst].defs.clone().zip(self.graph.insts[new].defs.clone()) {
                    assert_eq!(self.new_value[old_value as usize], u32::MAX, "v{old_value} defined twice");
                    self.new_value[old_value as usize] = new_value;
                }
            }
            Item::Replaced(inst, op, uses, false) => {
                self.emit_op(op.clone(), uses, at, [], old.insts[inst].offset);
            }
            Item::Inserted(place, inserted) => {
                // A Phi named already, by an Upsilon, has its value.
                if let [_] = inserted.defs[..]
                    && self.new_value[inserted.fresh as usize] != u32::MAX
                {
                    self.graph.emit_defining(inserted.op.clone(), Value(self.new_value[inserted.fresh as usize]));
                    return;
                }
                let new = self.emit_op(inserted.op.clone(), &inserted.uses, at, inserted.defs.iter().copied(), inserted.offset);
                let first = self.graph.insts[new].defs.start;
                for k in 0..inserted.defs.len() as u32 {
                    self.new_value[(inserted.fresh + k) as usize] = first + k;
                }
                // Where it is, for the uses it dominates: past its node's instructions if at its end.
                let (node, from) = match *place {
                    Place::Before(inst) => (old.node_of(inst), inst),
                    Place::Start(node) => (node, old.insts_of(node).start),
                    Place::End(node) => (node, usize::MAX),
                    Place::Edge(..) => (0, 0),
                };
                for &(k, of) in &inserted.shadows {
                    self.replaced.entry(of.0).or_default().push((Value(first + k), node, from));
                }
            }
        }
    }

    /// Move old node `node` into its new one, and nodes after it if it is split.
    fn node(&mut self, node: NodeId) {
        let old = self.old;
        let n = &old.nodes[node];
        // Its instructions as the rewrites leave them, each with the old instruction it is at or
        // inserted before, and whether its last is gone. An identity leaves nothing.
        let mut items = std::mem::take(&mut self.items);
        items.clear();
        let mut last_removed = false;
        for (place, inserted) in self.placed(self.start, node).filter(|(_, inserted)| inserted.op.is_phi()) {
            items.push((Item::Inserted(place, inserted), None));
        }
        let phis = old.insts_of(node).take_while(|&inst| self.is_phi[inst]).count();
        for (k, inst) in old.insts_of(node).enumerate() {
            if k == phis {
                for (place, inserted) in self.placed(self.start, node).filter(|(_, inserted)| !inserted.op.is_phi()) {
                    items.push((Item::Inserted(place, inserted), Some(inst)));
                }
            }
            for (place, inserted) in self.placed(self.before, inst) {
                items.push((Item::Inserted(place, inserted), Some(inst)));
            }
            let item = match self.action(inst) {
                Some(Action::Replace { op: JitResidual::Nop, .. }) | Some(Action::Identity(_)) => {
                    last_removed |= inst + 1 == n.insts.end as usize;
                    continue;
                }
                Some(Action::Replace { op, uses, defines }) => Item::Replaced(inst, op, uses, *defines),
                None => Item::Old(inst),
            };
            items.push((item, Some(inst)));
        }
        if phis == old.insts_of(node).len() {
            for (place, inserted) in self.placed(self.start, node).filter(|(_, inserted)| !inserted.op.is_phi()) {
                items.push((Item::Inserted(place, inserted), None));
            }
        }
        // Past anything ending a node but a guard or its side exit, nothing runs.
        let ends = (0..items.len().saturating_sub(1)).find(|&i| {
            let facts = self.facts(items[i].0);
            facts.ends && !facts.guard && !(i > 0 && self.facts(items[i - 1].0).guard)
        });
        if let Some(i) = ends {
            items.truncate(i + 1);
        }
        // Where it goes on to: a rewritten jump where it says, a removed guard where it passed, else
        // where the node went.
        let rewritten_jump = match items.last() {
            Some(&(item @ (Item::Replaced(..) | Item::Inserted(..)), at)) => match self.op(item).residual() {
                Some(res) if ends_segment(res) && !is_guard(res) => Some((labelled_targets(res), at)),
                _ => None,
            },
            _ => None,
        };
        let mut succs = std::mem::take(&mut self.succs);
        succs.clear();
        match &rewritten_jump {
            Some((targets, _)) => succs.extend(
                targets.iter().map(|&(target, label)| Edge { to: old.node_of_block(target).expect("a jump to a block of the region"), label }),
            ),
            None if last_removed && old.succs(node).iter().any(|edge| edge.label == "pass") => {
                succs.extend(old.succs(node).iter().filter(|edge| edge.label == "pass").map(|edge| Edge { to: edge.to, label: "" }))
            }
            None => succs.extend_from_slice(old.succs(node)),
        }
        for (place, _) in self.placed(self.edge, node) {
            let Place::Edge(_, to) = place else { unreachable!() };
            assert!(succs.iter().any(|edge| edge.to == *to), "an insertion on an edge from node {node} to node {to}, which isn't one");
        }
        // What goes at its end, before the residual ending it: its end's insertions, and those on its
        // edge if it has one.
        let at_end = items.last().is_some_and(|&(item, _)| self.facts(item).ends) as usize;
        let last_old = old.insts_of(node).last();
        let split = items.len() - at_end;
        let tail = self.placed(self.end, node).chain(self.placed(self.edge, node).filter(|_| succs.len() == 1));
        items.splice(split..split, tail.map(|(place, inserted)| (Item::Inserted(place, inserted), last_old)));
        // Whether it still goes on to `to`, directly or through a block on the edge, whose Phis'
        // Upsilons are in it.
        let reaches = |succs: &[Edge], to: NodeId| {
            succs.iter().any(|edge| edge.to == to || matches!(old.nodes[edge.to].kind, NodeKind::Edge { .. }) && old.succs(edge.to)[0].to == to)
        };

        // Pieces: a guard that isn't the last instruction ends a piece, its side exit is a piece of
        // its own, and what follows is another.
        let mut pieces = std::mem::take(&mut self.pieces);
        pieces.clear();
        let (mut from, mut i) = (0, 0);
        while i + 1 < items.len() {
            if self.facts(items[i].0).guard {
                pieces.push(from..i + 1);
                pieces.push(i + 1..i + 2);
                from = i + 2;
                i += 2;
                continue;
            }
            i += 1;
        }
        pieces.push(from..items.len());

        // Each piece's new node: the first the old node's, the rest made here.
        let mut piece_nodes = std::mem::take(&mut self.piece_nodes);
        piece_nodes.clear();
        piece_nodes.push(self.new_node[node]);
        for _ in 1..pieces.len() {
            piece_nodes.push(self.graph.node(n.kind));
        }
        for (p, piece) in pieces.iter().enumerate() {
            let last = p + 1 == pieces.len();
            let at = piece_nodes[p];
            self.graph.begin(at);
            let mut control = None;
            for &(item, place) in &items[piece.clone()] {
                let facts = self.facts(item);
                if last && facts.ends {
                    control = Some((item, place));
                    break;
                }
                // An old Upsilon only into a Phi still there, of a node this one still goes on to.
                if let (Item::Old(_), Some(phi)) = (item, facts.upsilon)
                    && (self.phi_gone(phi) || !reaches(&succs, old.node_of(old.values[phi.0 as usize].0)))
                {
                    continue;
                }
                self.emit(item, place);
            }
            if !last {
                // A guard's piece fails to its side exit's and passes to the piece after it; a side
                // exit's goes where its residual does.
                self.graph.end();
                let ending = items[piece.end - 1].0;
                if self.facts(ending).guard {
                    self.graph.edge(at, piece_nodes[p + 1], "fail");
                    self.graph.edge(at, piece_nodes[p + 2], "pass");
                } else if let Some(res) = self.op(ending).residual() {
                    for (target, label) in labelled_targets(res) {
                        let to = self.reach(old.node_of_block(target).expect("a jump to a block of the region"));
                        self.graph.edge(at, to, label);
                    }
                }
                continue;
            }
            // A rewritten jump stores into the Phis of each node it newly goes to what reaches it.
            if let Some((_, Some(place))) = rewritten_jump {
                for edge in &succs {
                    if old.succs(node).iter().any(|old_edge| old_edge.to == edge.to) {
                        continue;
                    }
                    let phis = old.insts_of(edge.to).take_while(|&inst| self.is_phi[inst]).count();
                    for phi in old.insts_of(edge.to).take(phis) {
                        let phi = Value(old.insts[phi].defs.start);
                        if self.phi_gone(phi) {
                            continue;
                        }
                        let reaching = old.value_before(place, old.values[phi.0 as usize].1);
                        let (phi, value) = (self.value(phi), self.use_at(reaching, Some(place)));
                        self.graph.emit(JitResidual::Upsilon { phi }, [value], []);
                    }
                }
            }
            if let Some((control, place)) = control {
                self.emit(control, place);
            }
            self.graph.end();
            // Its edges, through a block on each edge with insertions of its own.
            for edge in &succs {
                let to = self.reach(edge.to);
                let on_edge = self.placed(self.edge, node).filter(|(place, _)| succs.len() > 1 && *place == Place::Edge(node, edge.to));
                let mut on_edge = on_edge.peekable();
                if on_edge.peek().is_none() {
                    self.graph.edge(at, to, edge.label);
                    continue;
                }
                let block = self.graph.node(NodeKind::Edge { from: at, to });
                self.graph.edge(at, block, edge.label);
                self.graph.edge(block, to, "");
                self.graph.begin(block);
                for (place, inserted) in on_edge {
                    self.emit(Item::Inserted(place, inserted), None);
                }
                self.graph.end();
            }
        }
        (self.items, self.pieces, self.piece_nodes, self.succs) = (items, pieces, piece_nodes, succs);
    }

    /// The new graph, its arrays taken from the builder, its edges laid out into `edges` and
    /// `preds`, its dominators found, and its segments numbered again.
    fn finish(&mut self, edges: Vec<Edge>, preds: Vec<NodeId>) -> Ssa {
        let old = self.old;
        let (edges, preds) = self.graph.lay_out_into(edges, preds);
        let n = self.graph.nodes.len();
        // A block on an edge copied from the old graph names the old nodes: it is between its one
        // predecessor and its one successor.
        for node in &mut self.graph.nodes {
            if let NodeKind::Edge { .. } = node.kind {
                node.kind = NodeKind::Edge { from: preds[node.preds.start as usize], to: edges[node.succs.start as usize].to };
            }
        }
        let nodes = &self.graph.nodes;
        let idom = dominators(n, |node| edges[nodes[node].succs.start as usize..nodes[node].succs.end as usize].iter().map(|edge| edge.to), |node| {
            &preds[nodes[node].preds.start as usize..nodes[node].preds.end as usize]
        });
        let mut ssa = Ssa {
            nodes: std::mem::take(&mut self.graph.nodes),
            insts: std::mem::take(&mut self.graph.insts),
            uses: std::mem::take(&mut self.graph.uses),
            values: std::mem::take(&mut self.graph.values),
            edges,
            preds,
            idom,
            vars: old.vars.clone(),
            exposed: old.exposed.clone(),
        };
        ssa.renumber_segments();
        ssa
    }
}

impl Ssa {
    /// Each block's segments numbered again by the residuals they hold, in the order they were.
    fn renumber_segments(&mut self) {
        let mut segments: Vec<(BlockId, usize, NodeId)> = self
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(node, n)| match n.kind {
                NodeKind::Ebb(ebb) => Some((ebb.block, ebb.start, node)),
                _ => None,
            })
            .collect();
        segments.sort_unstable();
        let mut at = (BlockId(usize::MAX), 0);
        for (block, _, node) in segments {
            if at.0 != block {
                at = (block, 0);
            }
            let residuals = self.insts_of(node).filter(|&inst| self.insts[inst].op.is_residual()).count();
            let NodeKind::Ebb(ebb) = &mut self.nodes[node].kind else { unreachable!() };
            ebb.start = at.1;
            ebb.end = at.1 + residuals;
            at.1 += residuals;
        }
    }
}

/// A stage of building a graph, a span of the trace, which ends as the next starts or when it is
/// dropped: `ssa-graph phases` times them.
pub(crate) struct Stage {
    #[cfg(feature = "tracing")]
    name: &'static str,
}

impl Stage {
    pub(crate) fn new(name: &'static str) -> Self {
        #[cfg(feature = "tracing")]
        crate::tracing::begin("ssa", name, &[]);
        let _ = name;
        Stage {
            #[cfg(feature = "tracing")]
            name,
        }
    }

    pub(crate) fn next(&mut self, name: &'static str) {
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
            let succs = list(&mut self.succs(node).iter().map(|edge| edge.to.to_string()));
            let labels = list(&mut self.succs(node).iter().map(|edge| if edge.label.is_empty() { "-".to_string() } else { edge.label.to_string() }));
            let bailout = matches!(n.kind, NodeKind::Exit(_))
                || self.insts_of(node).any(|inst| self.insts[inst].op.leaves());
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
            for (position, inst) in self.insts_of(node).enumerate() {
                let defs = list(&mut self.defs(inst).map(|(var, value)| format!("{value}:{var}")));
                let uses = list(&mut self.uses(inst).iter().map(|value| value.to_string()));
                let op = self.insts[inst].op.to_string();
                instant("ssa", "inst", &[
                    ("graph", graph.into()),
                    ("node", node.into()),
                    ("position", position.into()),
                    ("defs", defs.as_str().into()),
                    ("op", op.as_str().into()),
                    ("uses", uses.as_str().into()),
                ]);
            }
        }
    }
}

/// Each node's immediate dominator, by Cooper, Harvey and Kennedy's iterative algorithm ("A Simple,
/// Fast Dominance Algorithm"), of `n` nodes whose successors and predecessors are `succs` and
/// `preds`. Every node is reachable from the start.
fn dominators<'g, S: Iterator<Item = NodeId>>(n: usize, succs: impl Fn(NodeId) -> S, preds: impl Fn(NodeId) -> &'g [NodeId]) -> Vec<NodeId> {
    let mut order = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    let mut stack = vec![(START, succs(START))];
    seen[START] = true;
    while let Some((node, next)) = stack.last_mut() {
        let node = *node;
        match next.next() {
            Some(succ) => {
                if !seen[succ] {
                    seen[succ] = true;
                    stack.push((succ, succs(succ)));
                }
            }
            None => {
                order.push(node);
                stack.pop();
            }
        }
    }
    assert_eq!(order.len(), n, "every node reachable from the start");
    let mut rank = vec![0; n];
    for (i, &node) in order.iter().enumerate() {
        rank[node] = i;
    }
    let mut idom = vec![usize::MAX; n];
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
            let mut processed = preds(node).iter().copied().filter(|&p| idom[p] != usize::MAX);
            let first = processed.next().expect("a processed predecessor");
            let new = processed.fold(first, |dom, p| intersect(&idom, p, dom));
            if idom[node] != new {
                idom[node] = new;
                changed = true;
            }
        }
    }
    idom
}

/// Each node's dominance frontier, grouped: where each node's starts, and the list.
fn frontiers<'g>(n: usize, preds: impl Fn(NodeId) -> &'g [NodeId], idom: &[NodeId]) -> (Vec<u32>, Vec<NodeId>) {
    let mut pairs = Vec::new();
    for node in 0..n {
        let into = preds(node);
        if into.len() < 2 {
            continue;
        }
        for &pred in into {
            let mut runner = pred;
            while runner != idom[node] {
                pairs.push((runner, node));
                runner = idom[runner];
            }
        }
    }
    pairs.sort_unstable();
    pairs.dedup();
    grouped(n, pairs.iter().copied())
}

impl std::fmt::Display for Ssa {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (node, n) in self.nodes.iter().enumerate() {
            match n.kind {
                NodeKind::Start => write!(f, "n{node} start")?,
                NodeKind::Entry(block) => write!(f, "n{node} entry of block {}", block.0)?,
                NodeKind::Exit(block) => write!(f, "n{node} exit to block {}", block.0)?,
                NodeKind::Edge { from, to } => write!(f, "n{node} edge n{from} -> n{to}")?,
                NodeKind::Ebb(Ebb { block, start, end }) => write!(f, "n{node} block {} [{start}..{end})", block.0)?,
            }
            let preds = self.preds(node).iter().map(|n| format!("n{n}")).collect::<Vec<_>>().join(" ");
            let succs = self.succs(node).iter().map(|edge| if edge.label.is_empty() { format!("n{}", edge.to) } else { format!("n{}:{}", edge.to, edge.label) });
            writeln!(f, " idom n{} <- [{preds}] -> [{}]", self.idom[node], succs.collect::<Vec<_>>().join(" "))?;
            for inst in self.insts_of(node) {
                let defs = self.defs(inst).map(|(var, value)| format!("{value}:{var}")).collect::<Vec<_>>().join(" ");
                let uses = self.uses(inst).iter().map(|value| value.to_string()).collect::<Vec<_>>().join(" ");
                writeln!(f, "    {defs}{}{} ({uses})", if defs.is_empty() { "" } else { " = " }, self.insts[inst].op)?;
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
    // A copy that isn't a move, so its op stays when lifted.
    windowed!(Copy, [], [], |owner, state, base| (a, out d) {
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
        RegionBlock { id: BlockId(id), pc: id, residuals, offset: 0, equal: Equal::from([]), targets: Vec::new() }
    }

    /// The SSA form of `blocks`, each jump to a block among them reaching it.
    fn build(blocks: &[RegionBlock]) -> Ssa {
        let mut blocks = blocks.to_vec();
        let ids: Vec<BlockId> = blocks.iter().map(|block| block.id).collect();
        for block in &mut blocks {
            block.targets = block.residuals.iter().flat_map(jump_targets).map(|target| ids.iter().position(|&id| id == target)).collect();
        }
        Ssa::build(&blocks)
    }

    /// The node of the segment of `block` starting at `start`.
    fn segment(ssa: &Ssa, block: usize, start: usize) -> NodeId {
        ssa.nodes.iter().position(|n| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block) && ebb.start == start)).unwrap()
    }

    /// The instruction of the `nth` residual of a node.
    fn residual(ssa: &Ssa, node: NodeId, nth: usize) -> InstId {
        ssa.insts_of(node).filter(|&i| ssa.insts[i].op.is_residual()).nth(nth).unwrap()
    }

    /// The memory of `var` an instruction uses: itself, or for a lifted op, through the load of
    /// the slot.
    fn used(ssa: &Ssa, inst: InstId, var: Var) -> Value {
        let direct = ssa.uses(inst).iter().copied().find(|&value| ssa.values[value.0 as usize].1 == var);
        direct.unwrap_or_else(|| {
            let Var::Slot(slot) = var else { panic!("no use of {var}") };
            let load = ssa.uses(inst).iter().map(|&value| ssa.values[value.0 as usize].0).find(|&def| matches!(ssa.insts[def].op, JitResidual::Load(s) if s == slot));
            ssa.uses(load.unwrap_or_else(|| panic!("no use of {var}")))[0]
        })
    }

    /// The memory of `var` an instruction defines: itself, or for a lifted op, by the store of
    /// the slot after it.
    fn defined(ssa: &Ssa, inst: InstId, var: Var) -> Value {
        ssa.def(inst, var).unwrap_or_else(|| {
            let Var::Slot(slot) = var else { panic!("no definition of {var}") };
            let store = (inst + 1..ssa.insts_of(ssa.node_of(inst)).end).find(|&i| matches!(ssa.insts[i].op, JitResidual::Store(s) if s == slot));
            ssa.def(store.unwrap_or_else(|| panic!("no definition of {var}")), var).unwrap()
        })
    }

    /// The vars of an instruction's uses.
    fn use_vars(ssa: &Ssa, inst: InstId) -> Vec<Var> {
        ssa.uses(inst).iter().map(|&value| ssa.values[value.0 as usize].1).collect()
    }

    fn def_vars(ssa: &Ssa, inst: InstId) -> Vec<Var> {
        ssa.defs(inst).map(|(var, _)| var).collect()
    }

    fn phi(ssa: &Ssa, node: NodeId, var: Var) -> Value {
        let inst = ssa.insts_of(node).find(|&i| matches!(ssa.insts[i].op, JitResidual::Phi(v) if v == var)).unwrap();
        Value(ssa.insts[inst].defs.start)
    }

    fn succ_nodes(ssa: &Ssa, node: NodeId) -> Vec<NodeId> {
        ssa.succs(node).iter().map(|edge| edge.to).collect()
    }

    #[test]
    fn side_exit_sees_values_before_its_guard() {
        let residuals = [guard(0), thunk(), exec(Copy::new(&[0, 1])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        ssa.verify();
        let (pass, fail) = (segment(&ssa, 0, 2), segment(&ssa, 0, 1));
        assert!(!ssa.dominates(pass, fail));
        let moved = defined(&ssa, residual(&ssa, pass, 0), Var::Slot(1));
        let entry = segment(&ssa, 0, 0);
        assert_eq!(used(&ssa, residual(&ssa, fail, 0), Var::Slot(1)), phi(&ssa, entry, Var::Slot(1)));
        assert_eq!(used(&ssa, residual(&ssa, pass, 1), Var::Slot(1)), moved);
    }

    #[test]
    fn loop_header_merges_its_back_edge() {
        let entry = [exec(Copy::new(&[0, 1])), Residual::Jump(BlockId(1))];
        let body = [exec(Bump::new(&[1])), guard(1), thunk(), Residual::Jump(BlockId(1))];
        let ssa = build(&[block(0, &entry), block(1, &body)]);
        ssa.verify();
        assert_eq!(ssa.exposed, vec![BlockId(0), BlockId(1)]);
        let header = segment(&ssa, 1, 0);
        let counter = phi(&ssa, header, Var::Slot(1));
        assert_eq!(used(&ssa, residual(&ssa, header, 0), Var::Slot(1)), counter);
        // Its virtual entry, the jump from the entry and the back edge store into it.
        let bumped = defined(&ssa, residual(&ssa, header, 0), Var::Slot(1));
        let stored: Vec<Value> = ssa.upsilons()[&counter].iter().map(|&i| ssa.uses(i)[0]).collect();
        let moved = defined(&ssa, residual(&ssa, segment(&ssa, 0, 0), 0), Var::Slot(1));
        assert_eq!(stored.len(), 3);
        assert!(stored.contains(&bumped) && stored.contains(&moved));
        // The back edge's Upsilons come before its jump.
        let back = segment(&ssa, 1, 3);
        let last = ssa.insts_of(back).last().unwrap();
        assert!(matches!(ssa.insts[last].op, JitResidual::Residual(Residual::Jump(_))));
    }

    #[test]
    fn virtual_entry_stores_every_variable() {
        let residuals = [exec(Copy::new(&[0, 3])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        ssa.verify();
        assert_eq!(ssa.vars, vec![Var::Slot(0), Var::Slot(3), Var::State]);
        let entry = ssa.nodes.iter().position(|n| n.kind == NodeKind::Entry(BlockId(0))).unwrap();
        let ops: Vec<String> = ssa.insts_of(entry).map(|i| ssa.insts[i].op.to_string()).collect();
        assert_eq!(ops.iter().filter(|op| op.starts_with("incoming")).count(), 3);
        assert_eq!(ops.iter().filter(|op| op.starts_with("upsilon")).count(), 3);
    }

    #[test]
    fn state_orders_effects_and_bailouts() {
        let residuals = [exec(Store::new(&[0])), exec(Load::new(&[1])), exec(Copy::new(&[1, 2])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        ssa.verify();
        let node = segment(&ssa, 0, 0);
        let (store, load, moved, exit) = (residual(&ssa, node, 0), residual(&ssa, node, 1), residual(&ssa, node, 2), residual(&ssa, node, 3));
        let stored = defined(&ssa, store, Var::State);
        assert_eq!(used(&ssa, store, Var::State), phi(&ssa, node, Var::State));
        assert_eq!(used(&ssa, load, Var::State), stored);
        assert!(!def_vars(&ssa, load).contains(&Var::State));
        assert!(!use_vars(&ssa, moved).contains(&Var::State));
        assert_eq!(used(&ssa, exit, Var::State), stored);
        assert_eq!(ssa.uses(exit).len(), ssa.vars.len());
    }

    #[test]
    fn arrive_writes_only_the_results_it_pads() {
        let residuals = [exec(Copy::new(&[0, 1])), Residual::Arrive { a: 2, c: 3 }, exec(Store::new(&[4])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        ssa.verify();
        let node = segment(&ssa, 0, 0);
        let arrive = residual(&ssa, node, 1);
        let mut arrived = def_vars(&ssa, arrive);
        arrived.sort();
        assert_eq!(arrived, vec![Var::Slot(2), Var::Slot(3), Var::State]);
        // The slots below the call keep their values.
        let exit = residual(&ssa, node, 3);
        assert_eq!(used(&ssa, exit, Var::Slot(1)), self::defined(&ssa, residual(&ssa, node, 0), Var::Slot(1)));
        // With C = 0 it keeps every result the callee returned, and touches nothing.
        let all = [Residual::Arrive { a: 2, c: 0 }, exec(Store::new(&[2])), thunk()];
        let ssa = build(&[block(0, &all)]);
        let arrive = residual(&ssa, segment(&ssa, 0, 0), 0);
        assert!(ssa.defs(arrive).next().is_none() && ssa.uses(arrive).is_empty());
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
        let residuals = [exec(Copy::new(&[0, 1])), exec(Store::new(&[2])), call, exec(Store::new(&[5])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        ssa.verify();
        assert_eq!(ssa.vars, [0, 1, 2, 3, 4, 5].map(Var::Slot).into_iter().chain([Var::State]).collect::<Vec<_>>());
        let call = residual(&ssa, segment(&ssa, 0, 0), 2);
        assert_eq!(def_vars(&ssa, call), [0, 1, 3, 4, 5].map(Var::Slot).into_iter().chain([Var::State]).collect::<Vec<_>>());
        assert_eq!(use_vars(&ssa, call), [0, 1, 3, 4].map(Var::Slot).into_iter().chain([Var::State]).collect::<Vec<_>>());
    }

    #[test]
    fn unexposed_code_is_copied() {
        let entry = [Residual::Jump(BlockId(1))];
        let copied = [exec(Copy::new(&[0, 1])), Residual::Jump(BlockId(2))];
        let exposed = [thunk()];
        let all = [&entry[..], &copied[..], &exposed[..]];
        let blocks = discover(BlockId(0), 0, |id| (id.0, all[id.0], Equal::from([])), |id| reach(false, id.0 != 0, id.0 == 2));
        assert_eq!(blocks.iter().map(|b| b.id).collect::<Vec<_>>(), vec![BlockId(0), BlockId(1)]);
        assert_eq!(blocks.iter().map(|b| b.targets.clone()).collect::<Vec<_>>(), vec![vec![Some(1)], vec![None]]);
        let ssa = Ssa::build(&blocks);
        ssa.verify();
        // The jump into the other region's exposed block is a bailout: an exit node using every
        // variable, after the jump.
        let node = segment(&ssa, 1, 0);
        assert!(ssa.uses(residual(&ssa, node, 1)).is_empty());
        let exit = ssa.nodes.iter().position(|n| n.kind == NodeKind::Exit(BlockId(2))).unwrap();
        assert_eq!(succ_nodes(&ssa, node), vec![exit]);
        let exit = ssa.insts_of(exit).start;
        assert!(matches!(ssa.insts[exit].op, JitResidual::Exit { at: Location(BlockId(2), 0), thunk: false }));
        assert_eq!(ssa.uses(exit).len(), ssa.vars.len());
        assert_eq!(used(&ssa, exit, Var::Slot(1)), defined(&ssa, residual(&ssa, node, 0), Var::Slot(1)));
        assert_eq!(reach(true, false, false), Reach::Inside);
        assert_eq!(reach(false, false, false), Reach::Leaves);
    }

    /// A block's residual instructions, in order.
    fn insts_of(ssa: &Ssa, block: usize) -> Vec<InstId> {
        let in_block = |n: &&Node| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block));
        let nodes: Vec<NodeId> = (0..ssa.nodes.len()).filter(|&node| in_block(&&ssa.nodes[node])).collect();
        nodes.into_iter().flat_map(|node| ssa.insts_of(node)).filter(|&i| ssa.insts[i].op.is_residual()).collect()
    }

    /// A block's segments, by their residuals, in order.
    fn segments(ssa: &Ssa, block: usize) -> Vec<(usize, usize)> {
        let mut segments: Vec<(usize, usize)> = ssa.nodes.iter().filter_map(|n| match n.kind {
            NodeKind::Ebb(ebb) if ebb.block == BlockId(block) => Some((ebb.start, ebb.end)),
            _ => None,
        }).collect();
        segments.sort();
        segments
    }

    fn ops(ssa: &Ssa, block: usize) -> Vec<String> {
        insts_of(ssa, block).iter().map(|&i| ssa.insts[i].op.to_string()).collect()
    }

    /// The blocks whose code the graph holds, in order.
    fn blocks_of(ssa: &Ssa) -> Vec<usize> {
        let mut blocks: Vec<usize> = ssa.nodes.iter().filter_map(|n| match n.kind {
            NodeKind::Ebb(ebb) => Some(ebb.block.0),
            _ => None,
        }).collect();
        blocks.sort();
        blocks.dedup();
        blocks
    }

    /// Whether a residual defines `var`.
    fn residual_defines(ssa: &Ssa, var: Var) -> bool {
        (0..ssa.insts.len()).any(|i| ssa.insts[i].op.is_residual() && ssa.def(i, var).is_some())
    }

    fn guarded_block() -> [Residual; 5] {
        [exec(Copy::new(&[0, 1])), guard(1), thunk(), exec(Copy::new(&[1, 2])), thunk()]
    }

    #[test]
    fn insertion_lengthens_its_segment_and_moves_later_ones() {
        let residuals = guarded_block();
        let ssa = build(&[block(0, &residuals)]);
        assert_eq!(segments(&ssa, 0), vec![(0, 2), (2, 3), (3, 5)]);
        let mut rewriter = Rewriter::default();
        rewriter.insert_before(&ssa, insts_of(&ssa, 0)[0], exec(Copy::new(&[0, 2])));
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(segments(&rebuilt, 0), vec![(0, 3), (3, 4), (4, 6)]);
        // The guard's side exit sees what the insertion defined.
        let insts = insts_of(&rebuilt, 0);
        let moved = defined(&rebuilt, insts[0], Var::Slot(2));
        assert_eq!(used(&rebuilt, insts[3], Var::Slot(2)), moved);
    }

    #[test]
    fn inserted_guard_adds_segments() {
        let residuals = guarded_block();
        let ssa = build(&[block(0, &residuals)]);
        let mut rewriter = Rewriter::default();
        rewriter.insert_guard_before(&ssa, insts_of(&ssa, 0)[3], guard(2), thunk(), Location(BlockId(0), 3));
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(segments(&rebuilt, 0), vec![(0, 2), (2, 3), (3, 4), (4, 5), (5, 7)]);
        // The move past the new guard doesn't dominate its side exit.
        let (exit, after) = (segment(&rebuilt, 0, 4), segment(&rebuilt, 0, 5));
        assert!(!rebuilt.dominates(after, exit));
    }

    #[test]
    fn nop_removes_an_instruction() {
        // The first move into slot 2 is overwritten before anything reads it.
        let residuals = [exec(Copy::new(&[0, 1])), guard(1), thunk(), exec(Copy::new(&[1, 2])), exec(Copy::new(&[0, 2])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        // The move and its store, which uses its vreg.
        let moved = insts_of(&ssa, 0)[3];
        let store = (moved..ssa.insts.len()).find(|&i| matches!(ssa.insts[i].op, JitResidual::Store(_))).unwrap();
        let mut rewriter = Rewriter::default();
        rewriter.remove(moved);
        rewriter.remove(store);
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(segments(&rebuilt, 0), vec![(0, 2), (2, 3), (3, 5)]);
        assert_eq!(ops(&rebuilt, 0).iter().filter(|op| op.contains("Copy")).count(), 2);
        assert!(rebuilt.insts.iter().all(|inst| !matches!(inst.op, JitResidual::Nop)));
    }

    #[test]
    fn removed_guard_drops_the_block_it_exited_to() {
        let entry = [guard(0), Residual::Jump(BlockId(1)), Residual::Jump(BlockId(2))];
        let (exited, passed) = ([thunk()], [thunk()]);
        let ssa = build(&[block(0, &entry), block(1, &exited), block(2, &passed)]);
        assert_eq!(blocks_of(&ssa), vec![0, 1, 2]);
        let insts = insts_of(&ssa, 0);
        let mut rewriter = Rewriter::default();
        rewriter.remove_guard(insts[0], insts[1]);
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(blocks_of(&rebuilt), vec![0, 2]);
        assert!(segments(&rebuilt, 1).is_empty());
        // The guard's segment is left empty, falling through to where it passed.
        assert_eq!(segments(&rebuilt, 0), vec![(0, 0), (0, 1)]);
    }

    #[test]
    fn redirected_jump_drops_the_block_it_reached() {
        // The guard fails into block 1 and passes to block 2, which block 1 jumps to as well; its
        // side exit, redirected to block 2, stores into block 2's Phis.
        let entry = [guard(0), Residual::Jump(BlockId(1)), Residual::Jump(BlockId(2))];
        let middle = [exec(Copy::new(&[0, 1])), Residual::Jump(BlockId(2))];
        let last = [thunk()];
        let ssa = build(&[block(0, &entry), block(1, &middle), block(2, &last)]);
        let mut rewriter = Rewriter::default();
        rewriter.replace(&ssa, insts_of(&ssa, 0)[1], Residual::Jump(BlockId(2)));
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(blocks_of(&rebuilt), vec![0, 2]);
        assert!(!residual_defines(&rebuilt, Var::Slot(1)));
        let merged = phi(&rebuilt, segment(&rebuilt, 2, 0), Var::Slot(1));
        assert_eq!(rebuilt.upsilons()[&merged].len(), 2);
    }

    #[test]
    fn code_past_a_rewritten_jump_is_dropped() {
        // The guard's pass, rewritten to jump where it fails to: the code after is gone, and what
        // block 1 reads still dominates it.
        let residuals = [guard(1), Residual::Jump(BlockId(1)), exec(Copy::new(&[1, 2])), thunk()];
        let others = [thunk()];
        let ssa = build(&[block(0, &residuals), block(1, &others)]);
        let mut rewriter = Rewriter::default();
        rewriter.replace(&ssa, insts_of(&ssa, 0)[2], Residual::Jump(BlockId(1)));
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        assert_eq!(ops(&rebuilt, 0).len(), 3);
        assert!(!residual_defines(&rebuilt, Var::Slot(2)));
        assert_eq!(blocks_of(&rebuilt), vec![0, 1]);
    }

    #[test]
    fn insertions_before_one_instruction_keep_their_order() {
        let residuals = [exec(Copy::new(&[0, 1])), exec(Copy::new(&[2, 3])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        let at = insts_of(&ssa, 0)[0];
        let mut rewriter = Rewriter::default();
        rewriter.insert_before(&ssa, at, exec(Copy::new(&[0, 2])));
        rewriter.insert_before(&ssa, at, exec(Copy::new(&[2, 3])));
        let rebuilt = ssa.rebuild(&rewriter);
        rebuilt.verify();
        let insts = insts_of(&rebuilt, 0);
        let inserted = defined(&rebuilt, insts[0], Var::Slot(2));
        assert_eq!(used(&rebuilt, insts[1], Var::Slot(2)), inserted);
        // What the instructions after read is what the insertions left.
        assert_eq!(used(&rebuilt, insts[3], Var::Slot(2)), inserted);
        assert_eq!(segments(&rebuilt, 0), vec![(0, 5)]);
    }

    #[test]
    #[should_panic(expected = "a residual inserted before a guard's side exit")]
    fn insertion_before_a_side_exit_is_refused() {
        let residuals = guarded_block();
        let ssa = build(&[block(0, &residuals)]);
        let mut rewriter = Rewriter::default();
        rewriter.insert_before(&ssa, insts_of(&ssa, 0)[2], exec(Copy::new(&[0, 2])));
        ssa.rebuild(&rewriter);
    }

    #[test]
    #[should_panic(expected = "its side exit kept")]
    fn guard_removed_without_its_side_exit_is_refused() {
        let residuals = guarded_block();
        let ssa = build(&[block(0, &residuals)]);
        let mut rewriter = Rewriter::default();
        rewriter.remove(insts_of(&ssa, 0)[1]);
        ssa.rebuild(&rewriter);
    }

    #[test]
    #[should_panic(expected = "insert the guard with its side exit")]
    fn residual_replaced_by_a_guard_is_refused() {
        let residuals = guarded_block();
        let ssa = build(&[block(0, &residuals)]);
        let mut rewriter = Rewriter::default();
        rewriter.replace_with(insts_of(&ssa, 0)[0], JitResidual::Residual(guard(0)), Vec::new());
        ssa.rebuild(&rewriter);
    }

    #[test]
    #[should_panic(expected = "without its side exit")]
    fn guard_inserted_alone_is_refused() {
        let residuals = [thunk()];
        let ssa = build(&[block(0, &residuals)]);
        Rewriter::default().insert_before(&ssa, 0, guard(0));
    }

    #[test]
    fn move_is_a_load_and_a_store_of_the_copy() {
        let residuals = [exec(Move::new(&[0, 1])), exec(Bump::new(&[0])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        ssa.verify();
        let node = segment(&ssa, 0, 0);
        let ops: Vec<String> = ssa.insts_of(node).filter(|&i| !matches!(ssa.insts[i].op, JitResidual::Phi(_))).map(|i| ssa.insts[i].op.to_string()).collect();
        assert_eq!(ops[..2], ["load s0".to_string(), "store s1".to_string()]);
        // The store stores the vreg the load read from slot 0's memory as the block was entered.
        let store = ssa.insts_of(node).find(|&i| matches!(ssa.insts[i].op, JitResidual::Store(1))).unwrap();
        let load = ssa.values[ssa.uses(store)[0].0 as usize].0;
        assert_eq!(ssa.uses(load), &[phi(&ssa, node, Var::Slot(0))]);
    }
}
