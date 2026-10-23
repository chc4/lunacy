//! Passes over a region's SSA graph, each a coroutine the pass manager drives through one walk of
//! the graph's dominator tree, down through each node's instructions as it enters the node, and
//! back up as it leaves the node's subtree.
//!
//! A pass is like a Datalog rule run as a state machine. Its first question, `Accept`, names the
//! instructions it applies to, and a copy of it is resumed at each on the way down. From there it
//! asks about what it found. What the walk is still to meet waits for the walk: a value's uses are
//! all within the subtree of its definition, which dominates them, so a pass asking for them
//! (`Uses`) is resumed with them all on the way back up from there. The walk keeps only the uses
//! of values a pass has asked for. The rest is answered at once from the graph, borrowing from it
//! (`Inst`, `Def`, `Upsilons`, `EdgeValue`, `Preds`, `Succs`, `Insts`, `Cycle`, `Dominates`).
//!
//! A pass names SSA values. Its rewrites are the `Rewriter`'s, by value and place: insert an
//! instruction, replace one, make one an identity of a value, remove one. An instruction is claimed
//! by the first pass rewriting it, or claiming it first; another's rewrite of it is `Taken`. A
//! walk's rewrites are all made by one rebuild, and `fixpoint` runs passes until a round rewrites
//! nothing.

use std::ops::{Coroutine, CoroutineState, Range};
use std::pin::Pin;

use crate::jit::is_guard;
use crate::specialize::Residual;
use crate::ssa::{Buffers, Cycle, Edge, InstId, JitResidual, NodeId, Place, Rewriter, Ssa, Stage, Value, Var};
use crate::window::{Memory, Operand};

/// What a pass asks the pass manager.
#[derive(Clone)]
pub enum Ask {
    /// The instructions it applies to: its first question. A copy of it is resumed at each, with
    /// `At`.
    Accept(fn(&JitResidual) -> bool),
    /// What an instruction is: `Inst`.
    Inst(InstId),
    /// The vreg a lifted window op reads as each of its operands, if it reads it: `Operands`.
    Operands(InstId),
    /// The instruction defining a value: `At`.
    Def(Value),
    /// The Upsilons storing into a Phi, by its value: `Upsilons`.
    Upsilons(Value),
    /// The value the edge from a node gives a Phi of the node it goes to: `Value`.
    EdgeValue { from: NodeId, phi: Value },
    /// A node's predecessors: `Nodes`.
    Preds(NodeId),
    /// A node's successors, each with its edge's label: `Succs`.
    Succs(NodeId),
    /// A node's instructions, in order: `Insts`.
    Insts(NodeId),
    /// The cycle a node is in: `Cycle`.
    Cycle(NodeId),
    /// Whether the first node dominates the second: `Dominates`.
    Dominates(NodeId, NodeId),
    /// The uses of a value past where the walk is, which is all of them at its definition: `Uses`,
    /// in the walk's order, once the walk leaves the subtree of its definition.
    Uses(Value),
    /// The instructions, for this pass to rewrite: `Ok`, or `Taken` if another pass claimed one.
    Claim(Vec<InstId>),
    /// A rewrite: `Ok`, or for an insertion `Values`, or `Taken` if another pass claimed the
    /// instruction.
    Rewrite(Rewrite),
}

/// A rewrite, as the `Rewriter` makes it.
#[derive(Clone)]
pub enum Rewrite {
    /// `op` using `uses`, at frame offset `offset`, at `place`, defining a value of each of `defs`,
    /// which replace `replaces`, one for each if any, in the uses they dominate.
    Insert { place: Place, op: JitResidual, uses: Vec<Value>, defs: Vec<Var>, replaces: Vec<Value>, offset: usize },
    /// The instruction, `op` using `uses`, defining what it did.
    Replace { at: InstId, op: JitResidual, uses: Vec<Value> },
    /// The instruction's one definition is the value, which dominates its uses.
    Identity { at: InstId, value: Value },
    Remove(InstId),
}

/// An answer, borrowing from the graph and its walk's indexes, which outlive the walk.
#[derive(Clone)]
pub enum Answer<'a> {
    /// A pass's first resume, before its first question.
    Start,
    At(InstId),
    Inst(InstView<'a>),
    Operands(Vec<Option<Value>>),
    /// Each Upsilon and the value it stores.
    Upsilons(&'a [(InstId, Value)]),
    Value(Value),
    Values(Vec<Value>),
    Nodes(&'a [NodeId]),
    Succs(&'a [Edge]),
    Insts(Range<InstId>),
    Cycle(Option<&'a Cycle>),
    Dominates(bool),
    Uses(Vec<InstId>),
    Ok,
    Taken,
}

/// An instruction: what it does, in which node and at which frame offset, the values it uses, and
/// those it defines, each of a variable.
#[derive(Clone)]
pub struct InstView<'a> {
    pub op: &'a JitResidual,
    pub node: NodeId,
    pub offset: usize,
    pub uses: &'a [Value],
    pub defs: Defs<'a>,
}

/// The values an instruction defines, in order, each of a variable.
#[derive(Clone, Copy)]
pub struct Defs<'a> {
    first: u32,
    of: &'a [(InstId, Var)],
}

impl Defs<'_> {
    pub fn len(&self) -> usize {
        self.of.len()
    }

    /// Its `k`th definition: the variable, and the value.
    pub fn get(&self, k: usize) -> (Var, Value) {
        (self.of[k].1, Value(self.first + k as u32))
    }

    /// Its one definition, if it has one only.
    pub fn only(&self) -> Option<(Var, Value)> {
        (self.len() == 1).then(|| self.get(0))
    }

    pub fn iter(&self) -> impl Iterator<Item = (Var, Value)> + '_ {
        (0..self.len()).map(|k| self.get(k))
    }
}

/// A pass, boxed, answered from a graph that outlives it. A copy of it is made for each
/// instruction it accepts.
pub trait Pass<'a>: Coroutine<Answer<'a>, Yield = Ask, Return = ()> + Unpin {
    fn clone_box(&self) -> Box<dyn Pass<'a> + 'a>;
}

impl<'a, C: Coroutine<Answer<'a>, Yield = Ask, Return = ()> + Clone + Unpin + 'a> Pass<'a> for C {
    fn clone_box(&self) -> Box<dyn Pass<'a> + 'a> {
        Box::new(self.clone())
    }
}

/// A pass made for a walk of a graph.
pub type MakePass = for<'a> fn(&'a Ssa) -> Box<dyn Pass<'a> + 'a>;

/// Run the passes `make` makes over `ssa` in one walk, and what they rewrote.
pub fn run(ssa: &Ssa, make: &dyn for<'w> Fn(&'w Ssa) -> Vec<Box<dyn Pass<'w> + 'w>>) -> Rewriter {
    let (mut index, mut state, mut rewriter) = (Index::default(), Walk::default(), Rewriter::default());
    index.fill(ssa);
    walk(ssa, &index, &mut state, &mut rewriter, make(ssa));
    rewriter
}

/// Run fresh `passes`, rebuilding the graph with what each round rewrote, until a round rewrites
/// nothing. `changed` sees each rebuilt graph. A round's arrays are kept for the next.
pub fn fixpoint(mut ssa: Ssa, passes: &[MakePass], mut changed: impl FnMut(&Ssa)) -> Ssa {
    let (mut index, mut state, mut rewriter, mut spare) = (Index::default(), Walk::default(), Rewriter::default(), Buffers::default());
    loop {
        let mut stage = Stage::new("passes");
        rewriter.clear();
        index.fill(&ssa);
        walk(&ssa, &index, &mut state, &mut rewriter, passes.iter().map(|make| make(&ssa)).collect());
        if rewriter.is_empty() {
            return ssa;
        }
        stage.next("copy");
        ssa = ssa.rebuild_into(&rewriter, &mut spare);
        drop(stage);
        changed(&ssa);
    }
}

/// One walk of `ssa` running `passes`, into `rewriter`, with `index`, filled for it, and `state`.
fn walk<'a>(ssa: &'a Ssa, index: &'a Index, state: &mut Walk, rewriter: &mut Rewriter, passes: Vec<Box<dyn Pass<'a> + 'a>>) {
    state.fill(ssa);
    Manager { ssa, index, state, rewriter, next: 0, now: 0, watches: Vec::new() }.run(passes);
}

/// Items grouped by a dense key, each key's in the order they were given: one list, and where
/// each key's start in it.
#[derive(Default)]
struct Grouped<T> {
    start: Vec<u32>,
    items: Vec<T>,
}

impl<T: Copy + Default> Grouped<T> {
    /// Group `pairs` by their keys, `keys` of them, its lists keeping their room.
    fn fill(&mut self, keys: usize, pairs: impl Iterator<Item = (usize, T)> + Clone) {
        self.start.clear();
        self.start.resize(keys + 1, 0);
        for (key, _) in pairs.clone() {
            self.start[key + 1] += 1;
        }
        for key in 0..keys {
            self.start[key + 1] += self.start[key];
        }
        self.items.clear();
        self.items.resize(self.start[keys] as usize, T::default());
        // Each key's next free place, kept in the starts and put back after.
        for (key, item) in pairs {
            self.items[self.start[key] as usize] = item;
            self.start[key] += 1;
        }
        for key in (1..=keys).rev() {
            self.start[key] = self.start[key - 1];
        }
        self.start[0] = 0;
    }

    fn get(&self, key: usize) -> &[T] {
        match self.start.get(key..key + 2) {
            Some(&[from, to]) => &self.items[from as usize..to as usize],
            _ => &[],
        }
    }
}

/// What a walk's answers borrow besides the graph: each Phi's Upsilons, and the graph's cycles,
/// found when a pass first needs them.
#[derive(Default)]
struct Index {
    upsilons: Grouped<(InstId, Value)>,
    cycles: std::cell::OnceCell<Vec<Cycle>>,
}

impl Index {
    fn fill(&mut self, ssa: &Ssa) {
        let upsilons = ssa.insts.iter().enumerate().filter_map(|(id, inst)| inst.op.upsilon_phi().map(|phi| (phi.0 as usize, (id, ssa.uses(id)[0]))));
        self.upsilons.fill(ssa.values.len(), upsilons);
        self.cycles.take();
    }
}

/// A walk's state, kept from walk to walk: its order, each node's entry and subtree's exit on its
/// clock, which a node dominates those entered within, the value each value's watch is, the
/// watches to give as the walk leaves each node, and the pass that claimed each instruction.
#[derive(Default)]
struct Walk {
    children: Grouped<NodeId>,
    order: Vec<(NodeId, bool)>,
    stack: Vec<(NodeId, bool)>,
    enter: Vec<usize>,
    exit: Vec<usize>,
    watch_of: Vec<u32>,
    leaving: Vec<Vec<u32>>,
    claimed: Vec<u32>,
}

impl Walk {
    fn fill(&mut self, ssa: &Ssa) {
        let n = ssa.nodes.len();
        self.children.fill(n, (1..n).map(|node| (ssa.idom[node], node)));
        (self.order.clear(), self.stack.clear());
        self.enter.clear();
        self.enter.resize(n, 0);
        self.exit.clear();
        self.exit.resize(n, 0);
        self.watch_of.clear();
        self.watch_of.resize(ssa.values.len(), UNWATCHED);
        self.leaving.iter_mut().for_each(Vec::clear);
        self.leaving.resize_with(n, Vec::new);
        self.claimed.clear();
        self.claimed.resize(ssa.insts.len(), UNCLAIMED);
        let mut clock = 0;
        self.stack.push((0, false));
        while let Some((node, done)) = self.stack.pop() {
            clock += 1;
            if done {
                self.exit[node] = clock;
                self.order.push((node, true));
                continue;
            }
            self.enter[node] = clock;
            self.order.push((node, false));
            self.stack.push((node, true));
            self.stack.extend(self.children.get(node).iter().rev().map(|&child| (child, false)));
        }
    }
}

/// A pass being driven, numbered for its claims.
type Driven<'a> = (u32, Box<dyn Pass<'a> + 'a>);

struct Manager<'a, 'w> {
    ssa: &'a Ssa,
    index: &'a Index,
    state: &'w mut Walk,
    rewriter: &'w mut Rewriter,
    /// The number the next pass driven gets.
    next: u32,
    /// The walk's clock: a node's entry and its subtree's exit each tick it.
    now: usize,
    /// The values passes asked the uses of: each one's uses the walk has met since, and the passes
    /// waiting on them.
    watches: Vec<Watch<'a>>,
}

const UNCLAIMED: u32 = u32::MAX;

/// A value a pass asked the uses of: those the walk has met, and the passes waiting on them.
struct Watch<'a> {
    value: Value,
    uses: Vec<InstId>,
    passes: Vec<Driven<'a>>,
}

const UNWATCHED: u32 = u32::MAX;

impl<'a> Manager<'a, '_> {
    fn run(mut self, passes: Vec<Box<dyn Pass<'a> + 'a>>) {
        let ssa = self.ssa;
        // Each pass, asked what it applies to.
        let mut accepting = Vec::new();
        for mut pass in passes {
            match Pin::new(&mut *pass).resume(Answer::Start) {
                CoroutineState::Yielded(Ask::Accept(accepts)) => accepting.push((accepts, pass)),
                CoroutineState::Yielded(_) => panic!("a pass's first question is what it accepts"),
                CoroutineState::Complete(()) => {}
            }
        }
        for k in 0..self.state.order.len() {
            let (node, done) = self.state.order[k];
            self.now = k + 1;
            if done {
                // The values defined here have no uses past here: those waiting on them are given
                // them all.
                for watch in std::mem::take(&mut self.state.leaving[node]) {
                    let Watch { value, uses, mut passes } = std::mem::replace(&mut self.watches[watch as usize], Watch { value: Value(0), uses: Vec::new(), passes: Vec::new() });
                    self.state.watch_of[value.0 as usize] = UNWATCHED;
                    let last = passes.pop();
                    for pass in passes {
                        self.drive(pass, Answer::Uses(uses.clone()));
                    }
                    if let Some(pass) = last {
                        self.drive(pass, Answer::Uses(uses));
                    }
                }
                continue;
            }
            for inst in ssa.insts_of(node) {
                for &value in ssa.uses(inst) {
                    if let Some(watch) = self.watches.get_mut(self.state.watch_of[value.0 as usize] as usize)
                        && watch.uses.last() != Some(&inst)
                    {
                        watch.uses.push(inst);
                    }
                }
                for (accepts, pass) in &accepting {
                    if accepts(&ssa.insts[inst].op) {
                        let id = self.next;
                        self.next += 1;
                        self.drive((id, pass.clone_box()), Answer::At(inst));
                    }
                }
            }
        }
    }

    /// Resume `pass` with `answer`, and answer what it asks until it waits on the walk or ends.
    fn drive(&mut self, (id, mut pass): Driven<'a>, mut answer: Answer<'a>) {
        let (ssa, index) = (self.ssa, self.index);
        loop {
            let ask = match Pin::new(&mut *pass).resume(answer) {
                CoroutineState::Yielded(ask) => ask,
                CoroutineState::Complete(()) => return,
            };
            answer = match ask {
                Ask::Accept(_) => panic!("a pass asks what it accepts only first"),
                Ask::Inst(inst) => Answer::Inst(view(ssa, inst)),
                Ask::Operands(inst) => Answer::Operands(match &ssa.insts[inst].op {
                    JitResidual::Residual(Residual::ExecWindow(w)) => (0..w.operands().len()).map(|operand| ssa.operand_value(inst, operand)).collect(),
                    _ => Vec::new(),
                }),
                Ask::Def(value) => Answer::At(ssa.values[value.0 as usize].0),
                Ask::Upsilons(phi) => Answer::Upsilons(index.upsilons.get(phi.0 as usize)),
                Ask::EdgeValue { from, phi } => Answer::Value(ssa.edge_value(from, phi)),
                Ask::Preds(node) => Answer::Nodes(ssa.preds(node)),
                Ask::Succs(node) => Answer::Succs(ssa.succs(node)),
                Ask::Dominates(a, b) => {
                    let state = &self.state;
                    Answer::Dominates(state.enter[a] <= state.enter[b] && state.exit[b] <= state.exit[a])
                }
                Ask::Insts(node) => Answer::Insts(ssa.insts_of(node)),
                Ask::Cycle(node) => Answer::Cycle(index.cycles.get_or_init(|| ssa.cycles()).iter().find(|cycle| cycle.contains(node))),
                Ask::Uses(value) => {
                    // Past its definition's subtree, there are none to meet.
                    let defined = ssa.node_of(ssa.values[value.0 as usize].0);
                    if self.now >= self.state.exit[defined] {
                        Answer::Uses(Vec::new())
                    } else {
                        let watch = match self.state.watch_of[value.0 as usize] {
                            UNWATCHED => {
                                self.watches.push(Watch { value, uses: Vec::new(), passes: Vec::new() });
                                self.state.leaving[defined].push(self.watches.len() as u32 - 1);
                                self.state.watch_of[value.0 as usize] = self.watches.len() as u32 - 1;
                                self.watches.len() - 1
                            }
                            watch => watch as usize,
                        };
                        self.watches[watch].passes.push((id, pass));
                        return;
                    }
                }
                Ask::Claim(insts) => self.claim(id, &insts),
                Ask::Rewrite(rewrite) => self.rewrite(id, rewrite),
            };
        }
    }

    /// Claim `insts` for pass `id`: `Taken` if another pass claimed one.
    fn claim(&mut self, id: u32, insts: &[InstId]) -> Answer<'a> {
        if insts.iter().any(|&inst| self.state.claimed[inst] != UNCLAIMED && self.state.claimed[inst] != id) {
            return Answer::Taken;
        }
        insts.iter().for_each(|&inst| self.state.claimed[inst] = id);
        Answer::Ok
    }

    fn rewrite(&mut self, id: u32, rewrite: Rewrite) -> Answer<'a> {
        let ssa = self.ssa;
        let at = match rewrite {
            Rewrite::Insert { place, op, uses, defs, replaces, offset } => {
                return Answer::Values(self.rewriter.insert(ssa, place, op, uses, &defs, &replaces, offset));
            }
            Rewrite::Replace { at, .. } | Rewrite::Identity { at, .. } | Rewrite::Remove(at) => at,
        };
        if let Answer::Taken = self.claim(id, &[at]) {
            return Answer::Taken;
        }
        match rewrite {
            Rewrite::Replace { at, op, uses } => self.rewriter.replace_with(at, op, uses),
            Rewrite::Identity { at, value } => self.rewriter.identity(at, value),
            Rewrite::Remove(at) => self.rewriter.remove(at),
            Rewrite::Insert { .. } => unreachable!(),
        }
        Answer::Ok
    }
}

/// An instruction, borrowed from the graph.
fn view(ssa: &Ssa, at: InstId) -> InstView<'_> {
    let inst = &ssa.insts[at];
    let defs = Defs { first: inst.defs.start, of: &ssa.values[inst.defs.start as usize..inst.defs.end as usize] };
    InstView { op: &inst.op, node: inst.node, offset: inst.offset, uses: ssa.uses(at), defs }
}

/// Whether a residual only computes its outputs from its inputs: no memory, no exit, no guard. A
/// load computes its vreg from the memory it uses.
fn pure(op: &JitResidual) -> bool {
    match op {
        JitResidual::Load(_) => true,
        JitResidual::Residual(res @ Residual::ExecWindow(w)) => w.memory() == Memory::None && w.cells().is_none() && !w.selects() && !is_guard(res),
        JitResidual::Residual(Residual::Emit(e)) => !e.selects(),
        _ => false,
    }
}

/// A Phi all of whose Upsilons store itself or one other value is that value.
pub fn trivial_phis<'a>(_: &'a Ssa) -> Box<dyn Pass<'a> + 'a> {
    Box::new(
        #[coroutine]
        |_: Answer<'a>| {
            let Answer::At(phi) = yield Ask::Accept(|op| op.is_phi()) else { return };
            let Answer::Inst(view) = yield Ask::Inst(phi) else { return };
            let merged = view.defs.get(0).1;
            let Answer::Upsilons(stored) = yield Ask::Upsilons(merged) else { return };
            let mut others = stored.iter().map(|&(_, stored)| stored).filter(|&stored| stored != merged);
            if let Some(other) = others.next()
                && others.all(|stored| stored == other)
            {
                yield Ask::Rewrite(Rewrite::Identity { at: phi, value: other });
            }
        },
    )
}

/// A load of the memory a store defines is the vreg the store stored.
pub fn forward_loads<'a>(_: &'a Ssa) -> Box<dyn Pass<'a> + 'a> {
    Box::new(
        #[coroutine]
        |_: Answer<'a>| {
            let Answer::At(load) = yield Ask::Accept(|op| matches!(op, JitResidual::Load(_))) else { return };
            let Answer::Inst(view) = yield Ask::Inst(load) else { return };
            let Answer::At(def) = yield Ask::Def(view.uses[0]) else { return };
            let Answer::Inst(stored) = yield Ask::Inst(def) else { return };
            if let (JitResidual::Load(slot), JitResidual::Store(to)) = (view.op, stored.op)
                && slot == to
            {
                yield Ask::Rewrite(Rewrite::Identity { at: load, value: stored.uses[0] });
            }
        },
    )
}

/// A pure window op fuses with the pure window op producing one of its operands, if they fuse
/// (`Window::fuse`): the fused op reads what each of them read. The producer, if nothing else uses
/// it, is then a dead definition.
pub fn fusions<'a>(_: &'a Ssa) -> Box<dyn Pass<'a> + 'a> {
    Box::new(
        #[coroutine]
        |_: Answer<'a>| {
            let Answer::At(at) = yield Ask::Accept(|op| pure(op) && matches!(op, JitResidual::Residual(Residual::ExecWindow(_)))) else { return };
            let Answer::Inst(view) = yield Ask::Inst(at) else { return };
            let JitResidual::Residual(Residual::ExecWindow(consumer)) = view.op else { return };
            let Answer::Operands(operands) = yield Ask::Operands(at) else { return };
            for operand in 0..operands.len() {
                let Some(value) = operands[operand] else { continue };
                let Answer::At(def) = yield Ask::Def(value) else { return };
                let Answer::Inst(made) = yield Ask::Inst(def) else { return };
                let JitResidual::Residual(Residual::ExecWindow(producer)) = made.op else { continue };
                if !pure(made.op) {
                    continue;
                }
                let Answer::Operands(made_operands) = yield Ask::Operands(def) else { return };
                // What the fused op reads: each operand's own vreg, or its producer's.
                let fused = consumer.fuse(operand, &**producer).map(|fused| {
                    let reads = fused.operands.iter().zip(fused.op.accesses()).filter(|(_, access)| access.reads());
                    let uses: Option<Vec<Value>> = reads
                        .map(|(source, _)| match *source {
                            Operand::Own(own) => operands[own],
                            Operand::Producer(of) => made_operands[of],
                        })
                        .collect();
                    let uses = uses.unwrap_or_else(|| panic!("fused {}'s operand reads no value", fused.op.name()));
                    (JitResidual::Residual(Residual::ExecWindow(fused.op)), uses)
                });
                let Some((op, uses)) = fused else { continue };
                yield Ask::Rewrite(Rewrite::Replace { at, op, uses });
                return;
            }
        },
    )
}

/// Whether an instruction may be hoisted, if invariant: a pure window op, or a load.
fn hoistable(op: &JitResidual) -> bool {
    pure(op) && matches!(op, JitResidual::Residual(Residual::ExecWindow(_)) | JitResidual::Load(_))
}

/// A pure window op or load of one output, invariant in the cycle it is in, is hoisted out of it if
/// the cycle has a header: a copy of it on each edge entering the cycle, merged by a new Phi of the
/// header, which the cycle's own edges into the header store again, and the instruction that Phi.
/// It is invariant if each value it uses is defined outside the cycle, or is a Phi of the header
/// that the cycle's own edges store unchanged. An op using one hoisted is invariant once it is, so
/// a chain of them leaves one a round.
pub fn licm<'a>(_: &'a Ssa) -> Box<dyn Pass<'a> + 'a> {
    Box::new(
        #[coroutine]
        |_: Answer<'a>| {
            let Answer::At(at) = yield Ask::Accept(hoistable) else { return };
            let Answer::Inst(view) = yield Ask::Inst(at) else { return };
            let Some((var, _)) = view.defs.only() else { return };
            let Answer::Cycle(Some(cycle)) = yield Ask::Cycle(view.node) else { return };
            let Some(header) = cycle.header else { return };
            // Which of its uses are the header's Phis, which each edge into it gives a value.
            let mut phis = Vec::new();
            for &used in view.uses {
                let Answer::At(def) = yield Ask::Def(used) else { return };
                let Answer::Inst(defined) = yield Ask::Inst(def) else { return };
                if !cycle.contains(defined.node) {
                    phis.push(false);
                    continue;
                }
                if !(defined.op.is_phi() && defined.node == header) {
                    return;
                }
                let Answer::Upsilons(stored) = yield Ask::Upsilons(used) else { return };
                for &(upsilon, value) in stored {
                    let Answer::Inst(upsilon) = yield Ask::Inst(upsilon) else { return };
                    if cycle.contains(upsilon.node) && value != used {
                        return;
                    }
                }
                phis.push(true);
            }
            let Answer::Ok = yield Ask::Claim(vec![at]) else { return };
            let Answer::Values(merged) = yield Ask::Rewrite(Rewrite::Insert { place: Place::Start(header), op: JitResidual::Phi(var), uses: Vec::new(), defs: vec![var], replaces: Vec::new(), offset: 0 }) else { return };
            let phi = merged[0];
            for &(pred, _) in &cycle.entries {
                let mut uses = view.uses.to_vec();
                for k in 0..uses.len() {
                    if phis[k] {
                        let Answer::Value(value) = yield (Ask::EdgeValue { from: pred, phi: uses[k] }) else { return };
                        uses[k] = value;
                    }
                }
                let place = Place::Edge(pred, header);
                let Answer::Values(copy) = yield Ask::Rewrite(Rewrite::Insert { place, op: view.op.clone(), uses, defs: vec![var], replaces: Vec::new(), offset: view.offset }) else { return };
                yield Ask::Rewrite(Rewrite::Insert { place, op: JitResidual::Upsilon { phi }, uses: copy, defs: Vec::new(), replaces: Vec::new(), offset: 0 });
            }
            let Answer::Nodes(preds) = yield Ask::Preds(header) else { return };
            for &pred in preds.iter().filter(|&&pred| cycle.contains(pred)) {
                yield Ask::Rewrite(Rewrite::Insert { place: Place::Edge(pred, header), op: JitResidual::Upsilon { phi }, uses: vec![phi], defs: Vec::new(), replaces: Vec::new(), offset: 0 });
            }
            yield Ask::Rewrite(Rewrite::Identity { at, value: phi });
        },
    )
}

/// An exit takes a copy of each store whose memory it observes from another node, just before it:
/// its snapshot of that slot. The copy replaces the store's memory there. A store only exits
/// observed then has no use left, and is dead.
pub fn snapshot_stores<'a>(_: &'a Ssa) -> Box<dyn Pass<'a> + 'a> {
    Box::new(
        #[coroutine]
        |_: Answer<'a>| {
            let Answer::At(exit) = yield Ask::Accept(|op| op.leaves()) else { return };
            let Answer::Inst(view) = yield Ask::Inst(exit) else { return };
            for &memory in view.uses {
                let Answer::At(def) = yield Ask::Def(memory) else { return };
                let Answer::Inst(store) = yield Ask::Inst(def) else { return };
                if !matches!(store.op, JitResidual::Store(_)) || store.node == view.node {
                    continue;
                }
                let (place, var) = (Place::Before(exit), store.defs.get(0).0);
                yield Ask::Rewrite(Rewrite::Insert { place, op: store.op.clone(), uses: store.uses.to_vec(), defs: vec![var], replaces: vec![memory], offset: store.offset });
            }
        },
    )
}

/// A pure residual, or a store, whose one definition is never used is removed: a store nothing
/// observes before its slot is stored again is dead.
pub fn dead_defs<'a>(_: &'a Ssa) -> Box<dyn Pass<'a> + 'a> {
    Box::new(
        #[coroutine]
        |_: Answer<'a>| {
            let Answer::At(at) = yield Ask::Accept(|op| pure(op) || matches!(op, JitResidual::Store(_))) else { return };
            let Answer::Inst(view) = yield Ask::Inst(at) else { return };
            let Some((_, value)) = view.defs.only() else { return };
            let Answer::Uses(uses) = yield Ask::Uses(value) else { return };
            if uses.is_empty() {
                yield Ask::Rewrite(Rewrite::Remove(at));
            }
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lboxed::LBoxed;
    use crate::specialize::{Specializer, ThunkRef};
    use crate::jit::jump_targets;
    use crate::ssa::{Action, Equal, NodeId, NodeKind, RegionBlock, Value};
    use crate::vm::{BlockId, LType, RunState};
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
    windowed!(Konst, [], [], |owner, state, base| (out d) {
        *d = LBoxed::NIL;
    });
    windowed!(writes Store, [], [], |owner, state, base| (a) {
        core::hint::black_box(a);
    });
    windowed!(Add2, [], [], |owner, state, base| (a, b, out d) {
        *d = LBoxed::from_bits(a.bits() ^ b.bits());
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

    fn first_node(ssa: &Ssa, block: usize) -> NodeId {
        ssa.nodes.iter().position(|n| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block) && ebb.start == 0)).unwrap()
    }

    /// The value of `var` the Phi at the start of `block` defines.
    fn phi(ssa: &Ssa, block: usize, var: Var) -> Value {
        let inst = ssa.insts_of(first_node(ssa, block)).find(|&i| matches!(ssa.insts[i].op, JitResidual::Phi(v) if v == var)).unwrap();
        Value(ssa.insts[inst].defs.start)
    }

    fn incoming(ssa: &Ssa, block: usize, var: Var) -> Value {
        let entry = ssa.nodes.iter().position(|n| n.kind == NodeKind::Entry(BlockId(block))).unwrap();
        let inst = ssa.insts_of(entry).find(|&i| matches!(ssa.insts[i].op, JitResidual::Incoming(v) if v == var)).unwrap();
        Value(ssa.insts[inst].defs.start)
    }

    #[test]
    fn loop_phi_of_an_unchanged_slot_is_its_incoming_value() {
        let body = [exec(Store::new(&[1])), exec(Bump::new(&[2])), guard(2), thunk(), Residual::Jump(BlockId(0))];
        let ssa = fixpoint(build(&[block(0, &body)]), &[trivial_phis], |_| {});
        ssa.verify();
        let phi_of = |var: Var| ssa.insts_of(first_node(&ssa, 0)).find(|&i| matches!(ssa.insts[i].op, JitResidual::Phi(v) if v == var));
        // Slot 1's memory is as the loop was entered: the load of it reads the incoming value.
        assert!(phi_of(Var::Slot(1)).is_none());
        let load = ssa.insts.iter().position(|inst| matches!(inst.op, JitResidual::Load(1))).unwrap();
        assert_eq!(ssa.uses(load), &[incoming(&ssa, 0, Var::Slot(1))]);
        // Bumped and stored each time round, slot 2 and the state merge two values.
        assert!(phi_of(Var::Slot(2)).is_some() && phi_of(Var::State).is_some());
    }

    #[test]
    fn copies_on_both_ways_are_no_trivial_phi() {
        // Both ways copy slot 0 to slot 1: two stores, each its own memory, which the merge's Phi
        // merges. That they store one value is for forwarding through the Phi to find.
        let entry = [guard(0), Residual::Jump(BlockId(1)), Residual::Jump(BlockId(2))];
        let left = [exec(Copy::new(&[0, 1])), Residual::Jump(BlockId(3))];
        let right = [exec(Copy::new(&[0, 1])), Residual::Jump(BlockId(3))];
        let last = [exec(Store::new(&[1])), thunk()];
        let ssa = fixpoint(build(&[block(0, &entry), block(1, &left), block(2, &right), block(3, &last)]), &[trivial_phis], |_| {});
        ssa.verify();
        let merged = phi(&ssa, 3, Var::Slot(1));
        let stored: Vec<Value> = ssa.upsilons()[&merged].iter().map(|&i| ssa.uses(i)[0]).collect();
        assert_eq!(stored.len(), 2);
        assert!(stored[0] != stored[1] && !stored.contains(&merged));
    }

    #[test]
    fn unused_pure_output_is_removed() {
        let residuals = [exec(Konst::new(&[1])), exec(Konst::new(&[1])), exec(Store::new(&[1])), thunk()];
        let ssa = fixpoint(build(&[block(0, &residuals)]), &[dead_defs], |_| {});
        ssa.verify();
        let ops: Vec<String> = ssa.insts.iter().filter(|inst| matches!(inst.op, JitResidual::Residual(_))).map(|inst| inst.op.to_string()).collect();
        assert_eq!(ops.iter().filter(|op| op.contains("Konst")).count(), 1);
        assert_eq!(ops.len(), 3);
    }

    #[test]
    fn loaded_constant_fuses_into_its_bit_op() {
        use crate::library::{BitBinary, BitBinaryK};
        const LSHIFT: u8 = 3;
        let k = crate::generators::LoadK::new(LBoxed::from_int(8).bits(), &[2]);
        let residuals = [exec(k), exec(BitBinary::<LSHIFT, true, true>::new(&[1, 2, 3])), exec(Store::new(&[3])), exec(Konst::new(&[2])), thunk()];
        let ssa = fixpoint(build(&[block(0, &residuals)]), &[forward_loads, fusions, dead_defs], |_| {});
        ssa.verify();
        let fused = ssa.insts.iter().position(|inst| inst.op.to_string().contains("BitBinary")).unwrap();
        let JitResidual::Residual(Residual::ExecWindow(w)) = &ssa.insts[fused].op else { panic!("a window op") };
        let fused_op = w.as_any().downcast_ref::<BitBinaryK<LSHIFT, true>>().expect("BitBinaryK");
        assert_eq!(fused_op.y, 8);
        // It reads slot 1 as the region was entered.
        let [x] = ssa.uses(fused) else { panic!("one operand read") };
        let load = ssa.values[x.0 as usize].0;
        assert!(matches!(ssa.insts[load].op, JitResidual::Load(1)));
        assert_eq!(ssa.uses(load), &[phi(&ssa, 0, Var::Slot(1))]);
        // The constant, used by nothing else, is gone.
        assert!(ssa.insts.iter().all(|inst| !inst.op.to_string().contains("LoadK")));
    }

    #[test]
    fn constant_an_exit_needs_stays_after_fusing() {
        use crate::library::BitBinary;
        const LSHIFT: u8 = 3;
        let k = crate::generators::LoadK::new(LBoxed::from_int(8).bits(), &[2]);
        let residuals = [exec(k), exec(BitBinary::<LSHIFT, true, true>::new(&[1, 2, 3])), thunk()];
        let ssa = fixpoint(build(&[block(0, &residuals)]), &[forward_loads, fusions, dead_defs], |_| {});
        ssa.verify();
        assert!(ssa.insts.iter().any(|inst| inst.op.to_string().contains("BitBinaryK")));
        assert!(ssa.insts.iter().any(|inst| inst.op.to_string().contains("LoadK")));
    }

    /// The instructions of a node, by what they do.
    fn ops_of(ssa: &Ssa, node: NodeId) -> Vec<String> {
        ssa.insts_of(node).map(|i| ssa.insts[i].op.to_string()).collect()
    }

    fn residual_at(ssa: &Ssa, name: &str) -> InstId {
        (0..ssa.insts.len()).find(|&i| matches!(ssa.nodes[ssa.node_of(i)].kind, NodeKind::Ebb(_)) && ssa.insts[i].op.to_string().contains(name)).unwrap()
    }


    /// How many of the instructions in `block`'s code do what `name` names.
    fn count_in(ssa: &Ssa, block: usize, name: &str) -> usize {
        let nodes = (0..ssa.nodes.len()).filter(|&node| matches!(ssa.nodes[node].kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block)));
        nodes.flat_map(|node| ssa.insts_of(node)).filter(|&i| ssa.insts[i].op.to_string().contains(name)).count()
    }

    /// The value the store into `slot` in `block`'s code stores.
    fn stored_in(ssa: &Ssa, block: usize, slot: usize) -> Value {
        let nodes: Vec<NodeId> = (0..ssa.nodes.len()).filter(|&node| matches!(ssa.nodes[node].kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block))).collect();
        let store = nodes.into_iter().flat_map(|node| ssa.insts_of(node)).find(|&i| matches!(ssa.insts[i].op, JitResidual::Store(s) if s == slot)).unwrap();
        ssa.uses(store)[0]
    }

    #[test]
    fn invariant_op_leaves_its_loop() {
        // A loop entered only from outside the region: its virtual entry is its one way in.
        let body = [exec(Konst::new(&[3])), exec(Bump::new(&[2])), guard(2), thunk(), Residual::Jump(BlockId(0))];
        let ssa = fixpoint(build(&[block(0, &body)]), &[forward_loads, licm], |ssa| ssa.verify());
        ssa.verify();
        assert_eq!(count_in(&ssa, 0, "Konst"), 0);
        assert_eq!(count_in(&ssa, 0, "Bump"), 1, "bumped every time round, it stays");
        let entry = ssa.nodes.iter().position(|n| n.kind == NodeKind::Entry(BlockId(0))).unwrap();
        assert_eq!(ops_of(&ssa, entry).iter().filter(|op| op.contains("Konst")).count(), 1);
        // The loop stores the value its header merges, which its own way round stores again.
        let merged = stored_in(&ssa, 0, 3);
        let phi = ssa.values[merged.0 as usize].0;
        assert!(ssa.insts[phi].op.is_phi() && matches!(ssa.nodes[ssa.node_of(phi)].kind, NodeKind::Ebb(ebb) if ebb.start == 0));
    }

    #[test]
    fn invariant_chain_leaves_one_a_round() {
        let body = [exec(Konst::new(&[3])), exec(Add2::new(&[3, 3, 4])), exec(Bump::new(&[2])), guard(2), thunk(), Residual::Jump(BlockId(0))];
        let built = build(&[block(0, &body)]);
        let konst = residual_at(&built, "Konst");
        // One walk hoists the constant only: the op using it is invariant once its loads are
        // forwarded the constant, and the constant is gone.
        let first = run(&built, &|ssa| vec![forward_loads(ssa), licm(ssa)]);
        let copies: Vec<String> = first.inserts.iter().filter(|(_, inserted)| matches!(inserted.op, JitResidual::Residual(_))).map(|(_, inserted)| inserted.op.to_string()).collect();
        assert!(!copies.is_empty() && copies.iter().all(|op| op.contains("Konst")), "{copies:?}");
        assert!(first.actions.iter().any(|&(at, ref action)| at == konst && matches!(action, Action::Identity(_))));
        let ssa = fixpoint(built, &[forward_loads, licm], |ssa| ssa.verify());
        assert_eq!(count_in(&ssa, 0, "Konst") + count_in(&ssa, 0, "Add2"), 0);
        let entry = ssa.nodes.iter().position(|n| n.kind == NodeKind::Entry(BlockId(0))).unwrap();
        let ops = ops_of(&ssa, entry);
        let (k, a) = (ops.iter().position(|op| op.contains("Konst")).unwrap(), ops.iter().position(|op| op.contains("Add2")).unwrap());
        assert!(k < a, "the copies in the order they compute: {ops:?}");
    }

    #[test]
    fn entry_from_a_branching_block_gets_a_block_on_its_edge() {
        let entry = [Residual::Branch { hot: BlockId(1), cold: BlockId(2) }];
        let body = [exec(Konst::new(&[3])), exec(Bump::new(&[2])), guard(2), thunk(), Residual::Jump(BlockId(1))];
        let other = [thunk()];
        let ssa = fixpoint(build(&[block(0, &entry), block(1, &body), block(2, &other)]), &[licm], |ssa| ssa.verify());
        ssa.verify();
        let edge = ssa.nodes.iter().position(|n| matches!(n.kind, NodeKind::Edge { .. })).expect("a block on the branch's edge into the loop");
        assert!(ops_of(&ssa, edge).iter().any(|op| op.contains("Konst")));
        // The loop's virtual entry has its own copy.
        let virtual_entry = ssa.nodes.iter().position(|n| n.kind == NodeKind::Entry(BlockId(1))).unwrap();
        assert!(ops_of(&ssa, virtual_entry).iter().any(|op| op.contains("Konst")));
        // The branch's label stays on its edge.
        let branch = ssa.nodes.iter().position(|n| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(0))).unwrap();
        let NodeKind::Edge { from, .. } = ssa.nodes[edge].kind else { unreachable!() };
        assert_eq!(from, branch);
        let to_edge = ssa.succs(branch).iter().find(|succ| succ.to == edge).unwrap();
        assert_eq!(to_edge.label, "hot");
    }

    #[test]
    fn branching_back_edge_stores_the_hoisted_phi() {
        // Entered from a branch as well as from outside the region, the loop goes round from a
        // branch that can also leave it.
        let entry = [Residual::Branch { hot: BlockId(1), cold: BlockId(3) }];
        let header = [exec(Bump::new(&[2])), Residual::Jump(BlockId(2))];
        let body = [exec(Konst::new(&[3])), exec(Store::new(&[3])), Residual::Branch { hot: BlockId(1), cold: BlockId(3) }];
        let out = [thunk()];
        let ssa = fixpoint(build(&[block(0, &entry), block(1, &header), block(2, &body), block(3, &out)]), &[licm], |ssa| ssa.verify());
        ssa.verify();
        assert_eq!(count_in(&ssa, 2, "Konst"), 0);
    }

    #[test]
    fn chain_hoisted_through_a_block_on_an_edge_keeps_its_upsilons() {
        // The second round hoists through the block on the branch's edge the first made: the
        // branch still stores into the loop's Phis.
        let entry = [Residual::Branch { hot: BlockId(1), cold: BlockId(2) }];
        let body = [exec(Konst::new(&[3])), exec(Add2::new(&[3, 3, 4])), exec(Bump::new(&[2])), guard(2), thunk(), Residual::Jump(BlockId(1))];
        let other = [thunk()];
        let ssa = fixpoint(build(&[block(0, &entry), block(1, &body), block(2, &other)]), &[forward_loads, licm], |ssa| ssa.verify());
        ssa.verify();
        assert_eq!(count_in(&ssa, 1, "Add2"), 0);
    }

    /// The node of `block`'s segment starting at residual `start`.
    fn segment(ssa: &Ssa, block: usize, start: usize) -> NodeId {
        ssa.nodes.iter().position(|n| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block) && ebb.start == start)).unwrap()
    }

    /// The number of `op`s in a node.
    fn count(ssa: &Ssa, node: NodeId, op: &str) -> usize {
        ops_of(ssa, node).iter().filter(|o| *o == op).count()
    }

    #[test]
    fn store_stored_again_goes_into_the_exit_only() {
        // Slot 1 is stored, then the guard, then stored again: only the side exit observes the
        // first store, which it takes, so the store is dead.
        let residuals = [exec(Copy::new(&[0, 1])), guard(0), thunk(), exec(Copy::new(&[2, 1])), thunk()];
        let ssa = fixpoint(build(&[block(0, &residuals)]), &[snapshot_stores, dead_defs], |ssa| ssa.verify());
        ssa.verify();
        let (guarded, exit, after) = (segment(&ssa, 0, 0), segment(&ssa, 0, 2), segment(&ssa, 0, 3));
        assert_eq!((count(&ssa, guarded, "store s1"), count(&ssa, exit, "store s1"), count(&ssa, after, "store s1")), (0, 1, 1));
        // The exit's store is its snapshot, before it.
        let exit_ops = ops_of(&ssa, exit);
        assert!(exit_ops.iter().position(|op| op == "store s1") < exit_ops.iter().position(|op| op == "thunk"));
    }

    #[test]
    fn exit_past_a_jump_takes_the_store() {
        let entry = [exec(Copy::new(&[0, 1])), Residual::Jump(BlockId(1))];
        let next = [guard(0), thunk(), exec(Copy::new(&[2, 1])), thunk()];
        let ssa = fixpoint(build(&[block(0, &entry), block(1, &next)]), &[snapshot_stores, dead_defs], |ssa| ssa.verify());
        ssa.verify();
        assert_eq!(count(&ssa, segment(&ssa, 0, 0), "store s1"), 0);
        assert_eq!(count(&ssa, segment(&ssa, 1, 1), "store s1"), 1);
    }

    #[test]
    fn store_read_on_the_hot_path_stays_and_exits_take_copies() {
        // The load of slot 1 keeps the store where it is; each exit past another node takes its own.
        let residuals = [exec(Copy::new(&[0, 1])), guard(0), thunk(), exec(Konst::new(&[3])), exec(Store::new(&[1])), thunk()];
        let mut rounds = 0;
        let ssa = fixpoint(build(&[block(0, &residuals)]), &[snapshot_stores, dead_defs], |ssa| {
            ssa.verify();
            rounds += 1;
        });
        assert_eq!(rounds, 1, "the exits' copies are in their nodes, so they take nothing again");
        let (guarded, exit, after) = (segment(&ssa, 0, 0), segment(&ssa, 0, 2), segment(&ssa, 0, 3));
        assert_eq!((count(&ssa, guarded, "store s1"), count(&ssa, exit, "store s1"), count(&ssa, after, "store s1")), (1, 1, 1));
    }

    #[test]
    fn exit_past_a_guards_fail_path_into_the_region_takes_the_store() {
        // The guard fails to block 1, compiled in the region, which reads slot 1 and exits: the read
        // keeps the store, and the exit takes its own.
        let residuals = [exec(Copy::new(&[0, 1])), guard(0), Residual::Jump(BlockId(1)), exec(Copy::new(&[2, 1])), thunk()];
        let other = [exec(Store::new(&[1])), thunk()];
        let ssa = fixpoint(build(&[block(0, &residuals), block(1, &other)]), &[snapshot_stores, dead_defs], |ssa| ssa.verify());
        ssa.verify();
        assert_eq!((count(&ssa, segment(&ssa, 0, 0), "store s1"), count(&ssa, segment(&ssa, 1, 0), "store s1")), (1, 1));
    }

    #[test]
    fn output_an_exit_uses_is_kept() {
        let residuals = [exec(Konst::new(&[1])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        assert!(run(&ssa, &|ssa| vec![dead_defs(ssa)]).is_empty());
    }

    #[test]
    fn second_claim_on_an_instruction_is_taken() {
        let residuals = [exec(Konst::new(&[1])), exec(Konst::new(&[1])), exec(Store::new(&[1])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        let taken = Rc::new(RefCell::new(Vec::new()));
        let seen = taken.clone();
        // A pass removing every Konst, and another, which finds them taken.
        fn remover<'w>(_: &'w Ssa) -> Box<dyn Pass<'w> + 'w> {
            Box::new(
                #[coroutine]
                |_: Answer<'w>| {
                    let Answer::At(at) = yield Ask::Accept(|op| op.to_string().contains("Konst")) else { return };
                    yield Ask::Rewrite(Rewrite::Remove(at));
                },
            )
        }
        fn late<'w>(_: &'w Ssa, seen: Rc<RefCell<Vec<bool>>>) -> Box<dyn Pass<'w> + 'w> {
            Box::new(
                #[coroutine]
                move |_: Answer<'w>| {
                    let Answer::At(at) = yield Ask::Accept(|op| op.to_string().contains("Konst")) else { return };
                    let answer = yield Ask::Rewrite(Rewrite::Remove(at));
                    seen.borrow_mut().push(matches!(answer, Answer::Taken));
                },
            )
        }
        run(&ssa, &|ssa| vec![remover(ssa), late(ssa, seen.clone())]);
        assert_eq!(*taken.borrow(), vec![true, true]);
    }
}
