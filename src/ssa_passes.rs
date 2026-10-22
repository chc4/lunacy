//! Passes over a region's SSA graph, each a coroutine the pass manager drives through one walk of
//! the graph in dominator-tree preorder.
//!
//! A pass is like a Datalog rule run as a state machine. Its first question, `Accept`, names the
//! instructions it applies to, and a copy of it is resumed at each. From there it asks about what
//! it found: what the walk will meet later is streamed to it (`Uses`), and what it may already
//! have passed is answered at once from an index (`Inst`, `Upsilons`, `Defs`). The uses of an
//! e-class are complete once the walk leaves every subtree its values are defined in, since a
//! definition dominates its uses, so a pass waiting on them is then told `Done`: past that, it can
//! reason about all of them, or none.
//!
//! Rewrites go to a `Rewriter`, the first claim on an instruction winning, and the walk's are all
//! made by one rebuild, which copies the graph. A fused op's uses are the SSA values it reads,
//! wherever their slots are by then, which lowering the graph out of SSA will have to keep.
//! `fixpoint` runs passes until a round rewrites nothing.

use std::collections::HashSet;
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use rustc_hash::FxBuildHasher;

use crate::jit::is_guard;
use crate::specialize::Residual;
use crate::ssa::{Cycle, EClass, InstId, JitResidual, Rewriter, Ssa, Stage, Value, Var};
use crate::window::{Memory, Operand};

/// What a pass asks the pass manager.
#[derive(Clone)]
pub enum Ask {
    /// The instructions it applies to: its first question. A copy of it is resumed at each, with
    /// `At`.
    Accept(fn(&JitResidual) -> bool),
    /// What an instruction is: `Inst`.
    Inst(InstId),
    /// The Upsilons storing into a Phi: `Upsilons`.
    Upsilons(InstId),
    /// The instructions defining an e-class's values: `Defs`.
    Defs(EClass),
    /// The next use of an e-class past where the walk is: `Use`, or `Done` once there can be none.
    Uses(EClass),
    /// A rewrite: `Ok`, or `Taken` if another pass rewrote the instruction already.
    Rewrite(Rewrite),
}

#[derive(Clone)]
pub enum Rewrite {
    /// The e-classes are one value on every path.
    Same(EClass, EClass),
    InsertBefore(InstId, Residual),
    Replace(InstId, Residual),
    Remove(InstId),
    /// The window op at the instruction, its `operand`th operand produced by the window op at
    /// `producer`, as one op, if it fuses with it (`Window::fuse`): `Ok`, or `Refused`.
    Fuse { at: InstId, operand: usize, producer: InstId },
    /// The load at the instruction, of the memory a store defines, is the vreg the store stored:
    /// `Ok`, or `Refused` if it isn't.
    Forward(InstId),
    /// The instruction, a pure window op or load of one output invariant in the cycle it is in, hoisted
    /// out of it (`Rewriter::hoist`): `Ok`, or `Refused` if it isn't, or its cycle has no header.
    Hoist(InstId),
}

#[derive(Clone)]
pub enum Answer {
    /// A pass's first resume, before its first question.
    Start,
    At(InstId),
    Inst(InstView),
    /// Each Upsilon and the e-class it stores.
    Upsilons(Vec<(InstId, EClass)>),
    Defs(Vec<InstId>),
    Use(InstId),
    Done,
    Ok,
    Taken,
    Refused,
}

/// An instruction: what it does, and the e-classes it defines, each of a variable, and uses; for a
/// window op, also the e-class of each operand it reads.
#[derive(Clone)]
pub struct InstView {
    pub op: JitResidual,
    pub defs: Vec<(Var, EClass)>,
    pub uses: Vec<EClass>,
    pub operands: Vec<Option<EClass>>,
}

/// A pass, boxed. A copy of it is made for each instruction it accepts.
pub trait Pass: Coroutine<Answer, Yield = Ask, Return = ()> + Unpin {
    fn clone_box(&self) -> Box<dyn Pass>;
}

impl<C: Coroutine<Answer, Yield = Ask, Return = ()> + Clone + Unpin + 'static> Pass for C {
    fn clone_box(&self) -> Box<dyn Pass> {
        Box::new(self.clone())
    }
}

/// Run `passes` over `ssa` in one walk, and what they rewrote.
pub fn run(ssa: &Ssa, passes: Vec<Box<dyn Pass>>) -> Rewriter {
    Manager::new(ssa).run(passes)
}

/// Run fresh `passes`, rebuilding the graph with what each round rewrote, until a round rewrites
/// nothing. `changed` sees each rebuilt graph.
pub fn fixpoint(mut ssa: Ssa, passes: &[fn() -> Box<dyn Pass>], mut changed: impl FnMut(&Ssa)) -> Ssa {
    loop {
        let mut stage = Stage::new("passes");
        let rewriter = run(&ssa, passes.iter().map(|pass| pass()).collect());
        if rewriter.is_empty() {
            return ssa;
        }
        stage.next("copy");
        ssa = ssa.rebuild(&rewriter);
        drop(stage);
        changed(&ssa);
    }
}

/// Items grouped by a dense key, each key's in the order they were given: one list, and where
/// each key's start in it.
struct Grouped<T> {
    start: Vec<u32>,
    items: Vec<T>,
}

impl<T> Grouped<T> {
    fn new(keys: usize, mut pairs: Vec<(usize, T)>) -> Self {
        pairs.sort_by_key(|&(key, _)| key);
        let mut start = vec![0u32; keys + 1];
        for &(key, _) in &pairs {
            start[key + 1] += 1;
        }
        for key in 0..keys {
            start[key + 1] += start[key];
        }
        Grouped { start, items: pairs.into_iter().map(|(_, item)| item).collect() }
    }

    fn get(&self, key: usize) -> &[T] {
        match self.start.get(key..key + 2) {
            Some(&[from, to]) => &self.items[from as usize..to as usize],
            _ => &[],
        }
    }
}

struct Manager<'a> {
    ssa: &'a Ssa,
    /// Each Phi's Upsilons, by the Phi's instruction.
    upsilons: Grouped<(InstId, EClass)>,
    /// Each e-class's definitions.
    defs: Grouped<InstId>,
    /// Each e-class's uses are all past once the walk's clock is past this.
    complete: Vec<usize>,
    /// The walk's clock: a node's entry and its subtree's exit each tick it.
    now: usize,
    waiting: Vec<Vec<Box<dyn Pass>>>,
    rewriter: Rewriter,
    claimed: HashSet<InstId, FxBuildHasher>,
    /// The graph's cycles, found when a pass first needs them.
    cycles: std::cell::OnceCell<Vec<Cycle>>,
}

impl<'a> Manager<'a> {
    fn new(ssa: &'a Ssa) -> Self {
        let classes = ssa.classes.iter().map(|class| class.0 as usize + 1).max().unwrap_or(0);
        let (mut upsilons, mut defs) = (Vec::new(), Vec::with_capacity(ssa.values.len()));
        for (id, inst) in ssa.insts.iter().enumerate() {
            if let Some(phi) = inst.op.upsilon_phi() {
                upsilons.push((ssa.values[phi.0 as usize].0, (id, ssa.class(ssa.uses(id)[0]))));
            }
            defs.extend(ssa.defs(id).map(|(_, value)| (ssa.class(value).0 as usize, id)));
        }
        Manager {
            ssa,
            upsilons: Grouped::new(ssa.insts.len(), upsilons),
            defs: Grouped::new(classes, defs),
            complete: vec![usize::MAX; classes],
            now: 0,
            waiting: std::iter::repeat_with(Vec::new).take(classes).collect(),
            rewriter: Rewriter::default(),
            claimed: HashSet::default(),
            cycles: std::cell::OnceCell::new(),
        }
    }

    fn run(mut self, passes: Vec<Box<dyn Pass>>) -> Rewriter {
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
        // The walk's order, and each node's subtree's exit on its clock.
        let children = Grouped::new(ssa.nodes.len(), (1..ssa.nodes.len()).map(|node| (ssa.idom[node], node)).collect());
        let mut order = Vec::new();
        let mut exit = vec![0; ssa.nodes.len()];
        let (mut clock, mut walk) = (0, vec![(0, false)]);
        while let Some((node, done)) = walk.pop() {
            clock += 1;
            if done {
                exit[node] = clock;
                order.push((node, true));
                continue;
            }
            order.push((node, false));
            walk.push((node, true));
            walk.extend(children.get(node).iter().rev().map(|&child| (child, false)));
        }
        let mut completes_at = Vec::new();
        for class in 0..self.complete.len() {
            if let Some(at) = self.defs.get(class).iter().map(|&inst| exit[ssa.node_of(inst)]).max() {
                self.complete[class] = at;
                completes_at.push((at, EClass(class as u32)));
            }
        }
        let completes_at = Grouped::new(clock + 1, completes_at);

        let mut used = Vec::new();
        for (node, done) in order {
            self.now += 1;
            if done {
                for &class in completes_at.get(self.now) {
                    for pass in std::mem::take(&mut self.waiting[class.0 as usize]) {
                        self.drive(pass, Answer::Done);
                    }
                }
                continue;
            }
            for inst in ssa.insts_of(node) {
                used.clear();
                used.extend(ssa.uses(inst).iter().map(|&value| ssa.class(value)));
                used.sort_unstable();
                used.dedup();
                for &class in &used {
                    for pass in std::mem::take(&mut self.waiting[class.0 as usize]) {
                        self.drive(pass, Answer::Use(inst));
                    }
                }
                for (accepts, pass) in &accepting {
                    if accepts(&ssa.insts[inst].op) {
                        self.drive(pass.clone_box(), Answer::At(inst));
                    }
                }
            }
        }
        for pass in std::mem::take(&mut self.waiting).into_iter().flatten() {
            self.drive(pass, Answer::Done);
        }
        self.rewriter
    }

    /// Resume `pass` with `answer`, and answer what it asks until it waits on the walk or ends.
    fn drive(&mut self, mut pass: Box<dyn Pass>, mut answer: Answer) {
        loop {
            let ask = match Pin::new(&mut *pass).resume(answer) {
                CoroutineState::Yielded(ask) => ask,
                CoroutineState::Complete(()) => return,
            };
            answer = match ask {
                Ask::Accept(_) => panic!("a pass asks what it accepts only first"),
                Ask::Inst(inst) => Answer::Inst(self.view(inst)),
                Ask::Upsilons(phi) => Answer::Upsilons(self.upsilons.get(phi).to_vec()),
                Ask::Defs(class) => Answer::Defs(self.defs.get(class.0 as usize).to_vec()),
                Ask::Uses(class) => {
                    if self.complete.get(class.0 as usize).is_none_or(|&at| at == usize::MAX || self.now >= at) {
                        Answer::Done
                    } else {
                        self.waiting[class.0 as usize].push(pass);
                        return;
                    }
                }
                Ask::Rewrite(rewrite) => self.rewrite(rewrite),
            };
        }
    }

    fn view(&self, at: InstId) -> InstView {
        let ssa = self.ssa;
        let inst = &ssa.insts[at];
        let operands = match &inst.op {
            JitResidual::Residual(Residual::ExecWindow(w)) => w
                .operands()
                .iter()
                .zip(w.accesses())
                .enumerate()
                .map(|(operand, _)| ssa.operand_value(at, operand).map(|value| ssa.class(value)))
                .collect(),
            _ => Vec::new(),
        };
        InstView {
            op: inst.op.clone(),
            defs: ssa.defs(at).map(|(var, value)| (var, ssa.class(value))).collect(),
            uses: ssa.uses(at).iter().map(|&value| ssa.class(value)).collect(),
            operands,
        }
    }

    fn rewrite(&mut self, rewrite: Rewrite) -> Answer {
        let at = match &rewrite {
            Rewrite::Same(a, b) => {
                if a != b {
                    self.rewriter.same(*a, *b);
                }
                return Answer::Ok;
            }
            Rewrite::InsertBefore(at, _)
            | Rewrite::Replace(at, _)
            | Rewrite::Remove(at)
            | Rewrite::Fuse { at, .. }
            | Rewrite::Forward(at)
            | Rewrite::Hoist(at) => *at,
        };
        if self.claimed.contains(&at) {
            return Answer::Taken;
        }
        let ssa = self.ssa;
        match rewrite {
            Rewrite::InsertBefore(at, res) => self.rewriter.insert_before(ssa, at, res),
            Rewrite::Replace(at, res) => self.rewriter.replace(ssa, at, res),
            Rewrite::Remove(at) => self.rewriter.remove(at),
            Rewrite::Fuse { at, operand, producer } => match self.fuse(at, operand, producer) {
                Some((op, uses)) => self.rewriter.replace_with(at, op, uses),
                None => return Answer::Refused,
            },
            Rewrite::Hoist(at) => match self.invariant(at) {
                true => self.rewriter.hoist(at),
                false => return Answer::Refused,
            },
            Rewrite::Forward(at) => match self.stored(at) {
                Some(value) => self.rewriter.replace_with(at, JitResidual::Identity, vec![value]),
                None => return Answer::Refused,
            },
            Rewrite::Same(..) => unreachable!(),
        }
        self.claimed.insert(at);
        Answer::Ok
    }

    /// Whether instruction `at` is a pure window op of one output, in a cycle with a header, each
    /// value it uses defined outside the cycle or a Phi of the header the cycle's own edges store
    /// again. See `licm`.
    fn invariant(&self, at: InstId) -> bool {
        let ssa = self.ssa;
        let inst = &ssa.insts[at];
        if !(hoistable(&inst.op) && inst.defs.len() == 1) {
            return false;
        }
        let node = ssa.node_of(at);
        let Some(cycle) = self.cycles.get_or_init(|| ssa.cycles()).iter().find(|cycle| cycle.contains(node)) else { return false };
        let Some(header) = cycle.header else { return false };
        ssa.uses(at).iter().all(|&value| {
            let source = ssa.through_identity(value);
            let def = ssa.values[source.0 as usize].0;
            if !cycle.contains(ssa.node_of(def)) {
                return true;
            }
            let phi_of_header = ssa.insts[def].op.is_phi() && ssa.node_of(def) == header;
            phi_of_header
                && self.upsilons.get(def).iter().all(|&(upsilon, _)| {
                    !cycle.contains(ssa.node_of(upsilon)) || ssa.through_identity(ssa.uses(upsilon)[0]) == source
                })
        })
    }

    /// The vreg stored by the store defining the memory the load at `at` reads, if a store does.
    fn stored(&self, at: InstId) -> Option<Value> {
        let ssa = self.ssa;
        let JitResidual::Load(slot) = ssa.insts[at].op else { return None };
        let def = ssa.values[ssa.uses(at)[0].0 as usize].0;
        match ssa.insts[def].op {
            JitResidual::Store(stored) if stored == slot => Some(ssa.uses(def)[0]),
            _ => None,
        }
    }

    /// The window op at `at` fused with the one at `producer` producing its `operand`th operand,
    /// using what each of its operands reads: the value at `at`, or the value at `producer`.
    fn fuse(&self, at: InstId, operand: usize, producer: InstId) -> Option<(JitResidual, Vec<Value>)> {
        let ssa = self.ssa;
        let window = |inst: InstId| match &ssa.insts[inst].op {
            JitResidual::Residual(Residual::ExecWindow(w)) => Some(w.clone()),
            _ => None,
        };
        let (consumer, made) = (window(at)?, window(producer)?);
        // Its producer's operands must reach it.
        let (from, to) = (ssa.node_of(producer), ssa.node_of(at));
        if !(if from == to { producer < at } else { ssa.dominates(from, to) }) {
            return None;
        }
        let fused = consumer.fuse(operand, &*made)?;
        let mut uses = Vec::new();
        for (i, (source, access)) in fused.operands.iter().zip(fused.op.accesses()).enumerate() {
            if !access.reads() {
                continue;
            }
            let value = match *source {
                Operand::Own(own) => ssa.operand_value(at, own),
                Operand::Producer(of) => ssa.operand_value(producer, of),
            };
            uses.push(value.unwrap_or_else(|| panic!("fused {}'s operand {i} reads no value", fused.op.name())));
        }
        Some((JitResidual::Residual(Residual::ExecWindow(fused.op)), uses))
    }
}

/// A Phi all of whose Upsilons store itself or one other e-class is that e-class.
pub fn trivial_phis() -> Box<dyn Pass> {
    Box::new(
        #[coroutine]
        |_: Answer| {
            let Answer::At(phi) = yield Ask::Accept(|op| op.is_phi()) else { return };
            let Answer::Inst(view) = yield Ask::Inst(phi) else { return };
            let class = view.defs[0].1;
            let Answer::Upsilons(stored) = yield Ask::Upsilons(phi) else { return };
            let mut others = stored.iter().map(|&(_, stored)| stored).filter(|&stored| stored != class);
            if let Some(other) = others.next()
                && others.all(|stored| stored == other)
            {
                yield Ask::Rewrite(Rewrite::Same(class, other));
            }
        },
    )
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

/// A pure window op fuses with the op producing one of its operands, if they fuse
/// (`Window::fuse`): the producer, if it has no other use, is then a dead definition.
pub fn fusions() -> Box<dyn Pass> {
    Box::new(
        #[coroutine]
        |_: Answer| {
            let Answer::At(at) = yield Ask::Accept(|op| pure(op) && matches!(op, JitResidual::Residual(Residual::ExecWindow(_)))) else { return };
            let Answer::Inst(view) = yield Ask::Inst(at) else { return };
            for (operand, class) in view.operands.into_iter().enumerate() {
                let Some(class) = class else { continue };
                let Answer::Defs(defs) = yield Ask::Defs(class) else { return };
                let [producer] = defs[..] else { continue };
                if let Answer::Ok = yield Ask::Rewrite(Rewrite::Fuse { at, operand, producer }) {
                    return;
                }
            }
        },
    )
}

/// A load of the memory a store defines is the vreg the store stored.
pub fn forward_loads() -> Box<dyn Pass> {
    Box::new(
        #[coroutine]
        |_: Answer| {
            let Answer::At(at) = yield Ask::Accept(|op| matches!(op, JitResidual::Load(_))) else { return };
            yield Ask::Rewrite(Rewrite::Forward(at));
        },
    )
}

/// Whether an instruction may be hoisted, if invariant: a pure window op, or a load.
fn hoistable(op: &JitResidual) -> bool {
    pure(op) && matches!(op, JitResidual::Residual(Residual::ExecWindow(_)) | JitResidual::Load(_))
}

/// A pure window op or load invariant in the cycle it is in is hoisted out of it: a copy on each edge
/// entering the cycle, merged by a Phi of its header (`Rewriter::hoist`). An op using it is invariant
/// once it is, so a chain of them leaves one a round.
pub fn licm() -> Box<dyn Pass> {
    Box::new(
        #[coroutine]
        |_: Answer| {
            let Answer::At(at) = yield Ask::Accept(hoistable) else { return };
            yield Ask::Rewrite(Rewrite::Hoist(at));
        },
    )
}

/// A pure residual, or a store, whose one definition's e-class is never used is removed: a store
/// nothing observes before its slot is stored again is dead.
pub fn dead_defs() -> Box<dyn Pass> {
    Box::new(
        #[coroutine]
        |_: Answer| {
            let Answer::At(at) = yield Ask::Accept(|op| pure(op) || matches!(op, JitResidual::Store(_))) else { return };
            let Answer::Inst(view) = yield Ask::Inst(at) else { return };
            let [(_, class)] = view.defs[..] else { return };
            if let Answer::Use(_) = yield Ask::Uses(class) {
                return;
            }
            yield Ask::Rewrite(Rewrite::Remove(at));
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
        let incoming = |var: Var| incoming(&ssa, 0, var);
        assert_eq!(ssa.class(phi(&ssa, 0, Var::Slot(1))), ssa.class(incoming(Var::Slot(1))));
        // Bumped and stored each time round, slot 2 and the state merge two values.
        assert_ne!(ssa.class(phi(&ssa, 0, Var::Slot(2))), ssa.class(incoming(Var::Slot(2))));
        assert_ne!(ssa.class(phi(&ssa, 0, Var::State)), ssa.class(incoming(Var::State)));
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
        let stored: Vec<EClass> = ssa.upsilons()[&merged].iter().map(|&i| ssa.class(ssa.uses(i)[0])).collect();
        assert_eq!(stored.len(), 2);
        assert!(stored[0] != stored[1] && !stored.contains(&ssa.class(merged)));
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
        let first = run(&built, vec![forward_loads(), licm()]);
        let hoists: Vec<InstId> = first.actions.iter().filter(|(_, action)| matches!(action, Action::Hoist)).map(|&(at, _)| at).collect();
        assert_eq!(hoists, vec![konst]);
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

    #[test]
    fn output_an_exit_uses_is_kept() {
        let residuals = [exec(Konst::new(&[1])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        assert!(run(&ssa, vec![dead_defs()]).is_empty());
    }

    #[test]
    fn second_claim_on_an_instruction_is_taken() {
        let residuals = [exec(Konst::new(&[1])), exec(Konst::new(&[1])), exec(Store::new(&[1])), thunk()];
        let ssa = build(&[block(0, &residuals)]);
        let taken = Rc::new(RefCell::new(Vec::new()));
        let seen = taken.clone();
        // A pass removing every Konst, and another, which finds them taken.
        let remover = || -> Box<dyn Pass> {
            Box::new(
                #[coroutine]
                |_: Answer| {
                    let Answer::At(at) = yield Ask::Accept(|op| op.to_string().contains("Konst")) else { return };
                    yield Ask::Rewrite(Rewrite::Remove(at));
                },
            )
        };
        let late = Box::new(
            #[coroutine]
            move |_: Answer| {
                let Answer::At(at) = yield Ask::Accept(|op| op.to_string().contains("Konst")) else { return };
                let answer = yield Ask::Rewrite(Rewrite::Remove(at));
                seen.borrow_mut().push(matches!(answer, Answer::Taken));
            },
        );
        run(&ssa, vec![remover(), late]);
        assert_eq!(*taken.borrow(), vec![true, true]);
    }
}
