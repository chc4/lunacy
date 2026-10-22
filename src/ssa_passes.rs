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
//! Rewrites are held until the walk ends, the first claim on an instruction winning. A merge of
//! e-classes, a fusion and a removal are made to the graph in place: a fused op's uses are the SSA
//! values it reads, wherever their slots are by then, which lowering the graph out of SSA will
//! have to keep. An insertion or a replacement of residuals goes to a `Rewriter`, and is a rebuild,
//! which derives the graph anew. `fixpoint` runs passes until a round changes nothing.

use std::collections::{BTreeSet, HashSet};
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

use rustc_hash::FxBuildHasher;

use crate::jit::is_guard;
use crate::specialize::Residual;
use crate::ssa::{Cycle, EClass, InstId, JitResidual, NodeId, Rewriter, Ssa, Value, Var};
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
    Replace(InstId, JitResidual),
    Remove(InstId),
    /// The window op at the instruction, its `operand`th operand produced by the window op at
    /// `producer`, as one op, if it fuses with it (`Window::fuse`): `Ok`, or `Refused`.
    Fuse { at: InstId, operand: usize, producer: InstId },
    /// The instruction, a pure window op of one output invariant in the cycle it is in, hoisted
    /// out of it (`Ssa::hoist`): `Ok`, or `Refused` if it isn't, or its cycle has no header.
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

/// What a walk's passes rewrote.
#[derive(Default)]
pub struct Rewrites {
    pub rewriter: Rewriter,
    pub same: Vec<(EClass, EClass)>,
    /// Instructions to become another op in place, using the values given: a fusion, or a `Nop`.
    pub become_op: Vec<(InstId, JitResidual, Vec<Value>)>,
    pub hoists: Vec<InstId>,
}

/// Run `passes` over `ssa` in one walk, and what they rewrote.
pub fn run(ssa: &Ssa, passes: Vec<Box<dyn Pass>>) -> Rewrites {
    Manager::new(ssa).run(passes)
}

/// Run fresh `passes` until a round rewrites nothing: residual rewrites rebuild the graph, and
/// merges of e-classes are applied to it. `changed` sees the graph after each round that changed
/// it.
pub fn fixpoint(mut ssa: Ssa, passes: &[fn() -> Box<dyn Pass>], mut changed: impl FnMut(&Ssa)) -> Ssa {
    loop {
        let rewrites = run(&ssa, passes.iter().map(|pass| pass()).collect());
        let merged = ssa.merge_classes(&rewrites.same);
        let became = !rewrites.become_op.is_empty() || !rewrites.hoists.is_empty();
        for (at, op, uses) in rewrites.become_op {
            ssa.become_op(at, op, uses);
        }
        for at in rewrites.hoists {
            // Each hoist adds blocks on edges, so the next finds its cycle anew.
            let node = ssa.node_of(at);
            let cycle = ssa.cycles().into_iter().find(|cycle| cycle.nodes.contains(&node)).expect("a hoisted instruction's cycle");
            ssa.hoist(at, &cycle);
        }
        let rewritten = !rewrites.rewriter.is_empty();
        if rewritten {
            ssa = ssa.rebuild(&rewrites.rewriter);
        }
        if !merged && !became && !rewritten {
            return ssa;
        }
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
    rewrites: Rewrites,
    claimed: HashSet<InstId, FxBuildHasher>,
    /// The graph's cycles, found when a pass first needs them.
    cycles: std::cell::OnceCell<Vec<Cycle>>,
    /// The node each instruction is in.
    node_of: Vec<NodeId>,
}

impl<'a> Manager<'a> {
    fn new(ssa: &'a Ssa) -> Self {
        let classes = ssa.classes.iter().map(|class| class.0 as usize + 1).max().unwrap_or(0);
        let (mut upsilons, mut defs) = (Vec::new(), Vec::with_capacity(ssa.values.len()));
        for (id, inst) in ssa.insts.iter().enumerate() {
            if let Some(phi) = inst.op.upsilon_phi() {
                upsilons.push((ssa.values[phi.0 as usize].0, (id, ssa.class(inst.uses[0]))));
            }
            defs.extend(inst.defs.iter().map(|&(_, value)| (ssa.class(value).0 as usize, id)));
        }
        let mut node_of = vec![0; ssa.insts.len()];
        for (node, n) in ssa.nodes.iter().enumerate() {
            n.insts.iter().for_each(|&inst| node_of[inst] = node);
        }
        Manager {
            ssa,
            upsilons: Grouped::new(ssa.insts.len(), upsilons),
            defs: Grouped::new(classes, defs),
            complete: vec![usize::MAX; classes],
            now: 0,
            waiting: std::iter::repeat_with(Vec::new).take(classes).collect(),
            rewrites: Rewrites::default(),
            claimed: HashSet::default(),
            cycles: std::cell::OnceCell::new(),
            node_of,
        }
    }

    fn run(mut self, passes: Vec<Box<dyn Pass>>) -> Rewrites {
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
        let mut children: Vec<Vec<NodeId>> = vec![Vec::new(); ssa.nodes.len()];
        for node in 1..ssa.nodes.len() {
            children[ssa.idom[node]].push(node);
        }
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
            walk.extend(children[node].iter().rev().map(|&child| (child, false)));
        }
        let mut completes_at = Vec::new();
        for class in 0..self.complete.len() {
            if let Some(at) = self.defs.get(class).iter().map(|&inst| exit[self.node_of[inst]]).max() {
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
            for &inst in &ssa.nodes[node].insts {
                used.clear();
                used.extend(ssa.insts[inst].uses.iter().map(|&value| ssa.class(value)));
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
        self.rewrites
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
                .map(|(&slot, access)| access.reads().then(|| ssa.operand_use(at, slot)).flatten().map(|value| ssa.class(value)))
                .collect(),
            _ => Vec::new(),
        };
        InstView {
            op: inst.op.clone(),
            defs: inst.defs.iter().map(|&(var, value)| (var, ssa.class(value))).collect(),
            uses: inst.uses.iter().map(|&value| ssa.class(value)).collect(),
            operands,
        }
    }

    fn rewrite(&mut self, rewrite: Rewrite) -> Answer {
        let at = match &rewrite {
            Rewrite::Same(a, b) => {
                self.rewrites.same.push((*a, *b));
                return Answer::Ok;
            }
            Rewrite::InsertBefore(at, _) | Rewrite::Replace(at, _) | Rewrite::Remove(at) | Rewrite::Fuse { at, .. } | Rewrite::Hoist(at) => *at,
        };
        if self.claimed.contains(&at) {
            return Answer::Taken;
        }
        let rewriter = &mut self.rewrites.rewriter;
        match rewrite {
            Rewrite::InsertBefore(at, res) => rewriter.insert_before(at, res),
            Rewrite::Replace(at, op) => rewriter.replace(at, op),
            Rewrite::Remove(at) => self.rewrites.become_op.push((at, JitResidual::Nop, Vec::new())),
            Rewrite::Fuse { at, operand, producer } => match self.fuse(at, operand, producer) {
                Some(fused) => self.rewrites.become_op.push(fused),
                None => return Answer::Refused,
            },
            Rewrite::Hoist(at) => match self.invariant(at) {
                true => self.rewrites.hoists.push(at),
                false => return Answer::Refused,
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
        if !(pure(&inst.op) && matches!(inst.op, JitResidual::Residual(Residual::ExecWindow(_))) && inst.defs.len() == 1) {
            return false;
        }
        let node = self.node_of[at];
        let Some(cycle) = self.cycles.get_or_init(|| ssa.cycles()).iter().find(|cycle| cycle.nodes.contains(&node)) else { return false };
        let Some(header) = cycle.header else { return false };
        inst.uses.iter().all(|&value| {
            let source = ssa.through_identity(value);
            let def = ssa.values[source.0 as usize].0;
            if !cycle.nodes.contains(&self.node_of[def]) {
                return true;
            }
            let phi_of_header = ssa.insts[def].op.is_phi() && self.node_of[def] == header;
            phi_of_header
                && self.upsilons.get(def).iter().all(|&(upsilon, _)| {
                    !cycle.nodes.contains(&self.node_of[upsilon]) || ssa.through_identity(ssa.insts[upsilon].uses[0]) == source
                })
        })
    }

    /// The window op at `at` fused with the one at `producer` producing its `operand`th operand,
    /// using what each of its operands reads: the value at `at`, or the value at `producer`.
    fn fuse(&self, at: InstId, operand: usize, producer: InstId) -> Option<(InstId, JitResidual, Vec<Value>)> {
        let ssa = self.ssa;
        let window = |inst: InstId| match &ssa.insts[inst].op {
            JitResidual::Residual(Residual::ExecWindow(w)) => Some(w.clone()),
            _ => None,
        };
        let (consumer, made) = (window(at)?, window(producer)?);
        let fused = consumer.fuse(operand, &*made)?;
        let mut uses = Vec::new();
        for (i, (source, access)) in fused.operands.iter().zip(fused.op.accesses()).enumerate() {
            if !access.reads() {
                continue;
            }
            let value = match *source {
                Operand::Own(own) => ssa.operand_use(at, consumer.operands()[own]),
                Operand::Producer(of) => ssa.operand_use(producer, made.operands()[of]),
            };
            uses.push(value.unwrap_or_else(|| panic!("fused {}'s operand {i} reads no value", fused.op.name())));
        }
        Some((at, JitResidual::Residual(Residual::ExecWindow(fused.op)), uses))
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
            let others: BTreeSet<EClass> = stored.iter().map(|&(_, stored)| stored).filter(|&stored| stored != class).collect();
            if let [other] = others.into_iter().collect::<Vec<_>>()[..] {
                yield Ask::Rewrite(Rewrite::Same(class, other));
            }
        },
    )
}

/// Whether a residual only computes its outputs from its inputs: no memory, no exit, no guard.
fn pure(op: &JitResidual) -> bool {
    match op {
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

/// A pure window op invariant in the cycle it is in is hoisted out of it: a copy on each edge
/// entering the cycle, merged by a Phi of its header (`Ssa::hoist`). An op using it is invariant
/// once it is, so a chain of them leaves one a round.
pub fn licm() -> Box<dyn Pass> {
    Box::new(
        #[coroutine]
        |_: Answer| {
            let Answer::At(at) = yield Ask::Accept(|op| pure(op) && matches!(op, JitResidual::Residual(Residual::ExecWindow(_)))) else { return };
            yield Ask::Rewrite(Rewrite::Hoist(at));
        },
    )
}

/// A pure residual whose one output's e-class is never used is removed.
pub fn dead_defs() -> Box<dyn Pass> {
    Box::new(
        #[coroutine]
        |_: Answer| {
            let Answer::At(at) = yield Ask::Accept(pure) else { return };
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
    use crate::ssa::{Equal, NodeKind, RegionBlock, Value};
    use crate::vm::{BlockId, LType, RunState};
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
        RegionBlock { id: BlockId(id), pc: id, residuals, offset: 0, equal: Equal::from([]) }
    }

    /// The value of `var` the Phi at the start of `block` defines.
    fn phi(ssa: &Ssa, block: usize, var: Var) -> Value {
        let node = ssa.nodes.iter().find(|n| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block) && ebb.start == 0)).unwrap();
        node.insts.iter().map(|&i| &ssa.insts[i]).find(|inst| matches!(inst.op, JitResidual::Phi(v) if v == var)).unwrap().defs[0].1
    }

    /// The value the first residual of `block` defines.
    fn first_def(ssa: &Ssa, block: usize) -> Value {
        let node = ssa.nodes.iter().find(|n| matches!(n.kind, NodeKind::Ebb(ebb) if ebb.block == BlockId(block) && ebb.start == 0)).unwrap();
        node.insts.iter().map(|&i| &ssa.insts[i]).find(|inst| matches!(inst.op, JitResidual::Residual(_))).unwrap().defs[0].1
    }

    #[test]
    fn loop_phi_of_an_unchanged_slot_is_its_incoming_value() {
        let body = [exec(Store::new(&[1])), exec(Bump::new(&[2])), guard(2), thunk(), Residual::Jump(BlockId(0))];
        let ssa = fixpoint(Ssa::build(&[block(0, &body)]), &[trivial_phis], |_| {});
        ssa.verify();
        let entry = ssa.nodes.iter().position(|n| n.kind == NodeKind::Entry(BlockId(0))).unwrap();
        let incoming = |var: Var| ssa.nodes[entry].insts.iter().map(|&i| &ssa.insts[i]).find(|inst| matches!(inst.op, JitResidual::Incoming(v) if v == var)).unwrap().defs[0].1;
        assert_eq!(ssa.class(phi(&ssa, 0, Var::Slot(1))), ssa.class(incoming(Var::Slot(1))));
        // Bumped and stored each time round, slot 2 and the state merge two values.
        assert_ne!(ssa.class(phi(&ssa, 0, Var::Slot(2))), ssa.class(incoming(Var::Slot(2))));
        assert_ne!(ssa.class(phi(&ssa, 0, Var::State)), ssa.class(incoming(Var::State)));
    }

    #[test]
    fn trivial_phis_reach_a_fixpoint() {
        // Two diamonds: both ways through the first copy slot 0 to slot 1, so their merge's Phi is
        // the copy; one way through the second copies again, so its merge's Phi is too, once the
        // first is known to be.
        let entry = [guard(0), Residual::Jump(BlockId(1)), Residual::Jump(BlockId(2))];
        let left = [exec(Move::new(&[0, 1])), Residual::Jump(BlockId(3))];
        let right = [exec(Move::new(&[0, 1])), Residual::Jump(BlockId(3))];
        let meet = [guard(0), Residual::Jump(BlockId(4)), Residual::Jump(BlockId(5))];
        let copies = [exec(Move::new(&[0, 1])), Residual::Jump(BlockId(6))];
        let keeps = [Residual::Jump(BlockId(6))];
        let last = [exec(Store::new(&[1])), thunk()];
        let blocks = [block(0, &entry), block(1, &left), block(2, &right), block(3, &meet), block(4, &copies), block(5, &keeps), block(6, &last)];
        let ssa = Ssa::build(&blocks);
        let copied = ssa.class(first_def(&ssa, 1));
        // One walk finds only the first merge's Phi trivial.
        let rewrites = run(&ssa, vec![trivial_phis()]);
        let first = ssa.class(phi(&ssa, 3, Var::Slot(1)));
        let second = ssa.class(phi(&ssa, 6, Var::Slot(1)));
        assert!(rewrites.same.iter().any(|&(a, b)| (a, b) == (first, copied) || (b, a) == (first, copied)));
        assert!(!rewrites.same.iter().any(|&(a, b)| a == second || b == second));
        let ssa = fixpoint(ssa, &[trivial_phis], |_| {});
        ssa.verify();
        assert_eq!(ssa.class(phi(&ssa, 3, Var::Slot(1))), copied);
        assert_eq!(ssa.class(phi(&ssa, 6, Var::Slot(1))), copied);
        assert_eq!(ssa.class(first_def(&ssa, 4)), copied);
    }

    #[test]
    fn unused_pure_output_is_removed() {
        let residuals = [exec(Konst::new(&[1])), exec(Konst::new(&[1])), exec(Store::new(&[1])), thunk()];
        let ssa = fixpoint(Ssa::build(&[block(0, &residuals)]), &[dead_defs], |_| {});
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
        let built = Ssa::build(&[block(0, &residuals)]);
        let shifted = built.insts.iter().position(|inst| inst.op.to_string().contains("BitBinary")).unwrap();
        let x = built.operand_use(shifted, 1).unwrap();
        let ssa = fixpoint(built, &[fusions, dead_defs], |_| {});
        ssa.verify();
        let fused = &ssa.insts[shifted];
        let JitResidual::Residual(Residual::ExecWindow(w)) = &fused.op else { panic!("a window op") };
        let fused_op = w.as_any().downcast_ref::<BitBinaryK<LSHIFT, true>>().expect("BitBinaryK");
        assert_eq!(fused_op.y, 8);
        assert_eq!(fused.uses, vec![x]);
        // The constant, used by nothing else, is gone.
        assert!(ssa.insts.iter().all(|inst| !inst.op.to_string().contains("LoadK")));
    }

    #[test]
    fn constant_an_exit_needs_stays_after_fusing() {
        use crate::library::BitBinary;
        const LSHIFT: u8 = 3;
        let k = crate::generators::LoadK::new(LBoxed::from_int(8).bits(), &[2]);
        let residuals = [exec(k), exec(BitBinary::<LSHIFT, true, true>::new(&[1, 2, 3])), thunk()];
        let ssa = fixpoint(Ssa::build(&[block(0, &residuals)]), &[fusions, dead_defs], |_| {});
        ssa.verify();
        assert!(ssa.insts.iter().any(|inst| inst.op.to_string().contains("BitBinaryK")));
        assert!(ssa.insts.iter().any(|inst| inst.op.to_string().contains("LoadK")));
    }

    /// The instructions of a node, by what they do.
    fn ops_of(ssa: &Ssa, node: NodeId) -> Vec<String> {
        ssa.nodes[node].insts.iter().map(|&i| ssa.insts[i].op.to_string()).collect()
    }

    fn residual_at(ssa: &Ssa, name: &str) -> InstId {
        ssa.nodes.iter().filter(|n| matches!(n.kind, NodeKind::Ebb(_))).flat_map(|n| n.insts.iter().copied()).find(|&i| ssa.insts[i].op.to_string().contains(name)).unwrap()
    }

    #[test]
    fn invariant_op_leaves_its_loop() {
        // A loop entered only from outside the region: its virtual entry is its one way in.
        let body = [exec(Konst::new(&[3])), exec(Bump::new(&[2])), guard(2), thunk(), Residual::Jump(BlockId(0))];
        let built = Ssa::build(&[block(0, &body)]);
        let konst = residual_at(&built, "Konst");
        let bump = residual_at(&built, "Bump");
        let ssa = fixpoint(built, &[licm], |ssa| ssa.verify());
        ssa.verify();
        assert!(matches!(ssa.insts[konst].op, JitResidual::Identity));
        assert!(matches!(&ssa.insts[bump].op, JitResidual::Residual(_)), "bumped every time round, it stays");
        let entry = ssa.nodes.iter().position(|n| n.kind == NodeKind::Entry(BlockId(0))).unwrap();
        assert_eq!(ops_of(&ssa, entry).iter().filter(|op| op.contains("Konst")).count(), 1);
        // The loop's own way round stores the merged value again.
        let merged = ssa.insts[konst].uses[0];
        assert!(ssa.insts[ssa.values[merged.0 as usize].0].op.is_phi());
        assert_eq!(ssa.class(ssa.insts[konst].defs[0].1), ssa.class(merged));
    }

    #[test]
    fn invariant_chain_leaves_one_a_round() {
        let body = [exec(Konst::new(&[3])), exec(Add2::new(&[3, 3, 4])), exec(Bump::new(&[2])), guard(2), thunk(), Residual::Jump(BlockId(0))];
        let built = Ssa::build(&[block(0, &body)]);
        let (konst, add) = (residual_at(&built, "Konst"), residual_at(&built, "Add2"));
        // One walk hoists the constant only: the op using it is invariant once it is gone.
        let first = run(&built, vec![licm()]);
        assert_eq!(first.hoists, vec![konst]);
        let ssa = fixpoint(built, &[licm], |ssa| ssa.verify());
        assert!(matches!(ssa.insts[konst].op, JitResidual::Identity));
        assert!(matches!(ssa.insts[add].op, JitResidual::Identity));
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
        let ssa = fixpoint(Ssa::build(&[block(0, &entry), block(1, &body), block(2, &other)]), &[licm], |ssa| ssa.verify());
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
        let to_edge = ssa.nodes[branch].succs.iter().position(|&succ| succ == edge).unwrap();
        assert_eq!(ssa.nodes[branch].labels[to_edge], "hot");
    }

    #[test]
    fn output_an_exit_uses_is_kept() {
        let residuals = [exec(Konst::new(&[1])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
        let rewrites = run(&ssa, vec![dead_defs()]);
        assert!(rewrites.rewriter.is_empty());
    }

    #[test]
    fn second_claim_on_an_instruction_is_taken() {
        let residuals = [exec(Konst::new(&[1])), exec(Konst::new(&[1])), exec(Store::new(&[1])), thunk()];
        let ssa = Ssa::build(&[block(0, &residuals)]);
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
