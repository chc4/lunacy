//! Planning a region's window: which value each register holds before each window op, trace by
//! trace. See Note [Window planning].

use std::collections::HashMap;
use std::rc::Rc;

use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use crate::bitset::BitSet;
use crate::trace::{At, Event, Hint, HotPath, Number, Region, Slots};
use crate::window::WINDOW;
use crate::window_alloc::{Cache, Framed, Placement, RENAME};

// Note [Window planning]
// ~~~~~~~~~~~~~~~~~~~~~~
// A region's window is planned one trace at a time, the hottest first, each in one pass forward
// over its blocks' residuals. The pass keeps an assignment of values to registers, one register
// to a value and one value to a register, as code generation will have them, so that a block
// after another in its trace is entered with the window the other leaves at its jump. A trace's
// head is entered with those of its future reads whose cells have registers, in them, and any other
// value is loaded where it is first read. A loop's header is entered with all its future reads and
// the values its back edges bring written, those whose cells have no register in free ones, as
// Rogers gives a loop's Φs their registers before its body.
//
// A window op runs at the `SKIP` costing the fewest moves given the assignment: an input not
// already in its run, and a value in a register of the run that is read after the op, which must
// move out of it. Among those, the run whose registers its outputs' cells give most of, then its
// inputs', then the highest. Its inputs move into its run, a value it displaces goes to another
// register, and its outputs take their registers in the run. An emitted op's inputs are read in
// their registers, and its output goes in its cell's register, else in an input's that no slot
// names after the op, else in a free one. A `Move` makes no new value, and needs its value in a
// register. A guard reads its value where it is. A value no slot names after a residual, or that
// is read nowhere after it along its trace, loses its register.
//
// A value getting a register takes its hint's if that is free, else a free one not reserved for
// another value, else any free one, else the one whose value is read next the furthest away, which
// loses it (Belady). A value read before it is overwritten on its hot path has a future-use cell,
// and its hint is the register its cell keeps it in. A cell no register is given yet gets the
// first its value is assigned. The cell's register is then reserved for its values, as Rogers'
// future-active sets ("Efficient global register allocation", 2020): another value may only take
// it while none of them is live, which each value's live range along its trace says. A loop's
// header is planned before the blocks going round to its back edge, so its values fill the loop's
// cells, and a value the loop writes to one of their slots goes in the register its header has
// it in.
//
// The assignment before each op is its placement, and at a block's start its entry window. A
// block's entry has dirty the slots written along its trace before it, and at a trace's head the
// slots it may come into written along the hot path. A block's code after its jump into the next
// block of its trace is its cold path, planned on from the window at the jump.

/// A residual as planning sees it.
pub enum Step<'a> {
    /// A window op, and the `SKIP`s it can run at.
    Window(Framed<'a>, SmallVec<[usize; WINDOW]>),
    /// A window op copying its first operand to its second.
    Move(Framed<'a>),
    /// An emitted op. See Note [Emitted ops].
    Emitted(Framed<'a>),
    /// Any other residual. The values it reads are those its events read.
    Other,
}

/// Where planning placed a block's window ops. See Note [Window allocation].
pub struct BlockPlan {
    /// The registers of its entry window.
    pub entry: Placement,
    /// Those holding theirs unboxed.
    pub unboxed: BitSet,
    /// The slots its entry window has dirty.
    pub dirty: Slots,
    /// Per residual, for a window op with a stencil, its `SKIP`, or for an emitted op its output's
    /// register, and the placement planned before it.
    pub placed: Vec<Option<(u8, Placement)>>,
    /// Its value numbers, which its placements' values are. See Note [Value numbering].
    pub numbers: Vec<Number>,
    /// The index of each of its residuals' first event, then its event count.
    pub firsts: Vec<usize>,
}

impl BlockPlan {
    /// Its entry window.
    pub fn entry_window(&self) -> Cache {
        Cache::entry(self.entry, &self.unboxed, &self.dirty, At { numbers: &self.numbers, event: 0 })
    }
}

/// The value each register is assigned. A value has at most one register.
#[derive(Debug, Clone, Copy, Default)]
struct Assignment(Placement);

impl Assignment {
    /// The register `value` is assigned, if any.
    fn register(&self, value: u32) -> Option<usize> {
        (0..WINDOW).find(|&reg| self.0[reg] == Some(value))
    }

    /// The value `reg` is assigned, if any.
    fn value(&self, reg: usize) -> Option<u32> {
        self.0[reg]
    }

    fn free(&self, reg: usize) -> bool {
        self.0[reg].is_none()
    }

    fn unassign(&mut self, value: u32) {
        if let Some(reg) = self.register(value) {
            self.0[reg] = None;
        }
    }

    fn placement(&self) -> Placement {
        self.0
    }
}

/// A place along a trace: a block's place in it, and a residual of the block.
type Place = (usize, usize);

/// Plan each block of `region`, whose residuals are `steps`, trace by trace.
pub fn plan(region: &Region, traces: &[Vec<usize>], hot: &HotPath, steps: &[Vec<Step>]) -> Vec<BlockPlan> {
    let headers: Vec<usize> = region.loop_headers().collect();
    let mut plans: Vec<Option<BlockPlan>> = (0..region.blocks.len()).map(|_| None).collect();
    // Each value's future-use cells, by the slots naming it at the start of a block it is in.
    let mut cells: HashMap<u32, SmallVec<[Rc<Hint>; 2]>, FxBuildHasher> = HashMap::default();
    for (b, future) in hot.future.iter().enumerate() {
        let start = At { numbers: &hot.numbers[b], event: 0 };
        for (slot, hint) in future.hints.iter().filter(|(slot, _)| future.reads.contains(*slot)) {
            let Some(value) = start.value(*slot) else { continue };
            let of = cells.entry(value).or_default();
            if !of.iter().any(|cell| Rc::ptr_eq(cell, hint)) {
                of.push(hint.clone());
            }
        }
    }
    let planner = Planner { region, hot, steps, cells, headers };
    for t in region.visiting_order(traces) {
        planner.trace(&traces[t], &mut plans);
    }
    plans.into_iter().map(|plan| plan.expect("every block in a trace")).collect()
}

struct Planner<'a, 'op> {
    region: &'a Region,
    hot: &'a HotPath,
    steps: &'a [Vec<Step<'op>>],
    cells: HashMap<u32, SmallVec<[Rc<Hint>; 2]>, FxBuildHasher>,
    headers: Vec<usize>,
}

impl<'a, 'op> Planner<'a, 'op> {
    /// What block `b`'s slots name at its event `event`.
    fn at(&self, b: usize, event: usize) -> At<'a> {
        At { numbers: &self.hot.numbers[b], event }
    }

    fn trace(&self, trace: &[usize], plans: &mut [Option<BlockPlan>]) {
        let mut state = Assignment::default();
        let mut dirty = Slots::default();
        for (k, &b) in trace.iter().enumerate() {
            if k == 0 {
                self.enter(&mut state, b);
                dirty = self.hot.dirty[b];
            }
            let (entry, entry_dirty) = (state.placement(), dirty);
            let firsts = &self.region.blocks[b].firsts;
            let count = firsts.len() - 1;
            let mut placed = vec![None; count];
            // The residuals up to the one jumping into the next block are on the hot path, and
            // those after it its cold path, which goes on from the window at the jump.
            let hot = self.hot.ends[b].map_or(count, |end| firsts[..count].partition_point(|&first| first <= end));
            for off in 0..hot {
                self.step(b, (k, off), &mut state, &mut dirty, &mut placed);
            }
            let (mut cold, mut cold_dirty) = (state, dirty);
            for off in hot..count {
                self.step(b, (k, off), &mut cold, &mut cold_dirty, &mut placed);
            }
            plans[b] = Some(BlockPlan {
                entry,
                unboxed: BitSet::default(),
                dirty: entry_dirty,
                placed,
                numbers: self.hot.numbers[b].clone(),
                firsts: firsts.clone(),
            });
        }
    }

    /// Assign the values a trace's head `b` is entered with: those of its future reads whose cells
    /// have registers, in them. A loop's header is entered with all its future reads and the values
    /// its back edges bring written, those whose cells have no register in free ones.
    fn enter(&self, state: &mut Assignment, b: usize) {
        let future = &self.hot.future[b];
        let header = self.headers.contains(&b);
        let start = self.at(b, 0);
        let mut unhinted: SmallVec<[u32; WINDOW]> = SmallVec::new();
        for (slot, cell) in future.hints.iter().filter(|(slot, cell)| future.reads.contains(*slot) || header && cell.written.get()) {
            let Some(value) = start.value(*slot) else { continue };
            match cell.register.get() {
                Some(reg) if state.free(reg) && state.register(value).is_none() => self.assign(state, reg, value),
                _ if header => unhinted.push(value),
                _ => {}
            }
        }
        for value in unhinted {
            if state.register(value).is_none() && let Some(reg) = self.free(state, &[], value) {
                self.assign(state, reg, value);
            }
        }
    }

    /// Plan residual `off` of block `b`, at `place` along its trace: from `state`, the assignment
    /// before it, to the assignment after it. `dirty` is the slots written since the window was
    /// last stored.
    fn step(&self, b: usize, place: Place, state: &mut Assignment, dirty: &mut Slots, placed: &mut [Option<(u8, Placement)>]) {
        let off = place.1;
        let firsts = &self.region.blocks[b].firsts;
        let (before, after) = (self.at(b, firsts[off]), self.at(b, firsts[off + 1]));
        let events = &self.region.blocks[b].events[firsts[off]..firsts[off + 1]];
        // Whether `value` is read after this residual.
        let wanted = |value: u32| self.next_read(value, (place.0, place.1 + 1)).is_some();
        // A value read nowhere from here on has no use for its register.
        for reg in 0..WINDOW {
            if let Some(value) = state.value(reg) && self.next_read(value, place).is_none() {
                state.unassign(value);
            }
        }
        match &self.steps[b][off] {
            Step::Window(op, skips) => {
                let (slots, accesses) = (op.slots(), op.op.accesses());
                let inputs: SmallVec<[(usize, u32); WINDOW]> = (0..slots.len())
                    .filter(|&i| accesses[i].reads())
                    .map(|i| (i, before.value(slots[i]).expect("an input the value numbering names")))
                    .collect();
                let outputs: SmallVec<[(usize, u32); WINDOW]> = (0..slots.len())
                    .filter(|&i| accesses[i].writes())
                    .map(|i| (i, after.value(slots[i]).expect("an output the value numbering names")))
                    .collect();
                let input = |value: u32| inputs.iter().any(|&(_, v)| v == value);
                // Whether the value in `reg` must move out of the run at `skip`: one read after the
                // op that isn't its input there.
                let displaced = |skip: usize, reg: usize| {
                    state.value(reg).is_some_and(|value| !inputs.iter().any(|&(i, v)| skip + i == reg && v == value) && (wanted(value) || input(value)))
                };
                let cost = |skip: usize| {
                    inputs.iter().filter(|&&(i, value)| state.register(value) != Some(skip + i)).count()
                        + (skip..skip + slots.len()).filter(|&reg| displaced(skip, reg)).count()
                };
                let hinted = |skip: usize, of: &[(usize, u32)]| of.iter().filter(|&&(i, value)| self.hint(value) == Some(skip + i)).count();
                let skip = skips
                    .iter()
                    .copied()
                    .filter(|&skip| skip + slots.len() <= WINDOW)
                    .min_by_key(|&skip| (cost(skip), std::cmp::Reverse(hinted(skip, &outputs)), std::cmp::Reverse(hinted(skip, &inputs)), std::cmp::Reverse(skip)))
                    .expect("a window op with a usable SKIP");
                let run: SmallVec<[usize; WINDOW]> = (skip..skip + slots.len()).collect();
                let mut moved: SmallVec<[u32; WINDOW]> = SmallVec::new();
                for &reg in &run {
                    if let Some(value) = state.value(reg) && !inputs.iter().any(|&(i, v)| skip + i == reg && v == value) {
                        state.unassign(value);
                        if wanted(value) && !input(value) {
                            moved.push(value);
                        }
                    }
                }
                for value in moved {
                    self.place(state, value, place, &run);
                }
                placed[off] = Some((skip as u8, state.placement()));
                // Its inputs are in its run after it, and its outputs take their registers there.
                for &(_, value) in &inputs {
                    state.unassign(value);
                }
                for &(i, value) in &inputs {
                    if !accesses[i].writes() && state.free(skip + i) && state.register(value).is_none() {
                        self.assign(state, skip + i, value);
                    }
                }
                // An output the numbering joins to a value a register holds is that value, which is
                // in the output's register after the op.
                for &(i, value) in &outputs {
                    state.unassign(value);
                    if let Some(other) = state.value(skip + i) {
                        state.unassign(other);
                    }
                    self.assign(state, skip + i, value);
                }
            }
            Step::Move(op) => {
                let value = before.value(op.slots()[0]).expect("an input the value numbering names");
                assert_eq!(after.value(op.slots()[1]), Some(value), "a move whose output the value numbering doesn't join to its input");
                self.place(state, value, place, &[]);
                placed[off] = Some((RENAME as u8, state.placement()));
            }
            Step::Emitted(op) => {
                let (slots, accesses) = (op.slots(), op.op.accesses());
                let inputs: SmallVec<[u32; WINDOW]> = (0..slots.len())
                    .filter(|&i| accesses[i].reads())
                    .map(|i| before.value(slots[i]).expect("an input the value numbering names"))
                    .collect();
                let mut taken: SmallVec<[usize; WINDOW]> = SmallVec::new();
                for &value in &inputs {
                    self.place(state, value, place, &taken);
                    taken.push(state.register(value).expect("an emitted op's input in a register"));
                }
                let writes: SmallVec<[usize; 1]> = (0..slots.len()).filter(|&i| accesses[i].writes()).collect();
                assert!(writes.len() <= 1, "an emitted op with more than one output");
                let out = writes.first().map(|&i| {
                    let value = after.value(slots[i]).expect("an output the value numbering names");
                    // A register it may write: a free one, or an input's whose value no slot names
                    // after the op.
                    let open = |reg: usize| state.value(reg).is_none_or(|v| inputs.contains(&v) && after.named(v).next().is_none());
                    let reg = self
                        .hint(value)
                        .filter(|&reg| open(reg))
                        .or_else(|| taken.iter().copied().find(|&reg| open(reg)))
                        .or_else(|| self.free(state, &taken, value))
                        .unwrap_or_else(|| {
                            let reg = self.furthest(state, place, &taken).expect("a register for an emitted op's output");
                            state.0[reg] = None;
                            reg
                        });
                    (reg, value)
                });
                placed[off] = Some((out.map_or(0, |(reg, _)| reg) as u8, state.placement()));
                if let Some((reg, value)) = out {
                    state.0[reg] = None;
                    state.unassign(value);
                    self.assign(state, reg, value);
                }
            }
            // A guard reads its value where it is.
            Step::Other => {}
        }
        for event in events {
            match *event {
                Event::Write(slot) => dirty.insert(slot),
                Event::Flush => *dirty = Slots::default(),
                _ => {}
            }
        }
        for reg in 0..WINDOW {
            if let Some(value) = state.value(reg) && (after.named(value).next().is_none() || !wanted(value)) {
                state.unassign(value);
            }
        }
    }

    /// Assign `value` a register, unless it has one, other than those of `taken`: its hint's if
    /// that is free, else another free one, else the one whose value is read next the furthest
    /// away, which loses it.
    fn place(&self, state: &mut Assignment, value: u32, place: Place, taken: &[usize]) {
        if state.register(value).is_some() {
            return;
        }
        let reg = self
            .hint(value)
            .filter(|&reg| !taken.contains(&reg) && state.free(reg))
            .or_else(|| self.free(state, taken, value))
            .or_else(|| {
                let reg = self.furthest(state, place, taken)?;
                state.0[reg] = None;
                Some(reg)
            });
        if let Some(reg) = reg {
            self.assign(state, reg, value);
        }
    }

    /// The register, other than those of `taken`, whose value is read next the furthest away from
    /// `place`, a value read nowhere after it the furthest.
    fn furthest(&self, state: &Assignment, place: Place, taken: &[usize]) -> Option<usize> {
        (0..WINDOW)
            .filter(|reg| !taken.contains(reg))
            .filter_map(|reg| Some((reg, state.value(reg)?)))
            .max_by_key(|&(_, value)| self.next_read(value, place).map_or((usize::MAX, usize::MAX), |at| at))
            .map(|(reg, _)| reg)
    }

    /// Where `value` is next read along its trace, at `place` or after it.
    fn next_read(&self, value: u32, place: Place) -> Option<Place> {
        let reads = self.hot.reads.get(&value)?;
        reads.get(reads.partition_point(|&at| at < place)).copied()
    }

    /// `value` is assigned `reg`. Each of its cells no register is given yet gets it.
    fn assign(&self, state: &mut Assignment, reg: usize, value: u32) {
        assert!(state.free(reg) && state.register(value).is_none(), "one value to a register");
        state.0[reg] = Some(value);
        for cell in self.cells.get(&value).into_iter().flatten().filter(|cell| cell.register.get().is_none()) {
            cell.register.set(Some(reg));
        }
    }

    /// A free register for `value`, other than those of `taken`: the lowest not reserved for another
    /// value live at the same time, else the lowest.
    fn free(&self, state: &Assignment, taken: &[usize], value: u32) -> Option<usize> {
        let open = || (0..WINDOW).filter(|&reg| !taken.contains(&reg) && state.free(reg));
        open().find(|&reg| !self.reserved(reg, value)).or_else(|| open().next())
    }

    /// Whether `reg` is the register of a cell of a value other than `value` live at the same time.
    fn reserved(&self, reg: usize, value: u32) -> bool {
        let Some(&live) = self.hot.live.get(&value) else { return false };
        self.cells.iter().any(|(&other, cells)| {
            other != value
                && cells.iter().any(|cell| cell.register.get() == Some(reg))
                && self.hot.live.get(&other).is_some_and(|&theirs| live.overlaps(theirs))
        })
    }

    /// The register `value`'s cells keep it in, if one has one.
    fn hint(&self, value: u32) -> Option<usize> {
        self.cells.get(&value)?.iter().find_map(|cell| cell.register.get())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::emitted::Emitted;
    use crate::lboxed::LBoxed;
    use crate::trace::tests::Rng;
    use crate::trace::{Block, Policy};
    use crate::window::{windowed, Access, Window};
    use crate::window_alloc::{Emit, WindowAlloc};

    windowed!(Bin, [], [], |owner, state, base| (a, b, out d) {
        *d = LBoxed::from_number(crate::unchecked_unwrap(a.as_number()) + crate::unchecked_unwrap(b.as_number()));
    });
    windowed!(Get, [], [], |owner, state, base| (a, out d) {
        *d = a;
    });
    windowed!(Out, [], [], |owner, state, base| (out d) {
        *d = LBoxed::NIL;
    });
    windowed!(Test, [], [], |owner, state, base| (a) {
        core::hint::black_box(a);
    });
    windowed!(copy Move, [], [], |owner, state, base| (a, out d) {
        *d = a;
    });

    /// A test emitted op, of a window op's operands and accesses.
    #[derive(Debug)]
    struct TestEmitted(Box<dyn Window>);

    impl Emitted for TestEmitted {
        fn name(&self) -> &'static str { self.0.name() }
        fn label(&self) -> String { self.0.name().into() }
        fn operands(&self) -> &[usize] { self.0.operands() }
        fn accesses(&self) -> &'static [Access] { self.0.accesses() }
        fn doubles(&self) -> BitSet { BitSet::default() }
        fn captures(&self) -> SmallVec<[u64; 2]> { SmallVec::new() }
        fn selects(&self) -> bool { false }
        fn emit(&self, _: &mut crate::emitted::Assembler, _: &[u8], _: &crate::emitted::Exits) {}
        fn cold(&self) -> Option<crate::emitted::Cold> { None }
        fn with_operands(&self, _: &[usize]) -> Rc<dyn Emitted> { unreachable!() }
    }

    /// A residual of a test block.
    enum Residual {
        Op(Box<dyn Window>),
        Emitted(Box<dyn Emitted>),
        /// An inline guard of a slot.
        Guard(usize),
        Flush,
        /// A jump to blocks of the region.
        Jump(Vec<usize>),
    }

    fn bin(a: usize, b: usize, d: usize) -> Residual { Residual::Op(Box::new(Bin::new(&[a, b, d]))) }
    fn get(a: usize, d: usize) -> Residual { Residual::Op(Box::new(Get::new(&[a, d]))) }
    fn out(d: usize) -> Residual { Residual::Op(Box::new(Out::new(&[d]))) }
    fn test(a: usize) -> Residual { Residual::Op(Box::new(Test::new(&[a]))) }
    fn copy(a: usize, d: usize) -> Residual { Residual::Op(Box::new(Move::new(&[a, d]))) }
    fn emitted(a: usize, b: usize, d: usize) -> Residual { Residual::Emitted(Box::new(TestEmitted(Box::new(Bin::new(&[a, b, d]))))) }

    /// The region of `blocks`, entered at the first, each edge weighing as `weights` says and else
    /// 1, each block's slots of a class of `classes` one value at its start, with each block's
    /// residuals as planning sees them.
    fn region<'a>(blocks: &'a [Vec<Residual>], weights: &[((usize, usize), u64)], classes: &[Vec<Option<u32>>]) -> (Region, Vec<Vec<Step<'a>>>) {
        let weight = |from: usize, to: usize| weights.iter().find(|&&(edge, _)| edge == (from, to)).map_or(1, |&(_, w)| w);
        let mut ins = vec![0; blocks.len()];
        let mut built = Vec::new();
        for (b, residuals) in blocks.iter().enumerate() {
            let (mut events, mut copies, mut firsts, mut edges) = (Vec::new(), Vec::new(), Vec::new(), SmallVec::new());
            for res in residuals {
                firsts.push(events.len());
                match res {
                    Residual::Op(w) => {
                        let operands = w.operands().iter().zip(w.accesses());
                        events.extend(operands.clone().filter(|(_, a)| a.reads()).map(|(&slot, _)| Event::Read(slot)));
                        for (&slot, _) in operands.filter(|(_, a)| a.writes()) {
                            if w.copies() {
                                copies.push((events.len(), w.operands()[0], slot));
                            }
                            events.push(Event::Write(slot));
                        }
                    }
                    Residual::Emitted(e) => {
                        let operands = e.operands().iter().zip(e.accesses());
                        events.extend(operands.clone().filter(|(_, a)| a.reads()).map(|(&slot, _)| Event::Read(slot)));
                        events.extend(operands.filter(|(_, a)| a.writes()).map(|(&slot, _)| Event::Write(slot)));
                    }
                    &Residual::Guard(slot) => events.push(Event::Read(slot)),
                    Residual::Flush => events.push(Event::Flush),
                    Residual::Jump(targets) => {
                        for &to in targets {
                            events.push(Event::Edge(to));
                            edges.push((to, weight(b, to)));
                            ins[to] += weight(b, to);
                        }
                    }
                }
            }
            firsts.push(events.len());
            let classes = classes.get(b).cloned().unwrap_or_default();
            built.push(Block { events, weights: edges, id: b, ran: true, copies, firsts, classes, ..Block::default() });
        }
        for (b, block) in built.iter_mut().enumerate() {
            block.weight = ins[b].max(u64::from(b == 0));
        }
        let steps = blocks
            .iter()
            .map(|residuals| {
                residuals
                    .iter()
                    .map(|res| match res {
                        Residual::Op(w) if w.copies() => Step::Move(Framed::new(&**w, 0)),
                        Residual::Op(w) => Step::Window(Framed::new(&**w, 0), (0..=WINDOW - w.operands().len()).collect()),
                        Residual::Emitted(e) => Step::Emitted(Framed::emitted(&**e, 0)),
                        _ => Step::Other,
                    })
                    .collect()
            })
            .collect();
        (Region::new(built), steps)
    }

    /// Plan `blocks`, as `region` builds them, and generate their code's window moves as code
    /// generation does, which checks
    /// each op's plan and that no dirty value is dropped without a store, and that each plan has
    /// one register to a value. The region's traces, and by edge what its jump's transfer to its
    /// target's entry window emits.
    fn planned(blocks: &[Vec<Residual>], weights: &[((usize, usize), u64)], classes: &[Vec<Option<u32>>]) -> (Vec<Vec<usize>>, Vec<((usize, usize), SmallVec<[Emit; 16]>)>) {
        let (region, steps) = region(blocks, weights, classes);
        let traces = region.traces(Policy::Unidirectional);
        let hot = region.hot_path(&traces);
        let plans = plan(&region, &traces, &hot, &steps);
        let one_each = |placement: &Placement| {
            let values: Vec<u32> = placement.iter().flatten().copied().collect();
            values.iter().enumerate().all(|(i, value)| !values[..i].contains(value))
        };
        let mut edges = Vec::new();
        for (b, plan) in plans.iter().enumerate() {
            assert!(one_each(&plan.entry), "block {b}'s entry window has a value in two registers");
            let mut alloc = WindowAlloc::entering(plan.entry_window(), &plan.numbers, &plan.firsts);
            for (off, res) in blocks[b].iter().enumerate() {
                alloc.at(off);
                if let Some((_, want)) = plan.placed[off] {
                    assert!(one_each(&want), "block {b}'s placement {off} has a value in two registers");
                }
                match (&steps[b][off], res) {
                    (Step::Window(op, _) | Step::Move(op), _) => {
                        let (skip, want) = plan.placed[off].expect("a placed window op");
                        alloc.planned(op, skip, &want);
                    }
                    (Step::Emitted(op), _) => {
                        let (out, want) = plan.placed[off].expect("a placed emitted op");
                        alloc.planned_emitted(op, out, &want);
                    }
                    (_, Residual::Flush) => {
                        alloc.flush();
                    }
                    (_, Residual::Jump(targets)) => {
                        for &to in targets {
                            edges.push(((b, to), alloc.cache().transfer(&plans[to].entry_window())));
                        }
                    }
                    _ => {}
                }
            }
        }
        (traces, edges)
    }

    /// Whether `to` follows `from` in a trace.
    fn follows(traces: &[Vec<usize>], from: usize, to: usize) -> bool {
        traces.iter().any(|trace| trace.windows(2).any(|pair| pair == [from, to]))
    }

    /// An edge between consecutive blocks of a trace moves and loads nothing: the next block is
    /// entered with the window the jump has. It may store a dirty value the plan let go.
    fn straight(traces: &[Vec<usize>], edges: &[((usize, usize), SmallVec<[Emit; 16]>)]) {
        for ((from, to), emits) in edges {
            if follows(traces, *from, *to) {
                assert!(emits.iter().all(|emit| matches!(emit, Emit::Store { .. })), "{from} -> {to} in a trace: {emits:?}");
            }
        }
    }

    /// What the edge `from` -> `to` emits.
    fn edge<'e>(edges: &'e [((usize, usize), SmallVec<[Emit; 16]>)], from: usize, to: usize) -> &'e [Emit] {
        &edges.iter().find(|(edge, _)| *edge == (from, to)).expect("the edge").1
    }

    /// A loop that fits in the window carries its values round with no code on its back edge. A
    /// window op's output is in a register of its run other than its inputs', so the loop writes
    /// only a temporary.
    #[test]
    fn a_loop_in_the_window_has_a_free_back_edge() {
        // 0 sets up 0 and 1; 1 heads the loop, adding 0 and 1 into 2; 2 tests 2 and goes back
        // round to 1, else out to 3.
        let blocks = vec![
            vec![out(0), out(1), Residual::Jump(vec![1])],
            vec![bin(0, 1, 2), Residual::Jump(vec![2])],
            vec![test(2), Residual::Jump(vec![1, 3])],
            vec![],
        ];
        let (traces, edges) = planned(&blocks, &[((1, 2), 100), ((2, 1), 99), ((2, 3), 1)], &[]);
        straight(&traces, &edges);
        assert_eq!(edge(&edges, 2, 1), &[], "the back edge");
    }

    /// A loop of emitted ops, which write their outputs in any register, keeps the values it
    /// writes where its header has them.
    #[test]
    fn a_loop_of_emitted_ops_has_a_free_back_edge() {
        // 1 heads the loop: 2 = 0 + 1, 0 = 2 + 1, and 2 tests 0.
        let blocks = vec![
            vec![out(0), out(1), Residual::Jump(vec![1])],
            vec![emitted(0, 1, 2), emitted(2, 1, 0), Residual::Jump(vec![2])],
            vec![test(0), Residual::Jump(vec![1, 3])],
            vec![get(0, 4)],
        ];
        let (traces, edges) = planned(&blocks, &[((1, 2), 100), ((2, 1), 99), ((2, 3), 1)], &[]);
        straight(&traces, &edges);
        assert_eq!(edge(&edges, 2, 1), &[], "the back edge");
    }

    /// Random regions of up to 7 blocks over 6 slots, with window ops, emitted ops, copies, guards
    /// and flushes, every block reachable from the first, and slots its context knows equal at a
    /// block's start: code generation runs each plan, every plan has one register to a value, and
    /// edges between consecutive blocks of a trace move and load nothing.
    #[test]
    fn random_regions_plan() {
        let mut rng = Rng(0x2545f4914f6cdd1d);
        for _ in 0..2000 {
            let n = 1 + rng.below(7);
            let mut targets: Vec<Vec<usize>> = (0..n).map(|_| (0..rng.below(3)).map(|_| rng.below(n)).collect()).collect();
            for b in 1..n {
                let from = rng.below(b);
                targets[from].push(b);
            }
            for to in &mut targets {
                to.sort_unstable();
                to.dedup();
            }
            let blocks: Vec<Vec<Residual>> = (0..n)
                .map(|b| {
                    let mut residuals: Vec<Residual> = Vec::new();
                    for _ in 0..rng.below(6) {
                        let (x, y, z) = (rng.below(6), rng.below(6), rng.below(6));
                        residuals.push(match rng.below(8) {
                            0 => bin(x, y, z),
                            1 => get(x, y),
                            2 => out(x),
                            3 => test(x),
                            4 => copy(x, y),
                            5 => emitted(x, y, z),
                            6 if rng.below(3) == 0 => Residual::Flush,
                            _ => Residual::Guard(x),
                        });
                    }
                    residuals.push(Residual::Jump(targets[b].clone()));
                    residuals
                })
                .collect();
            let mut weights = Vec::new();
            for (b, to) in targets.iter().enumerate() {
                for &t in to {
                    weights.push(((b, t), rng.below(100) as u64));
                }
            }
            let classes: Vec<Vec<Option<u32>>> = (0..n).map(|_| (0..6).map(|_| (rng.below(3) == 0).then(|| rng.below(2) as u32)).collect()).collect();
            let (traces, edges) = planned(&blocks, &weights, &classes);
            straight(&traces, &edges);
        }
    }
}
