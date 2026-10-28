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
// A region's window is planned one trace at a time, the hottest first, each in one pass backward
// over its blocks' residuals. The pass keeps an assignment of values to registers, one register
// to a value and one value to a register, with when each value is next used. A trace starts from
// what the block it goes on into wants: that block's entry window if it is planned, its values
// matched by the slots naming them at the jump, else its future reads, in the registers their
// hints give.
//
// Going up past a residual, the values it makes don't exist above it and lose their registers,
// and those it reads get registers if they have none. A window op's operands are a run of
// registers at its `SKIP`, which code generation moves its inputs into: a constraint at the op
// alone, not an assignment. The op runs at the `SKIP` costing the fewest moves: an input not
// already in its run, an output whose register after the op is another, and a value in a register
// of the run, live across the op, which must move out of it. Among those, the run its inputs'
// hints give most of, then the highest. An input with no register takes its run's, and a value the
// run displaces another register. An emitted op reads its inputs in their registers, and its
// output goes in its register after the op, else a free one; an input may share it when its value
// doesn't exist after the op. A `Move` makes no new value, and needs its value in a register, as
// does a guard.
//
// A value getting a register takes the one its hint gives if that is free, else a free one not
// reserved for another value, else any free one. With none free, the value next used last loses
// its register.
//
// A value read before it is overwritten on its hot path has a future-use cell, and its hint is
// the register its cell keeps it in. A cell no register is given yet gets the first its value is
// assigned. The cell's register is then reserved for its values, as Rogers' future-active sets
// ("Efficient global register allocation", 2020): another value may only take it while none of
// them is live, which each value's live range along its trace says. So going up a loop's trace,
// the values its back edge wants keep the registers the back edge wants them in, and a value live
// across the loop keeps its own.
//
// The assignment before each op is its placement, and at a block's start its entry window. A
// block's code after its jump into the next block of its trace is its cold path, planned the same
// way from nothing assigned. A block's entry has dirty the slots it may come into written along
// the hot path. What a block's entry holds is its future reads, and at a loop's header the values
// its back edges bring written too, each in its cell's register: a loop's header assigns those it
// hasn't, and a trace going on into a block not planned yet starts from them, so that both ends of
// a loop agree on what they hold whichever is planned first. A trace's start gives no cell a
// register: a loop's cells get theirs where the pass first places its values going up the loop, as
// its ops' runs allow, and a back edge whose start's registers differ is resolved by a parallel
// move.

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
    /// The slots its entry window has dirty: those it may come into written along the hot path.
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

/// The value each register is assigned, and when that value is next used: the higher, the later.
/// A value has at most one register.
#[derive(Debug, Clone, Copy, Default)]
struct Assignment([Option<(u32, usize)>; WINDOW]);

impl Assignment {
    /// The register `value` is assigned, if any.
    fn register(&self, value: u32) -> Option<usize> {
        (0..WINDOW).find(|&reg| self.0[reg].is_some_and(|(v, _)| v == value))
    }

    /// The value `reg` is assigned, if any.
    fn value(&self, reg: usize) -> Option<u32> {
        self.0[reg].map(|(value, _)| value)
    }

    fn free(&self, reg: usize) -> bool {
        self.0[reg].is_none()
    }

    /// Take `value` out of its register, giving the register and when it is next used.
    fn unassign(&mut self, value: u32) -> Option<(usize, usize)> {
        let reg = self.register(value)?;
        let (_, next) = self.0[reg].take().expect("an assigned register");
        Some((reg, next))
    }

    /// `value`, assigned a register, is next used at `next`.
    fn used(&mut self, value: u32, next: usize) {
        if let Some(reg) = self.register(value) {
            let (_, at) = self.0[reg].as_mut().expect("an assigned register");
            *at = (*at).min(next);
        }
    }

    fn placement(&self) -> Placement {
        self.0.map(|assigned| assigned.map(|(value, _)| value))
    }
}

/// When a value wanted by what a trace goes on into is next used: after any use in the trace.
const LATER: usize = usize::MAX;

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
    let mut planner = Planner { region, hot, steps, cells, headers, clock: LATER };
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
    /// The step being planned, counted down from the region's last.
    clock: usize,
}

impl<'a, 'op> Planner<'a, 'op> {
    /// What block `b`'s slots name at its event `event`.
    fn at(&self, b: usize, event: usize) -> At<'a> {
        At { numbers: &self.hot.numbers[b], event }
    }

    fn trace(&mut self, trace: &[usize], plans: &mut [Option<BlockPlan>]) {
        let last = *trace.last().expect("a trace has a block");
        let mut state = self.start(last, plans);
        for &b in trace.iter().rev() {
            let firsts = &self.region.blocks[b].firsts;
            let count = firsts.len() - 1;
            let mut placed = vec![None; count];
            // The residuals up to the one jumping into the next block are on the hot path.
            let hot = self.hot.ends[b].map_or(count, |end| firsts[..count].partition_point(|&first| first <= end));
            let mut cold = Assignment::default();
            for off in (hot..count).rev() {
                self.step(b, off, &mut cold, &mut placed);
            }
            for off in (0..hot).rev() {
                self.step(b, off, &mut state, &mut placed);
            }
            if self.headers.contains(&b) {
                self.enter(&mut state, b, self.at(b, 0), true);
            }
            plans[b] = Some(BlockPlan {
                entry: state.placement(),
                unboxed: BitSet::default(),
                dirty: self.hot.dirty[b],
                placed,
                numbers: self.hot.numbers[b].clone(),
                firsts: firsts.clone(),
            });
        }
    }

    /// What the block block `last` goes on into wants at its jump there.
    fn start(&self, last: usize, plans: &[Option<BlockPlan>]) -> Assignment {
        let mut state = Assignment::default();
        let (Some(next), Some(end)) = (self.hot.next[last], self.hot.ends[last]) else { return state };
        let here = self.at(last, end);
        match &plans[next] {
            Some(plan) => {
                let there = self.at(next, 0);
                for reg in 0..WINDOW {
                    let Some(value) = plan.entry[reg] else { continue };
                    if let Some(value) = there.named(value).find_map(|slot| here.value(slot)) && state.register(value).is_none() {
                        self.assign(&mut state, reg, value, LATER);
                    }
                }
            }
            None => self.enter(&mut state, next, here, false),
        }
        state
    }

    /// Assign what block `b`'s entry holds that `state` doesn't, its values as `at` names them: its
    /// future reads, and at a loop's header the values its back edges bring written, each in its
    /// cell's register if that is free, else in another free one, which a cell no register is given
    /// yet gets if `fills`. Its cells are its slots', as `at` may be of another block, numbered apart
    /// from it.
    fn enter(&self, state: &mut Assignment, b: usize, at: At, fills: bool) {
        let future = &self.hot.future[b];
        let header = self.headers.contains(&b);
        let mut unhinted: SmallVec<[(&Rc<Hint>, u32); WINDOW]> = SmallVec::new();
        for (slot, cell) in future.hints.iter().filter(|(slot, cell)| future.reads.contains(*slot) || header && cell.written.get()) {
            let Some(value) = at.value(*slot) else { continue };
            if state.register(value).is_some() {
                continue;
            }
            match cell.register.get() {
                Some(reg) if state.free(reg) => self.give(state, reg, value, LATER, fills),
                _ => unhinted.push((cell, value)),
            }
        }
        for (cell, value) in unhinted {
            if state.register(value).is_none() && let Some(reg) = self.free(state, &[], value) {
                self.give(state, reg, value, LATER, fills);
                if fills && cell.register.get().is_none() {
                    cell.register.set(Some(reg));
                }
            }
        }
    }

    /// Plan residual `off` of block `b`: from `state`, the assignment after it, to the assignment
    /// before it.
    fn step(&mut self, b: usize, off: usize, state: &mut Assignment, placed: &mut [Option<(u8, Placement)>]) {
        self.clock -= 1;
        let now = self.clock;
        let firsts = &self.region.blocks[b].firsts;
        let (before, after) = (self.at(b, firsts[off]), self.at(b, firsts[off + 1]));
        let at = match &self.steps[b][off] {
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
                let output = |value: u32| outputs.iter().any(|&(_, v)| v == value);
                // Whether the op at `skip` leaves `reg`'s value where it is: its input there, or
                // an output, which doesn't exist above it.
                let keeps = |skip: usize, reg: usize, value: u32| output(value) || inputs.iter().any(|&(i, v)| skip + i == reg && v == value);
                let cost = |skip: usize| {
                    let moved_in = inputs.iter().filter(|&&(i, value)| state.register(value) != Some(skip + i)).count();
                    let moved_out = outputs.iter().filter(|&&(i, value)| state.register(value).is_some_and(|reg| reg != skip + i)).count();
                    let displaced = (skip..skip + slots.len()).filter(|&reg| state.value(reg).is_some_and(|value| !keeps(skip, reg, value))).count();
                    moved_in + moved_out + displaced
                };
                let hinted = |skip: usize| inputs.iter().filter(|&&(i, value)| self.hint(value) == Some(skip + i)).count();
                let skip = skips
                    .iter()
                    .copied()
                    .filter(|&skip| skip + slots.len() <= WINDOW)
                    .min_by_key(|&skip| (cost(skip), std::cmp::Reverse(hinted(skip)), std::cmp::Reverse(skip)))
                    .expect("a window op with a usable SKIP");
                let run: SmallVec<[usize; WINDOW]> = (skip..skip + slots.len()).collect();
                for &(_, value) in &outputs {
                    state.unassign(value);
                }
                let mut displaced: SmallVec<[(u32, usize); WINDOW]> = SmallVec::new();
                for &reg in &run {
                    if let Some(value) = state.value(reg) && !keeps(skip, reg, value) {
                        let (_, next) = state.unassign(value).expect("an assigned value");
                        displaced.push((value, next));
                    }
                }
                for &(i, value) in &inputs {
                    if state.register(value).is_some() {
                        state.used(value, now);
                    } else if state.free(skip + i) {
                        self.assign(state, skip + i, value, now);
                    } else {
                        self.place(state, value, now, &[]);
                    }
                }
                for (value, next) in displaced {
                    self.place(state, value, next, &run);
                }
                Some(skip as u8)
            }
            Step::Move(op) => {
                let value = before.value(op.slots()[0]).expect("an input the value numbering names");
                assert_eq!(after.value(op.slots()[1]), Some(value), "a move whose output the value numbering doesn't join to its input");
                self.place(state, value, now, &[]);
                assert!(state.register(value).is_some(), "a renamed value with no register");
                Some(RENAME as u8)
            }
            Step::Emitted(op) => {
                let (slots, accesses) = (op.slots(), op.op.accesses());
                let writes: SmallVec<[usize; 1]> = (0..slots.len()).filter(|&i| accesses[i].writes()).collect();
                assert!(writes.len() <= 1, "an emitted op with more than one output");
                let out = writes.first().map(|&i| {
                    let value = after.value(slots[i]).expect("an output the value numbering names");
                    match state.unassign(value) {
                        Some((reg, _)) => reg,
                        None => self.room(state, value),
                    }
                });
                let taken: SmallVec<[usize; 1]> = out.into_iter().collect();
                for i in (0..slots.len()).filter(|&i| accesses[i].reads()) {
                    let value = before.value(slots[i]).expect("an input the value numbering names");
                    if state.register(value).is_some() {
                        state.used(value, now);
                        continue;
                    }
                    // Its register is free for the output once it is read, if nothing names it
                    // after the op, unless its hint gives it another.
                    let hinted = self.hint(value).is_some_and(|reg| !taken.contains(&reg) && state.free(reg));
                    match out {
                        Some(out) if !hinted && state.free(out) && after.named(value).next().is_none() => self.assign(state, out, value, now),
                        _ => self.place(state, value, now, &taken),
                    }
                    assert!(state.register(value).is_some(), "an emitted op's input with no register");
                }
                Some(out.unwrap_or(0) as u8)
            }
            Step::Other => {
                for event in &self.region.blocks[b].events[firsts[off]..firsts[off + 1]] {
                    if let &Event::Read(slot) = event && let Some(value) = before.value(slot) {
                        self.place(state, value, now, &[]);
                    }
                }
                None
            }
        };
        for reg in 0..WINDOW {
            if let Some(value) = state.value(reg) && before.named(value).next().is_none() {
                state.unassign(value);
            }
        }
        if let Some(at) = at {
            placed[off] = Some((at, state.placement()));
        }
    }

    /// Assign `value` a register, unless it has one, other than those of `taken`: the one its hint
    /// gives if it is free, else another free one, else the one whose value is next used last,
    /// unless that is `value`, next used at `next`.
    fn place(&self, state: &mut Assignment, value: u32, next: usize, taken: &[usize]) {
        if state.register(value).is_some() {
            state.used(value, next);
            return;
        }
        let reg = self
            .hint(value)
            .filter(|&reg| !taken.contains(&reg) && state.free(reg))
            .or_else(|| self.free(state, taken, value))
            .or_else(|| {
                let last = (0..WINDOW).filter(|reg| !taken.contains(reg)).max_by_key(|&reg| state.0[reg].map(|(_, next)| next))?;
                let (other, at) = state.0[last]?;
                (at > next).then(|| {
                    state.unassign(other);
                    last
                })
            });
        if let Some(reg) = reg {
            self.assign(state, reg, value, next);
        }
    }

    /// A register for an op to write `value` into, which nothing holds before the op: a free one,
    /// else the one whose value is next used last, which loses it.
    fn room(&self, state: &mut Assignment, value: u32) -> usize {
        if let Some(reg) = self.free(state, &[], value) {
            return reg;
        }
        let reg = (0..WINDOW).max_by_key(|&reg| state.0[reg].map(|(_, next)| next)).expect("a register");
        let other = state.value(reg).expect("an assigned register");
        state.unassign(other);
        reg
    }

    /// `value` is assigned `reg`, next used at `next`. Each of its cells no register is given yet
    /// gets it.
    fn assign(&self, state: &mut Assignment, reg: usize, value: u32, next: usize) {
        self.give(state, reg, value, next, true);
    }

    /// `value` is assigned `reg`, next used at `next`, its cells no register is given yet getting
    /// it if `fills`.
    fn give(&self, state: &mut Assignment, reg: usize, value: u32, next: usize, fills: bool) {
        assert!(state.free(reg) && state.register(value).is_none(), "one value to a register");
        state.0[reg] = Some((value, next));
        for cell in self.cells.get(&value).into_iter().flatten().filter(|cell| fills && cell.register.get().is_none()) {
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
