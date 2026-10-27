//! Planning a region's window: which value each register is wanted to hold before each window op,
//! trace by trace. See Note [Window planning].

use std::collections::HashMap;
use std::rc::Rc;

use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use crate::bitset::BitSet;
use crate::trace::{At, Event, FutureUse, Hint, HotPath, Number, Region, Slots};
use crate::window::WINDOW;
use crate::window_alloc::{Cache, Framed, Placement, RENAME};

// Note [Window planning]
// ~~~~~~~~~~~~~~~~~~~~~~
// A region's window is planned one trace at a time, the hottest first, each in one pass backward
// over its blocks' residuals. The pass keeps the value each register is wanted to hold, and when
// that value is next used. A trace starts from what the block it goes on into wants: that block's
// entry window if it is planned, its values matched by the slots naming them at the jump, else its
// future reads, in the registers their hints give.
//
// Going up past a residual, the values it makes are wanted no longer, as they don't exist above
// it, and those it reads are wanted in registers. A window op runs at the `SKIP` that leaves the
// fewest wanted values out of place, the highest of those; its inputs are wanted in its run, and a
// value the run displaces moves to a free register. An emitted op's output goes in a register its
// value is wanted in, else a free one, and its inputs stay where they are wanted, else go into
// free registers. A `Move` is a rename, which needs its value in some register, as does a guard.
// A value wanted in a register no other takes goes into a free one: the one its hint gives first,
// then one not reserved for another value. With none free, the value next used last is wanted no
// longer.
//
// A value read before it is overwritten on its hot path has a future-use cell, and its hint is
// the register its cell keeps it in. A cell no register is given yet gets the first its value is
// wanted in, wherever the pass wants it. The cell's register is then reserved for its values, as
// Rogers' future-active sets ("Efficient global register allocation", 2020): another value may
// only take it while none of them is live, which each value's live range along its trace says.
// So going up a loop's trace, the values its back edge wants keep the registers the back edge wants
// them in, and a value live across the loop keeps its own. With every free register reserved, a
// value takes one anyway, and the value it is reserved for goes elsewhere.
//
// What is wanted before each op is its placement, and at a block's start its entry window. A
// block's code after its jump into the next block of its trace is its cold path, planned the same
// way from nothing wanted. A loop's header has dirty the values its back edges bring written, and
// wants each of them it doesn't already, in its hint's register if that is free.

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
    /// The slots its entry window has dirty, whichever jump into it is
    /// compiled first.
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
    /// Its entry window, when `from` is the window of the first jump into it
    /// compiled.
    pub fn entry_window(&self, from: &Cache) -> Cache {
        Cache::entry(self.entry, &self.unboxed, from, &self.dirty, At { numbers: &self.numbers, event: 0 })
    }
}

/// A value a register is wanted to hold, and when it is next used: the higher, the later.
#[derive(Debug, Clone, Copy)]
struct Want {
    value: u32,
    next: usize,
}

type Wants = [Option<Want>; WINDOW];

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
    let mut planner = Planner { region, hot, steps, cells, clock: LATER };
    for t in region.visiting_order(traces) {
        planner.trace(&traces[t], &headers, &mut plans);
    }
    plans.into_iter().map(|plan| plan.expect("every block in a trace")).collect()
}

struct Planner<'a, 'op> {
    region: &'a Region,
    hot: &'a HotPath,
    steps: &'a [Vec<Step<'op>>],
    cells: HashMap<u32, SmallVec<[Rc<Hint>; 2]>, FxBuildHasher>,
    /// The step being planned, counted down from the region's last.
    clock: usize,
}

impl<'a, 'op> Planner<'a, 'op> {
    /// What block `b`'s slots name at its event `event`.
    fn at(&self, b: usize, event: usize) -> At<'a> {
        At { numbers: &self.hot.numbers[b], event }
    }

    fn trace(&mut self, trace: &[usize], headers: &[usize], plans: &mut [Option<BlockPlan>]) {
        let last = *trace.last().expect("a trace has a block");
        let mut wants = self.start(last, plans);
        for &b in trace.iter().rev() {
            let firsts = &self.region.blocks[b].firsts;
            let count = firsts.len() - 1;
            let mut placed = vec![None; count];
            // The residuals up to the one jumping into the next block are on the hot path.
            let hot = self.hot.ends[b].map_or(count, |end| firsts[..count].partition_point(|&first| first <= end));
            let mut cold = [None; WINDOW];
            for off in (hot..count).rev() {
                self.step(b, off, &mut cold, &mut placed);
            }
            for off in (0..hot).rev() {
                self.step(b, off, &mut wants, &mut placed);
            }
            let start = self.at(b, 0);
            let future = &self.hot.future[b];
            let mut dirty = Slots::default();
            if headers.contains(&b) {
                for (slot, hint) in future.hints.iter().filter(|(_, hint)| hint.written.get()) {
                    dirty.insert(*slot);
                    let (Some(reg), Some(value)) = (hint.register.get(), start.value(*slot)) else { continue };
                    if wants[reg].is_none() && holding(&wants, value).is_none() {
                        wants[reg] = Some(Want { value, next: LATER });
                    }
                }
            }
            plans[b] = Some(BlockPlan {
                entry: values(&wants),
                unboxed: BitSet::default(),
                dirty,
                placed,
                numbers: self.hot.numbers[b].clone(),
                firsts: firsts.clone(),
            });
        }
    }

    /// What the block block `last` goes on into wants at its jump there.
    fn start(&self, last: usize, plans: &[Option<BlockPlan>]) -> Wants {
        let mut wants = [None; WINDOW];
        let (Some(next), Some(end)) = (self.hot.next[last], self.hot.ends[last]) else { return wants };
        let here = self.at(last, end);
        match &plans[next] {
            Some(plan) => {
                let there = self.at(next, 0);
                for reg in 0..WINDOW {
                    let Some(value) = plan.entry[reg] else { continue };
                    wants[reg] = there.named(value).find_map(|slot| here.value(slot)).map(|value| Want { value, next: LATER });
                    if let Some(want) = wants[reg] {
                        self.claim(want.value, reg);
                    }
                }
            }
            None => {
                // Its cells are its slots', as it may be numbered apart from the trace.
                let future = &self.hot.future[next];
                let mut unhinted: SmallVec<[(usize, u32); WINDOW]> = SmallVec::new();
                for slot in future.reads.iter() {
                    let Some(value) = here.value(slot) else { continue };
                    match cell(future, slot).and_then(|cell| cell.register.get()) {
                        Some(reg) if wants[reg].is_none() => {
                            wants[reg] = Some(Want { value, next: LATER });
                            self.claim(value, reg);
                        }
                        _ => unhinted.push((slot, value)),
                    }
                }
                for (slot, value) in unhinted {
                    if holding(&wants, value).is_none() && let Some(reg) = self.free(&wants, &[], value) {
                        wants[reg] = Some(Want { value, next: LATER });
                        self.claim(value, reg);
                        if let Some(cell) = cell(future, slot) && cell.register.get().is_none() {
                            cell.register.set(Some(reg));
                        }
                    }
                }
            }
        }
        wants
    }

    /// Plan residual `off` of block `b`: from `wants`, what is wanted after it, to what is wanted
    /// before it.
    fn step(&mut self, b: usize, off: usize, wants: &mut Wants, placed: &mut [Option<(u8, Placement)>]) {
        self.clock -= 1;
        let now = self.clock;
        let firsts = &self.region.blocks[b].firsts;
        let (before, after) = (self.at(b, firsts[off]), self.at(b, firsts[off + 1]));
        let at = match &self.steps[b][off] {
            Step::Window(op, skips) => {
                let (slots, accesses) = (op.slots(), op.op.accesses());
                let input = |i: usize| before.value(slots[i]).expect("an input the value numbering names");
                let output = |i: usize| after.value(slots[i]).expect("an output the value numbering names");
                let outputs: SmallVec<[u32; WINDOW]> = (0..slots.len()).filter(|&i| accesses[i].writes()).map(output).collect();
                // Whether `value`, wanted in `reg` after the op, is there when it runs at `skip`.
                let kept = |skip: usize, reg: usize, value: u32| match reg.checked_sub(skip).filter(|&i| i < slots.len()) {
                    Some(i) if accesses[i].writes() => output(i) == value,
                    Some(i) => accesses[i].reads() && input(i) == value,
                    None => !outputs.contains(&value),
                };
                let displaced = |skip: usize| (0..WINDOW).filter(|&reg| wants[reg].is_some_and(|want| !kept(skip, reg, want.value))).count();
                let skip = skips
                    .iter()
                    .copied()
                    .filter(|&skip| skip + slots.len() <= WINDOW)
                    .min_by_key(|&skip| (displaced(skip), std::cmp::Reverse(skip)))
                    .expect("a window op with a usable SKIP");
                let run: SmallVec<[usize; WINDOW]> = (skip..skip + slots.len()).collect();
                let mut moved: SmallVec<[Want; WINDOW]> = SmallVec::new();
                for reg in 0..WINDOW {
                    let Some(want) = wants[reg] else { continue };
                    if outputs.contains(&want.value) {
                        wants[reg] = None;
                    } else if run.contains(&reg) && !kept(skip, reg, want.value) {
                        moved.push(want);
                        wants[reg] = None;
                    }
                }
                for i in (0..slots.len()).filter(|&i| accesses[i].reads()) {
                    wants[skip + i] = Some(Want { value: input(i), next: now });
                    refresh(wants, input(i), now);
                    self.claim(input(i), skip + i);
                }
                for want in moved {
                    self.place(wants, want, &run);
                }
                Some(skip as u8)
            }
            Step::Move(op) => {
                let value = before.value(op.slots()[0]).expect("an input the value numbering names");
                assert_eq!(after.value(op.slots()[1]), Some(value), "a move whose output the value numbering doesn't join to its input");
                self.place(wants, Want { value, next: now }, &[]);
                Some(RENAME as u8)
            }
            Step::Emitted(op) => {
                let (slots, accesses) = (op.slots(), op.op.accesses());
                let writes: SmallVec<[usize; 1]> = (0..slots.len()).filter(|&i| accesses[i].writes()).collect();
                assert!(writes.len() <= 1, "an emitted op with more than one output");
                let out = match writes.first() {
                    Some(&i) => {
                        let value = after.value(slots[i]).expect("an output the value numbering names");
                        let reg = holding(wants, value);
                        for want in wants.iter_mut() {
                            if want.is_some_and(|want| want.value == value) {
                                *want = None;
                            }
                        }
                        let reg = reg.or_else(|| self.free(wants, &[], value)).unwrap_or_else(|| room(wants, &[]));
                        self.claim(value, reg);
                        reg
                    }
                    None => 0,
                };
                for i in (0..slots.len()).filter(|&i| accesses[i].reads()) {
                    let value = before.value(slots[i]).expect("an input the value numbering names");
                    // An input of the slot the op writes may be in its output's register.
                    let shares = writes.first().is_some_and(|&w| slots[w] == slots[i]) && wants[out].is_none();
                    if shares && holding(wants, value).is_none() {
                        wants[out] = Some(Want { value, next: now });
                        self.claim(value, out);
                    } else {
                        let taken: &[usize] = if writes.is_empty() { &[] } else { &[out] };
                        self.place(wants, Want { value, next: now }, taken);
                    }
                    assert!(holding(wants, value).is_some(), "an emitted op's input with no register");
                }
                Some(out as u8)
            }
            Step::Other => {
                for event in &self.region.blocks[b].events[firsts[off]..firsts[off + 1]] {
                    if let &Event::Read(slot) = event && let Some(value) = before.value(slot) {
                        self.place(wants, Want { value, next: now }, &[]);
                    }
                }
                None
            }
        };
        for want in wants.iter_mut() {
            if want.is_some_and(|want| before.named(want.value).next().is_none()) {
                *want = None;
            }
        }
        if let Some(at) = at {
            placed[off] = Some((at, values(wants)));
        }
    }

    /// Want `want` in a register, unless one has it already, other than those of `taken`: the one
    /// its hint gives if it is free, else another free one, else the one whose value is next used
    /// last, unless that is `want`'s.
    fn place(&self, wants: &mut Wants, want: Want, taken: &[usize]) {
        if holding(wants, want.value).is_some() {
            refresh(wants, want.value, want.next);
            return;
        }
        let free = |reg: &usize| !taken.contains(reg) && wants[*reg].is_none();
        let reg = self
            .hint(want.value)
            .filter(free)
            .or_else(|| self.free(wants, taken, want.value))
            .or_else(|| {
                let last = (0..WINDOW).filter(|reg| !taken.contains(reg)).max_by_key(|&reg| wants[reg].map(|want| want.next))?;
                wants[last].is_some_and(|other| other.next > want.next).then_some(last)
            });
        if let Some(reg) = reg {
            wants[reg] = Some(want);
            self.claim(want.value, reg);
        }
    }

    /// A free register of `wants` for `value`, other than those of `taken`: the lowest not reserved
    /// for another value live at the same time, else the lowest.
    fn free(&self, wants: &Wants, taken: &[usize], value: u32) -> Option<usize> {
        let open = || (0..WINDOW).filter(|&reg| !taken.contains(&reg) && wants[reg].is_none());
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

    /// `value` is wanted in `reg`: each of its cells no register is given yet gets it.
    fn claim(&self, value: u32, reg: usize) {
        for cell in self.cells.get(&value).into_iter().flatten().filter(|cell| cell.register.get().is_none()) {
            cell.register.set(Some(reg));
        }
    }
}

/// `future`'s cell of `slot`, if it has one.
fn cell(future: &FutureUse, slot: usize) -> Option<&Rc<Hint>> {
    future.hints.iter().find(|(s, _)| *s == slot).map(|(_, hint)| hint)
}

/// A register `wants` has `value` in.
fn holding(wants: &Wants, value: u32) -> Option<usize> {
    (0..WINDOW).find(|&reg| wants[reg].is_some_and(|want| want.value == value))
}

/// `value`, wanted in some registers, is next used at `next`.
fn refresh(wants: &mut Wants, value: u32, next: usize) {
    for want in wants.iter_mut().flatten().filter(|want| want.value == value) {
        want.next = want.next.min(next);
    }
}

/// A register for a value: a free one, else the one whose value is next used last, which is
/// wanted no longer.
fn room(wants: &mut Wants, taken: &[usize]) -> usize {
    let open = || (0..WINDOW).filter(|reg| !taken.contains(reg));
    let reg = open()
        .find(|&reg| wants[reg].is_none())
        .or_else(|| open().max_by_key(|&reg| wants[reg].map(|want| want.next)))
        .expect("a register for a value");
    wants[reg] = None;
    reg
}

/// The value each register is wanted to hold.
fn values(wants: &Wants) -> Placement {
    wants.map(|want| want.map(|want| want.value))
}
