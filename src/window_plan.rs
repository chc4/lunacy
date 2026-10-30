//! Planning a region's window: which register holds each value, by coloring the values'
//! interference graph. See Note [Window planning].

use std::collections::{HashMap, HashSet};

use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use crate::bitset::BitSet;
use crate::irc::Graph;
use crate::trace::{At, HotPath, Number, Range, Region, Slots};
use crate::window::{ACCUMULATOR, WINDOW};
use crate::window_alloc::{Cache, Framed, Op, Placement, RENAME};

// Note [Window planning]
// ~~~~~~~~~~~~~~~~~~~~~~
// A region's window is planned by coloring its values with the window's registers, by iterated
// register coalescing: two values interfere where they are live at the same place (Note [Window
// liveness]), and each value has one register its whole life. So a block is entered with the
// same registers whichever edge it is entered by, and code generation moves a value only into an
// op's run, or across an edge whose copy the coloring couldn't coalesce.
//
// A window op's operands are a run at its `SKIP`, and those in the accumulator (Note
// [Accumulator]). A run of one operand the op does not both read and write is wherever the
// coloring puts its value, at any `SKIP` the op has a stencil at. Any other `SKIP` is chosen
// before the coloring, along each line in order: the one with the most of its inputs where an
// earlier window op, or the window the region is entered with, left them, then the one whose run
// has the most registers earlier runs used, which long-lived values lose fewest registers to, then
// the highest. The op overwrites its operands' registers, so a value live across it interferes
// with each of them but its own operand's, if it is an input and no output shares its register.
// Each input and output of the op is a move to its operand's register, which coalescing removes
// when the value can have it. Each copy an edge leaving its line makes is a move too, the most
// often run tried first.
//
// A value the coloring spills has no register: its slot's stack home holds it, stored where the
// value leaves the registers. Its slot is clean from there on, so the coloring is run again on
// liveness that knows it (Note [Window liveness]). Where an op has it in a register, it is the
// same value up to the next op reading it along its line, so each stretch between the two is a
// node of its own, the gap, which saves the load the read would make, and which coalescing joins
// with the op's registers at either end; a gap the coloring spills too is a load at the read.
//
// A value one op takes in the accumulator (Note [Accumulator]) is a copy there afterwards, until
// something writes the accumulator, so between two ops taking it there along its line the copy is
// a node of its own, which only the accumulator can hold, saving the second op's move into it. A
// value's copy holds the value, so the two don't interfere.
// Anything writing the accumulator in between interferes with it, and the coloring spills it: the
// value is then moved in again. An emitted op needs its operands in registers, so it has a spilled value
// in a register of its own just at the op, a value of its own the coloring is run again with. A
// `Move` of a spilled value runs as a window op, and of one with a register is a rename.
//
// The placement before each op gives the register of each value live there, and a block's entry
// window those of the values live at its start. A block's entry has dirty the slots it may be
// entered with written since the last flush. The region is entered from a window of its own, a
// linked thunk's (Note [Thunk stitching]), whose registers are moves from the values its entry
// starts with, as often run as the entry is.

/// A residual as planning sees it.
pub enum Step<'a> {
    /// A window op, and the `SKIP`s it can run at.
    Window(Framed<'a>, SmallVec<[usize; WINDOW]>),
    /// A window op copying its first operand to its second, and the `SKIP`s it can run at.
    Move(Framed<'a>, SmallVec<[usize; WINDOW]>),
    /// An emitted op. See Note [Emitted ops].
    Emitted(Framed<'a>),
    /// Any other residual.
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
    /// The slots whose stack homes it may read from its start before it writes them.
    pub observed: Slots,
    /// Per residual, the slots dead at its start, which the window drops without storing.
    pub kills: Vec<Slots>,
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
        Cache::entry(self.entry, &self.unboxed, &self.dirty, &self.observed, At { numbers: &self.numbers, event: 0 })
    }
}

/// What a node of the interference graph stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    Register(usize),
    Value(u32),
    /// A spilled value in a register just at an emitted op: its block, residual and value.
    At(usize, usize, u32),
    /// A spilled value in a register from the op before that has it in one up to the op that reads
    /// it at a residual: its value, and the reading op's block and residual.
    Gap(u32, usize, usize),
    /// A value's copy in the accumulator, from an op taking it there to the next along its line
    /// taking it there too: its value, and the second op's block and residual.
    Copy(u32, usize, usize),
}

/// The operand of a window op that is its run alone, if the op does not both read and write it:
/// the op can run wherever that operand's value is. See Note [Window planning].
fn alone(op: &Framed) -> Option<usize> {
    let Op::Window(w) = op.op else { return None };
    let mut run = (0..op.slots().len()).filter(|&i| w.pins().in_run(i));
    let i = run.next()?;
    let access = op.op.accesses()[i];
    (run.next().is_none() && !(access.reads() && access.writes())).then_some(i)
}

/// The `SKIP` each window op of `region` runs at, by its block and residual: the one with the most
/// of its inputs where an earlier window op along its line left them, then with the most registers
/// earlier runs along its line used, then the highest. An op whose run is one operand alone has
/// the highest, for if its value has no register. `hots` is how many of each block's residuals are
/// on its trace's line, and the region is entered with `entered`, as `plan` is. See Note [Window
/// planning].
fn runs(region: &Region, traces: &[Vec<usize>], hots: &[usize], hot: &HotPath, steps: &[Vec<Step>], entered: [Option<usize>; WINDOW]) -> HashMap<(usize, usize), usize, FxBuildHasher> {
    #[derive(Clone, Default)]
    struct Runs {
        /// The register an earlier run left each value in.
        left: HashMap<u32, usize, FxBuildHasher>,
        /// The registers earlier runs used.
        used: [bool; WINDOW],
    }
    let mut chosen = HashMap::default();
    let mut choose = |b: usize, off: usize, runs: &mut Runs| {
        let (op, skips) = match &steps[b][off] {
            Step::Window(op, skips) | Step::Move(op, skips) => (op, skips),
            _ => return,
        };
        if matches!(steps[b][off], Step::Window(..)) && alone(op).is_some() {
            chosen.insert((b, off), *skips.iter().max().expect("a window op with a usable SKIP"));
            return;
        }
        let firsts = &region.blocks[b].firsts;
        let (before, after) = (At { numbers: &hot.numbers[b], event: firsts[off] }, At { numbers: &hot.numbers[b], event: firsts[off + 1] });
        let (slots, accesses) = (op.slots(), op.op.accesses());
        let inputs: SmallVec<[(usize, u32); WINDOW]> = (0..slots.len()).filter(|&i| accesses[i].reads()).filter_map(|i| Some((i, before.value(slots[i])?))).collect();
        let outputs: SmallVec<[(usize, u32); WINDOW]> = (0..slots.len()).filter(|&i| accesses[i].writes()).filter_map(|i| Some((i, after.value(slots[i])?))).collect();
        let left = |skip: usize| {
            let run = op.run(skip);
            inputs.iter().filter(|&&(i, value)| runs.left.get(&value) == Some(&run[i])).count()
        };
        let reused = |skip: usize| op.run(skip).iter().filter(|&&reg| runs.used[reg]).count();
        let skip = skips.iter().copied().max_by_key(|&skip| (left(skip), reused(skip), skip)).expect("a window op with a usable SKIP");
        let run = op.run(skip);
        runs.left.retain(|_, reg| !run.contains(reg));
        for &(i, value) in inputs.iter().chain(&outputs) {
            runs.left.insert(value, run[i]);
        }
        for &reg in &run {
            runs.used[reg] = true;
        }
        chosen.insert((b, off), skip);
    };
    for trace in traces {
        let mut runs = Runs::default();
        if trace[0] == 0 {
            let start = At { numbers: &hot.numbers[0], event: 0 };
            for (reg, slot) in entered.iter().enumerate() {
                if let Some(value) = slot.and_then(|slot| start.value(slot)) {
                    runs.left.insert(value, reg);
                }
            }
        }
        for &b in trace {
            for off in 0..hots[b] {
                choose(b, off, &mut runs);
            }
            let mut cold = runs.clone();
            for off in hots[b]..steps[b].len() {
                choose(b, off, &mut cold);
            }
        }
    }
    chosen
}

/// Plan each block of `region`, whose residuals are `steps`, the region entered with a window
/// holding in each register the value `entered` names, with the slots of `entering` dirty, and the
/// hot path it is planned with. A coloring that spills values colors again with their slots
/// stored where they leave registers. See Note [Window planning].
pub fn plan(region: &Region, traces: &[Vec<usize>], entering: &Slots, steps: &[Vec<Step>], entered: [Option<usize>; WINDOW]) -> (Vec<BlockPlan>, HotPath) {
    let mut spilled: HashSet<u32, FxBuildHasher> = HashSet::default();
    let mut gaps: HashSet<(u32, usize, usize), FxBuildHasher> = HashSet::default();
    let mut copies: HashSet<(u32, usize, usize), FxBuildHasher> = HashSet::default();
    let mut numbers = None;
    loop {
        let mut spills: Vec<u32> = spilled.iter().copied().collect();
        spills.sort_unstable();
        let hot = region.hot_path(traces, entering, &spills);
        let numbers = numbers.get_or_insert_with(|| hot.numbers.clone());
        assert_eq!(*numbers, hot.numbers, "spills renumbered the region");
        if let Some(plans) = color(region, traces, &hot, steps, entered, &mut spilled, &mut gaps, &mut copies) {
            return (plans, hot);
        }
    }
}

/// Color `region`'s values along `hot`, those of `spilled`, the gaps of `gaps` and the copies of
/// `copies` spilled already: the plans, or none if the coloring spills more, which it adds to them.
fn color(
    region: &Region,
    traces: &[Vec<usize>],
    hot: &HotPath,
    steps: &[Vec<Step>],
    entered: [Option<usize>; WINDOW],
    spilled: &mut HashSet<u32, FxBuildHasher>,
    gaps: &mut HashSet<(u32, usize, usize), FxBuildHasher>,
    copies: &mut HashSet<(u32, usize, usize), FxBuildHasher>,
) -> Option<Vec<BlockPlan>> {
    let n = region.blocks.len();
    // Each block's trace and place in it, and how many of its residuals are on its trace's line,
    // up to its jump into the next block of its trace: the rest are its cold path's.
    let mut places = vec![(0, 0); n];
    for (t, trace) in traces.iter().enumerate() {
        for (k, &b) in trace.iter().enumerate() {
            places[b] = (t, k);
        }
    }
    let hots: Vec<usize> = (0..n)
        .map(|b| {
            let firsts = &region.blocks[b].firsts;
            let count = firsts.len() - 1;
            hot.ends[b].map_or(count, |end| firsts[..count].partition_point(|&first| first <= end))
        })
        .collect();
    let line = |b: usize, off: usize| if off < hots[b] { places[b].0 } else { traces.len() + b };
    let at = |b: usize, event: usize| At { numbers: &hot.numbers[b], event };
    let skips = runs(region, traces, &hots, hot, steps, entered);
    let skip = |b: usize, off: usize| skips[&(b, off)];
    let contains = |range: &Range, line: usize, place: (usize, usize)| range.line == line && range.from <= place && place <= range.to;
    // The operand of a window op that is its run alone, and its value, if that has a register, and,
    // if an output is tied to it, dies at the op, which overwrites its register.
    let alone_value = |b: usize, off: usize, spilled: &HashSet<u32, FxBuildHasher>| {
        let Step::Window(op, _) = &steps[b][off] else { return None };
        let i = alone(op)?;
        let firsts = &region.blocks[b].firsts;
        let event = if op.op.accesses()[i].writes() { firsts[off + 1] } else { firsts[off] };
        let value = at(b, event).value(op.slots()[i])?;
        let ranges = hot.ranges.get(&value)?;
        let tied = matches!(op.op, Op::Window(w) if !w.pins().tied.is_empty());
        let dies = ranges.iter().all(|range| range.line != line(b, off) || range.to <= (places[b].1, 2 * off));
        (!spilled.contains(&value) && (!tied || dies)).then_some((i, value))
    };

    let mut nodes: Vec<Node> = (0..WINDOW).map(Node::Register).collect();
    let mut ranges: Vec<SmallVec<[Range; 1]>> = vec![SmallVec::new(); WINDOW];
    let mut cost: Vec<Option<u64>> = vec![None; WINDOW];
    let mut values: Vec<u32> = hot.ranges.keys().copied().filter(|value| !spilled.contains(value)).collect();
    values.sort_unstable();
    for value in values {
        nodes.push(Node::Value(value));
        ranges.push(hot.ranges[&value].clone());
        cost.push(Some(hot.spill_weights.get(&value).copied().unwrap_or(0)));
    }
    // Each spilled value's points along each line where an op has it in a register: before an op
    // reading it, and after one writing it, as the place, the op's block and residual, the
    // operand, and whether it reads it.
    let mut points: HashMap<(u32, usize), Vec<((usize, usize), usize, usize, usize, bool)>, FxBuildHasher> = HashMap::default();
    for b in 0..n {
        let firsts = &region.blocks[b].firsts;
        for (off, step) in steps[b].iter().enumerate() {
            let op = match step {
                Step::Window(op, _) | Step::Move(op, _) | Step::Emitted(op) => op,
                Step::Other => continue,
            };
            for (i, (&slot, access)) in op.slots().iter().zip(op.op.accesses()).enumerate() {
                let reads = [(access.reads(), firsts[off], 2 * off, true), (access.writes(), firsts[off + 1], 2 * off + 1, false)];
                for (event, half, read) in reads.into_iter().filter_map(|(does, event, half, read)| does.then_some((event, half, read))) {
                    if let Some(value) = at(b, event).value(slot).filter(|value| spilled.contains(value)) {
                        points.entry((value, line(b, off))).or_default().push(((places[b].1, half), b, off, i, read));
                    }
                }
            }
        }
    }
    // Each gap: from the point before a read, by the gap's node, and the gap that starts after a
    // write, by the write's value, block and residual.
    let mut gap_before: HashMap<(u32, usize, usize), (usize, usize, usize, bool), FxBuildHasher> = HashMap::default();
    let mut gap_after: HashMap<(u32, usize, usize), (u32, usize, usize), FxBuildHasher> = HashMap::default();
    let mut keys: Vec<(u32, usize)> = points.keys().copied().collect();
    keys.sort_unstable();
    for (value, on) in keys {
        let list = points.get_mut(&(value, on)).expect("a line's points");
        list.sort_unstable();
        list.dedup_by_key(|&mut (place, b, off, _, read)| (place, b, off, read));
        for pair in list.windows(2) {
            let ((from, pb, poff, pi, pread), (to, qb, qoff, _, qread)) = (pair[0], pair[1]);
            let from = (from.0, from.1 | 1);
            if !qread || from > to || gaps.contains(&(value, qb, qoff)) {
                continue;
            }
            nodes.push(Node::Gap(value, qb, qoff));
            ranges.push(SmallVec::from_elem(Range { line: on, from, to }, 1));
            cost.push(Some(region.blocks[qb].weight));
            gap_before.insert((value, qb, qoff), (pb, poff, pi, pread));
            if !pread {
                gap_after.insert((value, pb, poff), (value, qb, qoff));
            }
        }
    }
    // Each value with a register, at each window op taking it in the accumulator, by line in
    // order, and the copy from each such op to the next.
    let mut takes: HashMap<(u32, usize), Vec<((usize, usize), usize, usize)>, FxBuildHasher> = HashMap::default();
    for b in 0..n {
        let firsts = &region.blocks[b].firsts;
        for (off, step) in steps[b].iter().enumerate() {
            let Step::Window(op, _) = step else { continue };
            let Op::Window(w) = op.op else { continue };
            for (i, &slot) in op.slots().iter().enumerate() {
                if !op.op.accesses()[i].reads() || !w.pins().accumulated.contains(&i) {
                    continue;
                }
                if let Some(value) = at(b, firsts[off]).value(slot).filter(|value| hot.ranges.contains_key(value) && !spilled.contains(value)) {
                    takes.entry((value, line(b, off))).or_default().push(((places[b].1, 2 * off), b, off));
                }
            }
        }
    }
    let mut keys: Vec<(u32, usize)> = takes.keys().copied().collect();
    keys.sort_unstable();
    let mut copied: Vec<usize> = Vec::new();
    for (value, on) in keys {
        let list = takes.get_mut(&(value, on)).expect("a line's takes");
        list.sort_unstable();
        list.dedup();
        for pair in list.windows(2) {
            let ((from, _, _), (to, qb, qoff)) = (pair[0], pair[1]);
            if copies.contains(&(value, qb, qoff)) {
                continue;
            }
            let from = (from.0, from.1 + 1);
            copied.push(nodes.len());
            nodes.push(Node::Copy(value, qb, qoff));
            ranges.push(SmallVec::from_elem(Range { line: on, from, to }, 1));
            cost.push(Some(region.blocks[qb].weight / 4));
        }
    }
    for b in 0..n {
        let firsts = &region.blocks[b].firsts;
        for (off, step) in steps[b].iter().enumerate() {
            let Step::Emitted(op) = step else { continue };
            for (&slot, access) in op.slots().iter().zip(op.op.accesses()) {
                let (event, half) = if access.writes() { (firsts[off + 1], 2 * off + 1) } else { (firsts[off], 2 * off) };
                let Some(value) = at(b, event).value(slot) else { continue };
                // A gap ending at the read, or starting at the write, has the value in a register.
                let gapped = if access.writes() { gap_after.contains_key(&(value, b, off)) } else { gap_before.contains_key(&(value, b, off)) };
                if spilled.contains(&value) && !gapped && !nodes.contains(&Node::At(b, off, value)) {
                    let place = (places[b].1, half);
                    nodes.push(Node::At(b, off, value));
                    ranges.push(SmallVec::from_elem(Range { line: line(b, off), from: place, to: place }, 1));
                    cost.push(None);
                }
            }
        }
    }
    let id: HashMap<Node, usize, FxBuildHasher> = nodes.iter().enumerate().map(|(i, &node)| (node, i)).collect();
    let mut graph = Graph::new(WINDOW, cost);
    // A copy is only of use in the accumulator.
    for &copy in &copied {
        for reg in 0..ACCUMULATOR {
            graph.add_edge(copy, reg);
        }
    }
    // Each line's ranges, by node.
    let mut lines: HashMap<usize, Vec<(usize, Range)>, FxBuildHasher> = HashMap::default();
    for (node, of) in ranges.iter().enumerate() {
        for &range in of {
            lines.entry(range.line).or_default().push((node, range));
        }
    }
    // A value's copy in the accumulator holds the value, so it doesn't interfere with it.
    let copy_of = |u: usize, v: usize| matches!((nodes[u], nodes[v]), (Node::Copy(x, ..), Node::Value(y)) | (Node::Value(x), Node::Copy(y, ..)) if x == y);
    for on in lines.values() {
        for (i, &(u, a)) in on.iter().enumerate() {
            for &(v, b) in &on[..i] {
                if u != v && a.overlaps(b) && !copy_of(u, v) {
                    graph.add_edge(u, v);
                }
            }
        }
    }
    // A window op's run overwrites its registers, and its operands move to and from them.
    let mut moves: Vec<(u64, usize, usize)> = Vec::new();
    for b in 0..n {
        let firsts = &region.blocks[b].firsts;
        let weight = region.blocks[b].weight;
        for (off, step) in steps[b].iter().enumerate() {
            let (op, skips) = match step {
                Step::Window(op, skips) => (op, skips),
                Step::Move(op, skips) if at(b, firsts[off]).value(op.slots()[0]).is_some_and(|value| spilled.contains(&value)) => (op, skips),
                _ => continue,
            };
            let free = alone_value(b, off, spilled);
            if let Some((_, value)) = free {
                for reg in (0..WINDOW).filter(|reg| !skips.contains(reg)) {
                    graph.add_edge(id[&Node::Value(value)], reg);
                }
            }
            let pins = match op.op {
                Op::Window(w) => w.pins(),
                Op::Emitted(_) => crate::window::Pins::NONE,
            };
            // A free op's run operand, and the outputs tied to it, are wherever the coloring puts
            // the operand's value.
            let fixed = |i: usize| free.is_none_or(|(alone, _)| alone != i && !pins.tied.contains(&i));
            let regs = op.run(skip(b, off));
            let (slots, accesses) = (op.slots(), op.op.accesses());
            let input = |i: usize| at(b, firsts[off]).value(slots[i]);
            let (here, place) = (line(b, off), places[b].1);
            for &(node, range) in lines.get(&here).into_iter().flatten() {
                if !range.across(here, place, off) {
                    continue;
                }
                for i in (0..slots.len()).filter(|&i| fixed(i)) {
                    let written = (0..slots.len()).any(|j| fixed(j) && regs[j] == regs[i] && accesses[j].writes());
                    let kept = !written && nodes[node] == Node::Value(input(i).unwrap_or(u32::MAX));
                    if !kept {
                        graph.add_edge(node, regs[i]);
                    }
                }
            }
            for (i, (&slot, access)) in slots.iter().zip(accesses).enumerate() {
                let value = if access.writes() { at(b, firsts[off + 1]).value(slot) } else { input(i) };
                let Some(&node) = value.and_then(|value| id.get(&Node::Value(value))) else { continue };
                match free {
                    Some((_, alone)) if pins.tied.contains(&i) => moves.push((weight, node, id[&Node::Value(alone)])),
                    _ if fixed(i) => moves.push((weight, node, regs[i])),
                    _ => {}
                }
            }
        }
    }
    for (reg, slot) in entered.iter().enumerate() {
        if let Some(&node) = slot.and_then(|slot| at(0, 0).value(slot)).and_then(|value| id.get(&Node::Value(value))) {
            moves.push((region.blocks[0].weight, node, reg));
        }
    }
    // A gap is the copy of its value in the register the op before it has it in, and is copied into
    // the register its reading op takes it in.
    for (&(value, qb, qoff), &(pb, poff, pi, pread)) in &gap_before {
        let gap = id[&Node::Gap(value, qb, qoff)];
        let weight = region.blocks[qb].weight;
        let register = |b: usize, off: usize, i: usize| match &steps[b][off] {
            Step::Window(op, _) | Step::Move(op, _) => Some(op.run(skip(b, off))[i]),
            _ => None,
        };
        let before = register(pb, poff, pi)
            .or_else(|| id.get(&Node::At(pb, poff, value)).copied())
            .or_else(|| pread.then(|| id.get(&Node::Gap(value, pb, poff)).copied()).flatten());
        if let Some(before) = before {
            moves.push((weight, gap, before));
        }
        let reads = match &steps[qb][qoff] {
            Step::Window(op, _) | Step::Move(op, _) => op.slots().iter().enumerate().find(|&(i, &slot)| op.op.accesses()[i].reads() && at(qb, region.blocks[qb].firsts[qoff]).value(slot) == Some(value)).map(|(i, _)| i),
            _ => None,
        };
        if let Some(reg) = reads.and_then(|i| register(qb, qoff, i)) {
            moves.push((weight, gap, reg));
        }
    }
    for &(from, to, weight) in &hot.pairs {
        if let (Some(&u), Some(&v)) = (id.get(&Node::Value(from)), id.get(&Node::Value(to))) {
            moves.push((weight, u, v));
        }
    }
    moves.sort_by_key(|&(weight, _, _)| std::cmp::Reverse(weight));
    for (_, u, v) in moves {
        graph.add_move(u, v);
    }
    let coloring = graph.color();
    let mut again = false;
    for &node in &coloring.spilled {
        match nodes[node] {
            Node::Value(value) => {
                spilled.insert(value);
                again = true;
            }
            Node::Gap(value, b, off) => {
                gaps.insert((value, b, off));
                again = true;
            }
            Node::Copy(value, b, off) => {
                copies.insert((value, b, off));
                again = true;
            }
            node => panic!("{node:?}, at an op, with no register"),
        }
    }
    if again {
        return None;
    }
    // The register of each value live at `place` on `line`, and of each value just at the
    // emitted op `at`.
    let window = |line: usize, place: (usize, usize), op: Option<(usize, usize)>| {
        let mut placement: Placement = [None; WINDOW];
        for (node, &kind) in nodes.iter().enumerate() {
            let value = match kind {
                Node::Value(value) | Node::Gap(value, ..) | Node::Copy(value, ..) if ranges[node].iter().any(|range| contains(range, line, place)) => value,
                Node::At(b, off, value) if Some((b, off)) == op && ranges[node][0].from == place => value,
                _ => continue,
            };
            let reg = coloring.colors[node].expect("a value with a register");
            assert!(placement[reg].is_none_or(|held| held == value), "two values live at once in register {reg}");
            placement[reg] = Some(value);
        }
        placement
    };
    let plans = (0..n)
        .map(|b| {
            let (t, k) = places[b];
            let firsts = &region.blocks[b].firsts;
            let placed = steps[b]
                .iter()
                .enumerate()
                .map(|(off, step)| {
                    let before = window(line(b, off), (k, 2 * off), Some((b, off)));
                    match step {
                        Step::Window(..) => {
                            let skip = alone_value(b, off, spilled).map_or(skip(b, off), |(_, value)| coloring.colors[id[&Node::Value(value)]].expect("a value with a register"));
                            Some((skip as u8, before))
                        }
                        Step::Move(op, _) => match at(b, firsts[off]).value(op.slots()[0]) {
                            Some(value) if spilled.contains(&value) => Some((skip(b, off) as u8, before)),
                            _ => Some((RENAME as u8, before)),
                        },
                        Step::Emitted(op) => {
                            let out = op.slots().iter().zip(op.op.accesses()).find(|(_, access)| access.writes()).map_or(0, |(&slot, _)| {
                                let value = at(b, firsts[off + 1]).value(slot).expect("an output the value numbering names");
                                let gap = gap_after.get(&(value, b, off)).and_then(|&(value, b, off)| id.get(&Node::Gap(value, b, off)));
                                let node = id.get(&Node::Value(value)).or(gap).or_else(|| id.get(&Node::At(b, off, value))).expect("an output with a register");
                                coloring.colors[*node].expect("an output with a register")
                            });
                            Some((out as u8, before))
                        }
                        Step::Other => None,
                    }
                })
                .collect();
            let entry = window(t, (k, 0), None);
            BlockPlan {
                entry,
                unboxed: (0..WINDOW).filter(|&reg| entry[reg].is_some_and(|value| hot.unboxed.contains(&value))).collect(),
                dirty: hot.stale[b],
                observed: hot.observed[b],
                kills: hot.kills[b].clone(),
                placed,
                numbers: hot.numbers[b].clone(),
                firsts: firsts.clone(),
            }
        })
        .collect();
    Some(plans)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;
    use crate::emitted::Emitted;
    use crate::trace::Event;
    use crate::lboxed::LBoxed;
    use crate::trace::tests::Rng;
    use crate::trace::{Block, Policy};
    use crate::window::{windowed, Access, Window};
    use crate::window_alloc::tests::Machine;
    use crate::window_alloc::{Emit, Loc, WindowAlloc};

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
    windowed!(Index, [], [], |owner, state, base| (t, acc k, acc out d) {
        *d = LBoxed::from_number(crate::unchecked_unwrap(t.as_number()) + crate::unchecked_unwrap(k.as_number()));
    });
    windowed!(Store, [], [], |owner, state, base| (t, k, acc v) {
        core::hint::black_box((t, k, v));
    });
    windowed!(Neg, [], [], |owner, state, base| (a, tied out d) {
        *d = LBoxed::from_number(-crate::unchecked_unwrap(a.as_number()));
    });

    /// A test emitted op, of a window op's operands and accesses.
    #[derive(Debug)]
    struct TestEmitted(Box<dyn Window>, BitSet);

    impl Emitted for TestEmitted {
        fn name(&self) -> &'static str { self.0.name() }
        fn label(&self) -> String { self.0.name().into() }
        fn operands(&self) -> &[usize] { self.0.operands() }
        fn accesses(&self) -> &'static [Access] { self.0.accesses() }
        fn doubles(&self) -> BitSet { self.1.clone() }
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
        /// An exit to the interpreter, which a path may take.
        Exit,
        /// A jump to blocks of the region.
        Jump(Vec<usize>),
    }

    fn bin(a: usize, b: usize, d: usize) -> Residual { Residual::Op(Box::new(Bin::new(&[a, b, d]))) }
    fn get(a: usize, d: usize) -> Residual { Residual::Op(Box::new(Get::new(&[a, d]))) }
    fn out(d: usize) -> Residual { Residual::Op(Box::new(Out::new(&[d]))) }
    fn test(a: usize) -> Residual { Residual::Op(Box::new(Test::new(&[a]))) }
    fn copy(a: usize, d: usize) -> Residual { Residual::Op(Box::new(Move::new(&[a, d]))) }
    /// The `SKIP`s `w` can run at, as there are stencils at every one.
    fn skips(w: &dyn Window) -> SmallVec<[usize; WINDOW]> {
        (0..WINDOW).filter(|&skip| w.pins().fits(w.arity(), skip)).collect()
    }
    fn index(t: usize, k: usize, d: usize) -> Residual { Residual::Op(Box::new(Index::new(&[t, k, d]))) }
    fn store(t: usize, k: usize, v: usize) -> Residual { Residual::Op(Box::new(Store::new(&[t, k, v]))) }
    fn neg(a: usize, d: usize) -> Residual { Residual::Op(Box::new(Neg::new(&[a, d]))) }
    fn emitted(a: usize, b: usize, d: usize) -> Residual { Residual::Emitted(Box::new(TestEmitted(Box::new(Bin::new(&[a, b, d])), BitSet::default()))) }
    /// An emitted op taking and giving its operands unboxed.
    fn double(a: usize, b: usize, d: usize) -> Residual { Residual::Emitted(Box::new(TestEmitted(Box::new(Bin::new(&[a, b, d])), (0..3).collect()))) }

    /// The region of `blocks`, entered at the first, each edge weighing as `weights` says and else
    /// 1, each block's slots of a class of `classes` one value at its start, with each block's
    /// residuals as planning sees them.
    fn region<'a>(blocks: &'a [Vec<Residual>], weights: &[((usize, usize), u64)], classes: &[Vec<Option<u32>>]) -> (Region, Vec<Vec<Step<'a>>>) {
        let weight = |from: usize, to: usize| weights.iter().find(|&&(edge, _)| edge == (from, to)).map_or(1, |&(_, w)| w);
        let mut ins = vec![0; blocks.len()];
        let mut built = Vec::new();
        for (b, residuals) in blocks.iter().enumerate() {
            let (mut events, mut copies, mut firsts, mut edges) = (Vec::new(), Vec::new(), Vec::new(), SmallVec::new());
            let (mut unboxed, mut either) = (Vec::new(), Vec::new());
            for res in residuals {
                firsts.push(events.len());
                // The op's events, the copy's slots if it copies, and each operand's form.
                let (operands, accesses, doubles, copied) = match res {
                    Residual::Op(w) => (w.operands(), w.accesses(), w.doubles(), w.copies().then(|| w.operands()[0])),
                    Residual::Emitted(e) => (e.operands(), e.accesses(), e.doubles(), None),
                    _ => (&[][..], &[][..], BitSet::default(), None),
                };
                let operands = operands.iter().zip(accesses).enumerate();
                let mut form = |i: usize, at: usize| match () {
                    _ if copied.is_some() => either.push(at),
                    _ if doubles.contains(i) => unboxed.push(at),
                    _ => {}
                };
                for (i, (&slot, _)) in operands.clone().filter(|(_, (_, a))| a.reads()) {
                    form(i, events.len());
                    events.push(Event::Read(slot));
                }
                for (i, (&slot, _)) in operands.filter(|(_, (_, a))| a.writes()) {
                    if let Some(from) = copied {
                        copies.push((events.len(), from, slot));
                    }
                    form(i, events.len());
                    events.push(Event::Write(slot));
                }
                match res {
                    Residual::Op(_) | Residual::Emitted(_) => {}
                    &Residual::Guard(slot) => events.push(Event::Read(slot)),
                    Residual::Flush => events.push(Event::Flush),
                    Residual::Exit => events.push(Event::Leave),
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
            built.push(Block { events, weights: edges, id: b, ran: true, copies, firsts, classes, unboxed, either, ..Block::default() });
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
                        Residual::Op(w) if w.copies() => Step::Move(Framed::new(&**w, 0), skips(&**w)),
                        Residual::Op(w) => Step::Window(Framed::new(&**w, 0), skips(&**w)),
                        Residual::Emitted(e) => Step::Emitted(Framed::emitted(&**e, 0)),
                        _ => Step::Other,
                    })
                    .collect()
            })
            .collect();
        (Region::new(built), steps)
    }

    /// What a region's code moves in its window: by edge, what its jump's transfer to its target's
    /// entry window emits, and what the transfer into its entry from the window it is entered with
    /// does.
    struct Moved {
        edges: Vec<((usize, usize), SmallVec<[Emit; 16]>)>,
        entered: SmallVec<[Emit; 16]>,
    }

    /// What a block's code does to its window, residual by residual.
    enum Action<'a> {
        /// Moves and an op on registers, a copy's source and output slots if it renames.
        Op(SmallVec<[Emit; 16]>, Op<'a>, SmallVec<[usize; WINDOW]>, Option<(usize, usize)>),
        /// A flush's stores, after which the stack is read and the path goes on.
        Flush(SmallVec<[Emit; WINDOW]>),
        /// An exit's stores, after which the stack is read if the path takes it.
        Exit(SmallVec<[Emit; WINDOW]>),
        /// Each target, and the transfer into it.
        Jump(Vec<(usize, SmallVec<[Emit; 16]>)>),
    }

    /// Plan `blocks`, as `region` builds them, entered with a window holding in each register of
    /// `entered` its slot, dirty or not, and generate their code's window moves as code generation
    /// does, which checks each op's plan and that no dirty value is dropped without a store, that
    /// each plan has one register to a value, that each window op runs at a `SKIP` it has a stencil
    /// at, and that edges between consecutive blocks of a trace keep the window. Then, if no
    /// classes are given, run the code along random paths from the entry, checking that each op reads its inputs' current values,
    /// each store writes its slot's current value, and the stack holds every slot's current value
    /// wherever it is read.
    fn planned(blocks: &[Vec<Residual>], weights: &[((usize, usize), u64)], classes: &[Vec<Option<u32>>], entered: &[(usize, usize, bool)]) -> Moved {
        let (region, steps) = region(blocks, weights, classes);
        let traces = region.traces(Policy::Unidirectional);
        let mut regs = [None; WINDOW];
        let mut dirty = Slots::default();
        for &(reg, slot, written) in entered {
            regs[reg] = Some(slot);
            if written {
                dirty.insert(slot);
            }
        }
        let (plans, hot) = plan(&region, &traces, &dirty, &steps, regs);
        // The window is of code elsewhere, whose numbering names each of its slots a value of its own.
        let numbers: Vec<Number> = regs.iter().flatten().map(|&slot| Number { slot, start: 0, last: 0, value: slot as u32 }).collect();
        let start = At { numbers: &numbers, event: 0 };
        let window = Cache::entry(regs.map(|slot| slot.map(|slot| slot as u32)), &BitSet::default(), &dirty, &Slots::every(), start);
        let entered = window.transfer(&plans[0].entry_window());
        // One register to a value, but for its copy in the accumulator.
        let one_each = |placement: &Placement| {
            let values: Vec<u32> = placement[..ACCUMULATOR].iter().flatten().copied().collect();
            values.iter().enumerate().all(|(i, value)| !values[..i].contains(value))
        };
        let mut edges = Vec::new();
        let mut actions: Vec<Vec<Action>> = Vec::new();
        for (b, plan) in plans.iter().enumerate() {
            assert!(one_each(&plan.entry), "block {b}'s entry window has a value in two registers");
            let mut alloc = WindowAlloc::entering(plan.entry_window(), &plan.numbers, &plan.firsts);
            let mut code = Vec::new();
            for (off, res) in blocks[b].iter().enumerate() {
                alloc.at(off);
                alloc.forget(&plan.kills[off]);
                if let Some((_, want)) = plan.placed[off] {
                    assert!(one_each(&want), "block {b}'s placement {off} has a value in two registers");
                }
                match (&steps[b][off], res) {
                    (Step::Window(op, skips) | Step::Move(op, skips), _) => {
                        let (skip, want) = plan.placed[off].expect("a placed window op");
                        assert!(skip as usize >= RENAME || skips.contains(&(skip as usize)), "block {b}'s op {off} at {skip}, which it has no stencil at");
                        let copied = matches!(steps[b][off], Step::Move(..)).then(|| (op.slots()[0], op.slots()[1]));
                        code.push(Action::Op(alloc.planned(op, skip, &want), op.op, op.run(skip as usize), copied));
                    }
                    (Step::Emitted(op), _) => {
                        let (out, want) = plan.placed[off].expect("a placed emitted op");
                        let (regs, emits) = alloc.planned_emitted(op, out, &want);
                        code.push(Action::Op(emits, op.op, regs, None));
                    }
                    (_, Residual::Flush) => code.push(Action::Flush(alloc.flush())),
                    (_, Residual::Exit) => code.push(Action::Exit(alloc.cache().stores())),
                    (_, Residual::Jump(targets)) => {
                        let mut jumps = Vec::new();
                        for &to in targets {
                            let emits = alloc.cache().transfer(&plans[to].entry_window());
                            if follows(&traces, b, to) {
                                straight(&alloc, b, to, &emits);
                            }
                            edges.push(((b, to), emits.clone()));
                            jumps.push((to, emits));
                        }
                        code.push(Action::Jump(jumps));
                    }
                    _ => {}
                }
            }
            actions.push(code);
        }
        let slots = blocks.iter().flatten().filter_map(|res| match res {
            Residual::Op(w) => Some(w.operands()),
            Residual::Emitted(e) => Some(e.operands()),
            _ => None,
        });
        let slots: Vec<usize> = (0..=slots.flatten().copied().chain(regs.iter().flatten().copied()).max().unwrap_or(0)).collect();
        // Classes say slots are equal, which a random region's paths needn't make them, so only a
        // region with none runs.
        let mut rng = Rng(0x9e3779b97f4a7c15);
        let runs = if classes.iter().flatten().all(Option::is_none) { 8 } else { 0 };
        for _ in 0..runs {
            let mut machine = Machine::default();
            for slot in dirty.iter() {
                let value = machine.fresh();
                machine.current.insert(slot, value);
            }
            machine.holding(&window);
            walk(&mut machine, &entered, &actions, &plans, &slots, &mut rng);
        }
        Moved { edges, entered }
    }

    /// Run `actions` from the entry, `entered` moving the window into it, along a random path of up
    /// to 64 blocks. See `planned`.
    fn walk(machine: &mut Machine, entered: &[Emit], actions: &[Vec<Action>], plans: &[BlockPlan], slots: &[usize], rng: &mut Rng) {
        let current = |machine: &Machine, what: &str| {
            for &slot in slots {
                assert_eq!(Machine::version(&machine.memory, slot), Machine::version(&machine.current, slot), "{what}: slot {slot} on the stack");
            }
        };
        for &emit in entered {
            machine.exec(emit, None, &[]);
        }
        let mut b = 0;
        for _ in 0..64 {
            machine.check(&plans[b].entry_window(), &format!("entering block {b}"));
            let mut next = None;
            for (off, action) in actions[b].iter().enumerate() {
                match action {
                    // A copy's output is its input's value, whether it runs or renames.
                    Action::Op(emits, op, regs, Some((from, to))) => {
                        let value = Machine::version(&machine.current, *from);
                        for &emit in emits {
                            if let Emit::Op { .. } = emit {
                                assert_eq!(*machine.half(Loc { reg: regs[0], unboxed: false }), Some(value), "block {b}'s copy {off}");
                                *machine.half(Loc { reg: regs[1], unboxed: false }) = Some(value);
                            } else {
                                machine.exec(emit, Some(*op), regs);
                            }
                        }
                        machine.current.insert(*to, value);
                    }
                    Action::Op(emits, op, regs, None) => {
                        for &emit in emits {
                            machine.exec(emit, Some(*op), regs);
                        }
                    }
                    Action::Flush(stores) => {
                        for &emit in stores {
                            machine.exec(emit, None, &[]);
                        }
                        current(machine, &format!("block {b}'s flush {off}"));
                    }
                    Action::Exit(stores) => {
                        let mut exited = machine.clone();
                        for &emit in stores {
                            exited.exec(emit, None, &[]);
                        }
                        current(&exited, &format!("block {b}'s exit {off}"));
                    }
                    Action::Jump(jumps) if !jumps.is_empty() => {
                        let (to, emits) = &jumps[rng.below(jumps.len())];
                        for &emit in emits {
                            machine.exec(emit, None, &[]);
                        }
                        next = Some(*to);
                    }
                    Action::Jump(_) => {}
                }
                if next.is_some() {
                    break;
                }
            }
            let Some(to) = next else { return };
            b = to;
        }
    }

    /// Whether `to` follows `from` in a trace.
    fn follows(traces: &[Vec<usize>], from: usize, to: usize) -> bool {
        traces.iter().any(|trace| trace.windows(2).any(|pair| pair == [from, to]))
    }

    /// An edge between consecutive blocks of a trace enters the next with the values the jump has,
    /// in the same registers: it loads no slot the window `at` the jump holds, and stores none it
    /// loads. It may load a value first needed there, move a window op's output from its run to
    /// its register, and store a dirty value the plan let go.
    fn straight(at: &WindowAlloc, from: usize, to: usize, emits: &[Emit]) {
        for emit in emits {
            if let &Emit::Load { slot, .. } = emit {
                assert!(at.register_of(slot).is_none(), "{from} -> {to} in a trace loads {slot}, which the window holds: {emits:?}");
                assert!(!emits.iter().any(|emit| matches!(emit, &Emit::Store { slot: s, .. } if s == slot)), "{from} -> {to} in a trace stores and loads {slot}: {emits:?}");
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
        let edges = planned(&blocks, &[((1, 2), 100), ((2, 1), 99), ((2, 3), 1)], &[], &[]).edges;
        assert_eq!(edge(&edges, 2, 1), &[], "the back edge");
    }

    /// A region entered from a window holding its loop's values where the loop's ops can run on
    /// them, dirty, is entered with no code: a thunk linked into it only jumps.
    #[test]
    fn a_linked_window_enters_with_no_code() {
        // 0 heads the loop, adding 0 and 1 into 2; 1 tests 2 and goes back round to 0, else out.
        let blocks = vec![vec![bin(0, 1, 2), Residual::Jump(vec![1])], vec![test(2), Residual::Jump(vec![0, 2])], vec![]];
        let moved = planned(&blocks, &[((0, 1), 100), ((1, 0), 99), ((1, 2), 1)], &[], &[(3, 0, true), (4, 1, true), (5, 2, false)]);
        assert_eq!(moved.entered.as_slice(), &[], "the entry");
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
        let edges = planned(&blocks, &[((1, 2), 100), ((2, 1), 99), ((2, 3), 1)], &[], &[]).edges;
        assert_eq!(edge(&edges, 2, 1), &[], "the back edge");
    }

    /// Random regions of up to 7 blocks over 6 slots, with window ops, emitted ops, copies, guards
    /// and flushes, every block reachable from the first, slots its context knows equal at a
    /// block's start, and entered with some slots in registers, dirty or not: code generation runs
    /// each plan, every plan has one register to a value, and edges between consecutive blocks of a
    /// trace enter the next with the window the jump has.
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
                        residuals.push(match rng.below(12) {
                            0 => bin(x, y, z),
                            1 => get(x, y),
                            2 => out(x),
                            3 => test(x),
                            4 => copy(x, y),
                            5 => emitted(x, y, z),
                            6 => index(x, y, z),
                            7 => store(x, y, z),
                            8 => double(x, y, z),
                            10 => neg(x, y),
                            9 if rng.below(3) == 0 => Residual::Flush,
                            _ => Residual::Guard(x),
                        });
                    }
                    if rng.below(4) == 0 || targets[b].is_empty() {
                        residuals.push(Residual::Exit);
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
            let classed = rng.below(2) == 0;
            let classes: Vec<Vec<Option<u32>>> = (0..n).map(|_| (0..6).map(|_| (classed && rng.below(3) == 0).then(|| rng.below(2) as u32)).collect()).collect();
            // Slots of one class are one value, which one register holds.
            let mut entered: Vec<(usize, usize, bool)> = Vec::new();
            for slot in 0..6 {
                let class = classes[0][slot];
                let same = |&(_, other, _): &(usize, usize, bool)| other == slot || class.is_some() && classes[0][other] == class;
                let reg = rng.below(WINDOW);
                if rng.below(2) == 0 && !entered.iter().any(same) && !entered.iter().any(|&(other, _, _)| other == reg) {
                    entered.push((reg, slot, rng.below(2) == 0));
                }
            }
            planned(&blocks, &weights, &classes, &entered);
        }
    }
}
