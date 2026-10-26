//! Traces over a compiled region, and the liveness of stack slots across it,
//! for the window allocator. See Note [Trace register allocation].

use std::cell::Cell;
use std::collections::BinaryHeap;
use std::rc::Rc;

use smallvec::SmallVec;

// Note [Trace register allocation]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// The window allocator follows trace register allocation (Eisl, "Trace Register
// Allocation", 2018; docs/trace-register-allocation.md). A compiled region's
// blocks are partitioned into traces: sequences of blocks where each is a
// successor of the one before it, joined by forward edges (not retreating edges
// of the region's depth-first walk from its entry). Building the partition is a
// policy (`Policy`); allocation is correct for any partition. Each trace is then
// planned by one forward pass (Note [Trace allocation]), with the slot liveness
// computed here, and every edge other than one between consecutive blocks of a
// trace is resolved at its jump.
//
// Liveness is of stack slots. A slot is live at a point if its value may be used
// later, from a register or from its stack home. A flush, an
// exit to the interpreter and an edge leaving the region may read any slot's
// stack home, so every slot is live before one. Whether a live value is kept in
// a register is the allocator's choice, by how far off its next use is.
// It is one backward pass over the region in postorder, then for each loop (a
// retreating edge whose target dominates its source) adding what is live into
// the loop's header to every block of the loop. Slots aren't SSA values, so a
// slot redefined inside a loop is marked live across all of it. That
// over-approximates, and costs only register pressure, since every slot has its
// stack home. A region with a retreating edge whose target doesn't
// dominate its source is irreducible; every block of it gets every slot the
// region uses.

/// What a block does with stack slots and control flow, in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    /// A window read of the slot.
    Read(usize),
    /// A window write of the slot.
    Write(usize),
    /// A residual that clobbers the window or reads the stack.
    Flush,
    /// An exit to the interpreter, which reads the stack.
    Leave,
    /// An edge to the region's block with this index.
    Edge(usize),
    /// An edge leaving the region, to a block compiled already, which wants
    /// these slots in registers.
    Exit(Slots),
}

/// A block of a region. Its weight is how often it ran recently, and each of its edges into the
/// region has a weight of its own (Note [Most frequent edge]).
#[derive(Debug, Clone)]
pub struct Block {
    pub events: Vec<Event>,
    pub weight: u64,
    pub weights: SmallVec<[(usize, u64); 2]>,
    pub id: usize,
    pub ran: bool,
}

pub use crate::window::Slots;

/// A region's blocks, the entry at index 0, with the edges between them.
pub struct Region {
    pub blocks: Vec<Block>,
    succs: Vec<SmallVec<[usize; 2]>>,
    preds: Vec<SmallVec<[usize; 2]>>,
    /// Blocks in postorder of the depth-first walk from the entry.
    postorder: Vec<usize>,
    /// The retreating edges of that walk: to a block still on its stack.
    retreating: Vec<(usize, usize)>,
}

impl Region {
    /// The region of `blocks`, each reachable from the first.
    pub fn new(blocks: Vec<Block>) -> Region {
        let n = blocks.len();
        let mut succs: Vec<SmallVec<[usize; 2]>> = vec![SmallVec::new(); n];
        for (b, block) in blocks.iter().enumerate() {
            for event in &block.events {
                if let Event::Edge(target) = *event {
                    assert!(target < n, "an edge to a block of the region");
                    if !succs[b].contains(&target) {
                        succs[b].push(target);
                    }
                }
            }
        }
        let mut preds: Vec<SmallVec<[usize; 2]>> = vec![SmallVec::new(); n];
        for (b, targets) in succs.iter().enumerate() {
            for &target in targets {
                preds[target].push(b);
            }
        }
        // Depth-first walk: 0 unvisited, 1 on the stack, 2 finished.
        let mut state = vec![0u8; n];
        let mut postorder = Vec::with_capacity(n);
        let mut retreating = Vec::new();
        let mut stack = vec![(0, 0)];
        state[0] = 1;
        while let Some((b, next)) = stack.last_mut() {
            let b = *b;
            match succs[b].get(*next).copied() {
                Some(target) => {
                    *next += 1;
                    match state[target] {
                        0 => {
                            state[target] = 1;
                            stack.push((target, 0));
                        }
                        1 => retreating.push((b, target)),
                        _ => {}
                    }
                }
                None => {
                    state[b] = 2;
                    postorder.push(b);
                    stack.pop();
                }
            }
        }
        assert_eq!(postorder.len(), n, "every block reachable from the entry");
        Region { blocks, succs, preds, postorder, retreating }
    }

    pub fn succs(&self, b: usize) -> &[usize] {
        &self.succs[b]
    }

    pub fn postorder(&self) -> &[usize] {
        &self.postorder
    }

    /// The loops' headers: the blocks with more than one edge in, one of which ran recently from a
    /// block made no earlier, as tier-up finds a loop's back edge (Note [Edge counts]). A join into
    /// a version made earlier is one too.
    pub fn loop_headers(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.blocks.len()).filter(|&header| {
            // The entry is also entered from outside the region.
            let edges_in = self.preds[header].len() + usize::from(header == 0);
            edges_in > 1 && self.preds[header].iter().any(|&latch| self.blocks[header].id <= self.blocks[latch].id && self.edge(latch, header) > 0)
        })
    }

    pub fn is_retreating(&self, from: usize, to: usize) -> bool {
        self.retreating.contains(&(from, to))
    }

    /// Whether every path from the entry to `b` passes through `d`.
    fn dominates(&self, d: usize, b: usize) -> bool {
        if d == 0 || d == b {
            return true;
        }
        let mut seen = vec![false; self.blocks.len()];
        seen[d] = true;
        seen[0] = true;
        let mut work = vec![0];
        while let Some(x) = work.pop() {
            if x == b {
                return false;
            }
            for &s in &self.succs[x] {
                if !seen[s] {
                    seen[s] = true;
                    work.push(s);
                }
            }
        }
        true
    }

    /// The slots live into each block. See Note [Trace register allocation].
    pub fn liveness(&self) -> Vec<Slots> {
        let n = self.blocks.len();
        let mut live_in = vec![Slots::default(); n];
        for &b in &self.postorder {
            let computed = block_live_in(&self.blocks[b].events, |t| live_in[t]);
            live_in[b] = computed;
        }
        if self.retreating.iter().any(|&(s, h)| !self.dominates(h, s)) {
            let mut every = Slots::default();
            for block in &self.blocks {
                for event in &block.events {
                    match event {
                        Event::Read(slot) => every.insert(*slot),
                        Event::Flush | Event::Leave | Event::Exit(_) => every = Slots::every(),
                        Event::Write(_) | Event::Edge(_) => {}
                    }
                }
            }
            return vec![every; n];
        }
        for &(latch, header) in &self.retreating {
            let carried = live_in[header];
            for (b, _) in self.loop_blocks(latch, header).iter().enumerate().filter(|(_, inside)| **inside) {
                live_in[b].union(&carried);
            }
        }
        live_in
    }

    /// The loop of the retreating edge from `latch` to `header`, as whether
    /// each block is in it: the header, and every block reaching the latch
    /// without passing through the header.
    fn loop_blocks(&self, latch: usize, header: usize) -> Vec<bool> {
        let mut in_loop = vec![false; self.blocks.len()];
        in_loop[header] = true;
        let mut work = Vec::new();
        if !in_loop[latch] {
            in_loop[latch] = true;
            work.push(latch);
        }
        while let Some(b) = work.pop() {
            for &p in &self.preds[b] {
                if !in_loop[p] {
                    in_loop[p] = true;
                    work.push(p);
                }
            }
        }
        in_loop
    }
}

/// The slots live into a block with `events`, given what is live into its
/// successors.
pub fn block_live_in(events: &[Event], live_in: impl Fn(usize) -> Slots) -> Slots {
    let mut live = Slots::default();
    for event in events.iter().rev() {
        match event {
            Event::Read(slot) => live.insert(*slot),
            Event::Write(slot) => live.remove(*slot),
            Event::Edge(target) => live.union(&live_in(*target)),
            // Each may read any slot's stack home.
            Event::Flush | Event::Leave | Event::Exit(_) => live = Slots::every(),
        }
    }
    live
}

/// How a region is partitioned into traces. See docs/trace-register-allocation.md.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Policy {
    /// Every block its own trace, allocated in postorder.
    SingleBlock,
    /// Start at the entry, then at the most frequent block whose predecessors
    /// are all in traces, and append the most frequent successor while it
    /// isn't in a trace or across a retreating edge. See Note [Most frequent
    /// edge].
    Unidirectional,
    /// Start at the most frequent block not in a trace, prepend its most
    /// frequent predecessor (not across a retreating edge) while it isn't in a
    /// trace, then append as `Unidirectional`.
    Bidirectional,
}

impl Policy {
    /// The policy named by `LUNACY_TRACES` (`single`, `unidirectional` or
    /// `bidirectional`), unidirectional if unset. (The JIT also takes
    /// `streaming`, allocating without traces.)
    pub fn from_env() -> Policy {
        match std::env::var("LUNACY_TRACES").as_deref() {
            Ok("single") => Policy::SingleBlock,
            Ok("bidirectional") => Policy::Bidirectional,
            Ok("unidirectional") | Err(_) => Policy::Unidirectional,
            Ok(other) => panic!("LUNACY_TRACES: no trace policy {other:?}"),
        }
    }
}

// Note [Most frequent edge]
// ~~~~~~~~~~~~~~~~~~~~~~~~~
// The thesis grows a trace by the most frequent neighbour not yet in a trace,
// over CFGs with critical edges split. There, a loop end with an exit reaches
// the loop's header through a block of its own, which is compared with the
// exit, and the trace ends at it if the loop is the more frequent: the loop end
// ends the trace. The region's critical edges aren't split (each edge is
// resolved at its own jump), so comparing only neighbours not in a trace would
// drop the loop's edge, whose target is placed already, and carry the trace on
// into the exit however cold, planning the loop end's window for the exit.
// So every neighbour is compared, and the trace ends when the most frequent
// one can't extend it: already in a trace, across a retreating edge, or a
// loop's header. A header starts its own trace, so that what its loop keeps in
// the window is planned from the loop, not from the code entering it. An
// edge's frequency is how often it ran recently (Note [Edge counts]). Among
// equally frequent neighbours, one that can extend the trace comes first, then
// the lowest id.
//
// A block the interpreter never entered is a trace of its own. The region
// compiles it only so that the code reaching it has somewhere to bail out: it
// was specialized ahead of running, so a discovery thunk in it is unforced.
// Taken into a trace, it would have the trace planned through code that
// hasn't run, and its thunk is a hot exit if it turns out to be the way on.

// Note [Future use]
// ~~~~~~~~~~~~~~~~~
// A trace's future use is the slots it, or the hot code it goes on into, reads
// before writing them: the values worth keeping in the window at its start.
// Each block goes on into its trace's next block, and a trace's last block into
// its most frequent successor in the region, which may be in the middle of
// another trace. So the hot path is followed across traces, round a loop even
// when traces split it, where the sets settle at a fixpoint. Unlike liveness it
// follows one path, so it says what the hot path reads, not what any path may.
//
// A flush ends every future use, as nothing after it reads a register, and a
// block's code after its jump into the block it goes on into is the cold path,
// which it leaves out. So no edge into a trace that flushes before its first use
// is worth loading registers for, even the edge round a loop. An exit is a use
// only where a trace leaves the region: the slots the block it jumps to wants in
// registers.
//
// A value's future uses share one register hint, so that whichever trace is
// planned first chooses where the value is kept and the others keep it there.
// A slot's future use at a block's start is the same value as at the start of
// the block it goes on into when the block neither writes the slot nor flushes
// on the way, so a value carried round a loop, or into a join from several
// blocks, has one hint. A hint says where a value is worth keeping, not where
// it must be: other values may use the register, but are best kept out of it
// before the value's use.
//
// A value written on the hot path into a block, with no flush after the write,
// comes into the block dirty, and its hint says it is written. A loop's header
// can then keep such a value dirty in its entry window, rather than store it on
// every edge round the loop.

/// What a value the hot path carries is known by, shared by its future uses. See Note [Future
/// use].
#[derive(Default)]
pub struct Hint {
    /// The window register it is kept in.
    pub register: Cell<Option<usize>>,
    /// Whether a block the hot path reaches it from writes it, so that it comes in dirty.
    pub written: Cell<bool>,
}

/// A block's future use from its start.
#[derive(Clone, Default)]
pub struct FutureUse {
    pub slots: Slots,
    /// Each of `slots`, in order, with its value's hint.
    pub hints: Vec<(usize, Rc<Hint>)>,
}

impl FutureUse {
    pub fn hint(&self, slot: usize) -> Option<&Rc<Hint>> {
        self.hints.binary_search_by_key(&slot, |&(s, _)| s).ok().map(|at| &self.hints[at].1)
    }
}

impl Region {
    /// The weight of the edge from block `from` to block `to`: none if it has none.
    pub fn edge(&self, from: usize, to: usize) -> u64 {
        self.blocks[from].weights.iter().find(|&&(target, _)| target == to).map_or(0, |&(_, weight)| weight)
    }

    /// The region's traces, in the order they are allocated.
    pub fn traces(&self, policy: Policy) -> Vec<Vec<usize>> {
        let n = self.blocks.len();
        // The hottest block first, and among equally hot ones the lowest id.
        let hotter = |b: usize| (self.blocks[b].weight, std::cmp::Reverse(self.blocks[b].id), b);
        let mut placed = vec![false; n];
        let mut header = vec![false; n];
        self.loop_headers().for_each(|b| header[b] = true);
        let mut traces: Vec<Vec<usize>> = Vec::new();
        if policy == Policy::SingleBlock {
            return self.postorder.iter().map(|&b| vec![b]).collect();
        }
        // Every block, and those whose predecessors are all placed, hottest first; each is popped
        // past once placed.
        let mut every: BinaryHeap<_> = (0..n).map(hotter).collect();
        let mut ready = BinaryHeap::new();
        let mut unplaced_preds: Vec<usize> = self.preds.iter().map(|preds| preds.len()).collect();
        let hottest = |heap: &mut BinaryHeap<(u64, std::cmp::Reverse<usize>, usize)>, placed: &[bool]| {
            while heap.peek().is_some_and(|&(_, _, b)| placed[b]) {
                heap.pop();
            }
            heap.peek().map(|&(_, _, b)| b)
        };
        loop {
            if let Some(trace) = traces.last() {
                for &b in trace {
                    for &s in &self.succs[b] {
                        unplaced_preds[s] -= 1;
                        if unplaced_preds[s] == 0 && !placed[s] {
                            ready.push(hotter(s));
                        }
                    }
                }
            }
            let Some(fallback) = hottest(&mut every, &placed) else { break };
            let start = match policy {
                Policy::Unidirectional if traces.is_empty() => 0,
                Policy::Unidirectional => hottest(&mut ready, &placed).unwrap_or(fallback),
                _ => fallback,
            };
            placed[start] = true;
            let mut trace = std::collections::VecDeque::from([start]);
            if policy == Policy::Bidirectional {
                let prepends = |placed: &[bool], head: usize, p: usize| !placed[p] && !header[head] && self.blocks[p].ran && self.blocks[head].ran;
                let mut head = start;
                while let Some(p) = self.preds[head]
                    .iter()
                    .copied()
                    .filter(|&p| !self.is_retreating(p, head))
                    .min_by_key(|&p| (std::cmp::Reverse(self.edge(p, head)), !prepends(&placed, head, p), self.blocks[p].id))
                    .filter(|&p| prepends(&placed, head, p))
                {
                    placed[p] = true;
                    trace.push_front(p);
                    head = p;
                }
            }
            let mut last = start;
            let extends = |placed: &[bool], last: usize, s: usize| {
                !placed[s] && !header[s] && !self.is_retreating(last, s) && self.blocks[last].ran && self.blocks[s].ran
            };
            while let Some(s) = self.succs[last]
                .iter()
                .copied()
                .min_by_key(|&s| (std::cmp::Reverse(self.edge(last, s)), !extends(&placed, last, s), self.blocks[s].id))
                .filter(|&s| extends(&placed, last, s))
            {
                placed[s] = true;
                trace.push_back(s);
                last = s;
            }
            traces.push(trace.into());
        }
        traces
    }

    /// The block each block of `traces` goes on into: its trace's next block, or for a trace's last
    /// block its most frequent successor in the region, if it has one (Note [Most frequent edge]).
    pub fn continuations(&self, traces: &[Vec<usize>]) -> Vec<Option<usize>> {
        let mut next = vec![None; self.blocks.len()];
        for trace in traces {
            for pair in trace.windows(2) {
                next[pair[0]] = Some(pair[1]);
            }
            let last = *trace.last().expect("a trace has a block");
            next[last] = self.succs[last].iter().copied().min_by_key(|&s| (std::cmp::Reverse(self.edge(last, s)), self.blocks[s].id));
        }
        next
    }

    /// The future use of each block of `traces`, from it on. See Note [Future use].
    pub fn future_uses(&self, traces: &[Vec<usize>]) -> Vec<FutureUse> {
        let next = self.continuations(traces);
        let mut future: Vec<FutureUse> = (0..self.blocks.len()).map(|_| FutureUse::default()).collect();
        loop {
            let mut changed = false;
            for &b in traces.iter().rev().flat_map(|trace| trace.iter().rev()) {
                let computed = self.block_future_use(b, next[b], &future);
                changed |= computed.slots != future[b].slots;
                future[b] = computed;
            }
            if !changed {
                return future;
            }
        }
    }

    /// The future use of block `b`, going on into `next`, or leaving the region if none, given what
    /// `future` has for the blocks after it and for `b` so far.
    fn block_future_use(&self, b: usize, next: Option<usize>, future: &[FutureUse]) -> FutureUse {
        let events = &self.blocks[b].events;
        // The block goes on at its last jump into `next`; its code after that jump is the cold path.
        let on = next.and_then(|n| events.iter().rposition(|event| *event == Event::Edge(n)).map(|at| (n, at)));
        let (mut live, end) = on.map_or((FutureUse::default(), events.len()), |(n, at)| (future[n].clone(), at));
        // A slot the block goes on into keeps that block's hint. One the block adds is a value of
        // its own, until the scan reaches the block's start.
        let mut added = Slots::default();
        let mut uses = |live: &mut FutureUse, slot: usize| {
            if !live.slots.contains(slot) {
                live.slots.insert(slot);
                live.hints.push((slot, Rc::default()));
                added.insert(slot);
            }
        };
        for event in events[..end].iter().rev() {
            match event {
                Event::Read(slot) => uses(&mut live, *slot),
                // The value it kills goes on dirty into what follows.
                Event::Write(slot) => {
                    if let Some((_, hint)) = live.hints.iter().find(|&&(s, _)| s == *slot) {
                        hint.written.set(true);
                    }
                    live.slots.remove(*slot);
                    live.hints.retain(|&(s, _)| s != *slot);
                }
                Event::Flush => live = FutureUse::default(),
                Event::Exit(slots) if on.is_none() => slots.iter().for_each(|slot| uses(&mut live, slot)),
                Event::Exit(_) | Event::Leave | Event::Edge(_) => {}
            }
        }
        // A value the block adds that it starts with keeps the hint it had, so that the blocks
        // going on into this one keep sharing it.
        for (slot, hint) in &mut live.hints {
            if added.contains(*slot) && let Some(had) = future[b].hint(*slot) {
                *hint = had.clone();
            }
        }
        live.hints.sort_unstable_by_key(|&(slot, _)| slot);
        live
    }

    /// The indices of `traces` in the order they are planned: the hottest first, by their hottest
    /// block's weight, and among equally hot ones the one whose head the depth-first walk finished
    /// first.
    pub fn visiting_order<'a>(&self, traces: &'a [Vec<usize>]) -> impl Iterator<Item = usize> + 'a {
        let mut finished = vec![0; self.blocks.len()];
        for (at, &b) in self.postorder.iter().enumerate() {
            finished[b] = at;
        }
        let mut heap: BinaryHeap<_> = traces
            .iter()
            .enumerate()
            .map(|(t, trace)| {
                let weight = trace.iter().map(|&b| self.blocks[b].weight).max().expect("a trace has a block");
                (weight, std::cmp::Reverse(finished[trace[0]]), t)
            })
            .collect();
        std::iter::from_fn(move || heap.pop().map(|(_, _, t)| t))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A block reading, writing and jumping as `events` say, with hotness 0 unless `hot` says
    /// otherwise (lower is hotter), and its index as its id. A hotter block weighs more, and an
    /// edge weighs the sum of its two blocks. So a block's heaviest edge out goes to its hottest
    /// successor, and its heaviest edge in comes from its hottest predecessor.
    fn region(blocks: &[&[Event]], hot: &[(usize, usize)]) -> Region {
        let weight = |b: usize| 1000 - hot.iter().find(|(x, _)| *x == b).map_or(0, |&(_, h)| h) as u64;
        Region::new(
            blocks
                .iter()
                .enumerate()
                .map(|(b, events)| {
                    let weights = events.iter().filter_map(|event| match *event {
                        Event::Edge(target) => Some((target, weight(b) + weight(target))),
                        _ => None,
                    }).collect();
                    Block { events: events.to_vec(), weight: weight(b), weights, id: b, ran: true }
                })
                .collect(),
        )
    }

    use Event::{Edge as E, Flush as F, Read as R, Write as W};

    const POLICIES: [Policy; 3] = [Policy::SingleBlock, Policy::Unidirectional, Policy::Bidirectional];

    /// The invariants every policy upholds: the traces partition the region,
    /// and consecutive blocks of a trace are joined by a forward edge. The
    /// frequency-driven policies join each block to its most frequent successor
    /// (or, growing upwards, predecessor), and end a trace only where a more
    /// frequent neighbour than any that could extend it can't (Note [Most
    /// frequent edge]).
    fn check(region: &Region, policy: Policy) -> Vec<Vec<usize>> {
        let traces = region.traces(policy);
        let n = region.blocks.len();
        let mut trace_of = vec![usize::MAX; n];
        for (t, trace) in traces.iter().enumerate() {
            assert!(!trace.is_empty(), "{policy:?}: an empty trace");
            for &b in trace {
                assert_eq!(trace_of[b], usize::MAX, "{policy:?}: block {b} in two traces: {traces:?}");
                trace_of[b] = t;
            }
            for pair in trace.windows(2) {
                assert!(region.succs(pair[0]).contains(&pair[1]), "{policy:?}: {pair:?} isn't an edge: {traces:?}");
                assert!(!region.is_retreating(pair[0], pair[1]), "{policy:?}: {pair:?} retreats: {traces:?}");
            }
        }
        assert!(trace_of.iter().all(|&t| t != usize::MAX), "{policy:?}: a block in no trace: {traces:?}");
        let headers: Vec<usize> = region.loop_headers().collect();
        let header = |b: usize| headers.contains(&b);
        for trace in &traces {
            assert!(trace[1..].iter().all(|&b| !header(b)), "{policy:?}: a loop header inside a trace: {traces:?}");
        }
        match policy {
            Policy::SingleBlock => {
                assert!(traces.iter().all(|trace| trace.len() == 1));
                assert_eq!(traces.iter().map(|trace| trace[0]).collect::<Vec<_>>(), region.postorder());
            }
            Policy::Unidirectional | Policy::Bidirectional => {
                let edge = |from: usize, to: usize| region.edge(from, to);
                let ran = |b: usize| region.blocks[b].ran;
                for (t, trace) in traces.iter().enumerate() {
                    assert!(trace.len() == 1 || trace.iter().all(|&b| ran(b)), "{policy:?}: a block that never ran in a longer trace: {traces:?}");
                    for pair in trace.windows(2) {
                        let (a, b) = (pair[0], pair[1]);
                        let hottest_succ = region.succs(a).iter().all(|&s| edge(a, b) >= edge(a, s));
                        let hottest_pred =
                            region.preds[b].iter().all(|&p| region.is_retreating(p, b) || edge(a, b) >= edge(p, b));
                        assert!(
                            hottest_succ || (policy == Policy::Bidirectional && hottest_pred),
                            "{policy:?}: {pair:?} doesn't follow the most frequent edge: {traces:?}"
                        );
                    }
                    // A neighbour that could have extended the trace when it
                    // ended is colder than one that couldn't.
                    let last = *trace.last().unwrap();
                    let (open, closed): (Vec<usize>, Vec<usize>) =
                        region.succs(last).iter().partition(|&&s| !region.is_retreating(last, s) && !header(s) && trace_of[s] > t && ran(last) && ran(s));
                    for s in open {
                        assert!(
                            closed.iter().any(|&c| edge(last, c) > edge(last, s)),
                            "{policy:?}: trace {t} could go on to {s}: {traces:?}"
                        );
                    }
                    if policy == Policy::Bidirectional {
                        let head = trace[0];
                        let preds = region.preds[head].iter().copied().filter(|&p| !region.is_retreating(p, head));
                        let (open, closed): (Vec<usize>, Vec<usize>) = preds.partition(|&p| !header(head) && trace_of[p] > t && ran(p) && ran(head));
                        for p in open {
                            assert!(
                                closed.iter().any(|&c| edge(c, head) > edge(p, head)),
                                "{policy:?}: trace {t} could start at {p}: {traces:?}"
                            );
                        }
                    }
                }
                if policy == Policy::Unidirectional {
                    assert_eq!(traces[0][0], 0, "the first trace starts at the entry");
                }
            }
        }
        traces
    }

    /// Liveness by iterating the blocks' transfer to a fixpoint.
    fn fixpoint(region: &Region) -> Vec<Slots> {
        let n = region.blocks.len();
        let mut live_in = vec![Slots::default(); n];
        loop {
            let mut changed = false;
            for b in 0..n {
                let computed = block_live_in(&region.blocks[b].events, |t| live_in[t]);
                if computed != live_in[b] {
                    live_in[b] = computed;
                    changed = true;
                }
            }
            if !changed {
                return live_in;
            }
        }
    }

    /// The region's liveness covers the exact one, and is exact without cycles.
    fn check_liveness(region: &Region) {
        let live = region.liveness();
        let exact = fixpoint(region);
        for b in 0..region.blocks.len() {
            assert!(live[b].covers(&exact[b]), "block {b}: {:?} misses some of {:?}", live[b], exact[b]);
        }
        if region.retreating.is_empty() {
            assert_eq!(live, exact);
        }
    }

    #[test]
    fn straight_line_is_one_trace() {
        let r = region(&[&[R(1), E(1)], &[W(2), E(2)], &[R(2), E(3)], &[]], &[]);
        for policy in [Policy::Unidirectional, Policy::Bidirectional] {
            assert_eq!(check(&r, policy), vec![vec![0, 1, 2, 3]]);
        }
        check(&r, Policy::SingleBlock);
        check_liveness(&r);
        let live = r.liveness();
        assert!(live[0].contains(1) && !live[0].contains(2) && live[2].contains(2));
    }

    #[test]
    fn diamond_follows_the_hotter_arm() {
        // 0 branches to 1 (cold) and 2 (hot), both joining at 3: the edges
        // into 3 are critical.
        let r = region(&[&[E(1), E(2)], &[E(3)], &[E(3)], &[R(5)]], &[(1, 40)]);
        assert_eq!(check(&r, Policy::Unidirectional), vec![vec![0, 2, 3], vec![1]]);
        for policy in POLICIES {
            check(&r, policy);
        }
        check_liveness(&r);
        assert!(r.liveness()[1].contains(5));
    }

    #[test]
    fn a_critical_edge_can_skip_inside_a_trace() {
        // 0 jumps to 1 and to 2; 1 falls through to 2. The trace 0, 1, 2 has
        // the forward edge 0 -> 2 skipping 1, resolved at its jump.
        let r = region(&[&[E(1), E(2)], &[E(2)], &[]], &[]);
        assert_eq!(check(&r, Policy::Unidirectional), vec![vec![0, 1, 2]]);
        check_liveness(&r);
    }

    /// The loops' headers are the blocks an edge from a block made no earlier enters.
    #[test]
    fn a_loop_header_is_entered_from_a_later_block() {
        // 0 enters the loop 1 -> 2 -> 1, whose block 2 holds the loop 2 -> 3 -> 2; 1 exits to 4.
        let r = region(&[&[E(1)], &[R(5), W(1), E(2), E(4)], &[W(2), E(3), E(1)], &[R(6), W(3), E(2)], &[]], &[]);
        assert_eq!(r.loop_headers().collect::<Vec<_>>(), vec![1, 2]);
    }

    #[test]
    fn loop_ends_its_trace_at_the_back_edge() {
        // 0 enters the loop 1 -> 2 -> 3 -> 1, which exits from 1 to 4.
        let r = region(&[&[E(1)], &[R(1), E(2), E(4)], &[W(1), E(3)], &[E(1)], &[]], &[(4, 30)]);
        let traces = check(&r, Policy::Unidirectional);
        // The header starts the loop's trace.
        assert_eq!(traces[..2], [vec![0], vec![1, 2, 3]]);
        assert!(r.is_retreating(3, 1));
        for policy in POLICIES {
            check(&r, policy);
        }
        check_liveness(&r);
        // Slot 1 is written in 2 and read in the header across the back edge.
        let live = r.liveness();
        assert!(live[3].contains(1));
        assert!(live[0].contains(1));
    }

    #[test]
    fn nested_loops() {
        // 0 -> 1 (outer header) -> 2 (inner header) -> 3 -> 2, 2 -> 4 -> 1, 1 -> 5.
        let r = region(
            &[&[E(1)], &[R(7), E(2), E(5)], &[R(8), E(3), E(4)], &[W(8), E(2)], &[W(7), E(1)], &[]],
            &[(4, 10), (5, 60)],
        );
        for policy in POLICIES {
            check(&r, policy);
        }
        check_liveness(&r);
        let live = r.liveness();
        // The inner loop carries 8 and passes the outer loop's 7 through.
        assert!(live[3].contains(8) && live[3].contains(7));
    }

    #[test]
    fn a_loop_end_ends_its_trace_before_a_colder_exit() {
        // 0 enters the loop 1 -> 2 -> 1, whose end 2 also exits to the cold 3:
        // 2's most frequent edge is the loop's, so its trace ends at 2.
        let r = region(&[&[E(1)], &[R(1), E(2)], &[W(1), E(1), E(3)], &[R(1)]], &[(3, 50)]);
        assert_eq!(check(&r, Policy::Unidirectional), vec![vec![0], vec![1, 2], vec![3]]);
        assert_eq!(check(&r, Policy::Bidirectional), vec![vec![0], vec![1, 2], vec![3]]);
        check_liveness(&r);
        // An exit as frequent as the loop carries the trace on.
        let r = region(&[&[E(1)], &[R(1), E(2)], &[W(1), E(1), E(3)], &[R(1)]], &[]);
        assert_eq!(check(&r, Policy::Unidirectional), vec![vec![0], vec![1, 2, 3]]);
    }

    #[test]
    fn upwards_growth_stops_at_a_more_frequent_predecessor_in_a_trace() {
        // 0 branches to the hot 1 and the cold 2; 1 -> 3, and 3 and 2 both go
        // to 4, 3 also to the hotter 5. The first trace is 0, 1, 3, 5; 4's
        // can't grow upwards into 2, as its more frequent predecessor 3 is in a
        // trace already.
        let r = region(
            &[&[E(1), E(2)], &[E(3)], &[E(3), E(4)], &[E(4), E(5)], &[], &[]],
            &[(0, 5), (2, 20), (3, 5), (4, 10), (5, 1)],
        );
        assert_eq!(check(&r, Policy::Bidirectional), vec![vec![0, 1, 3, 5], vec![4], vec![2]]);
    }

    #[test]
    fn self_loop() {
        let r = region(&[&[E(1)], &[R(2), W(2), E(1), E(2)], &[]], &[]);
        for policy in POLICIES {
            check(&r, policy);
        }
        assert!(r.is_retreating(1, 1));
        check_liveness(&r);
        assert!(r.liveness()[1].contains(2));
    }

    #[test]
    fn a_flush_uses_every_slot() {
        let r = region(&[&[W(1), E(1)], &[F, R(1)]], &[]);
        check_liveness(&r);
        assert_eq!(r.liveness()[1], Slots::every());
        let mut written = Slots::every();
        written.remove(1);
        assert_eq!(r.liveness()[0], written);
    }

    fn slots(of: &[usize]) -> Slots {
        let mut slots = Slots::default();
        of.iter().for_each(|&slot| slots.insert(slot));
        slots
    }

    /// A block's future use is what it reads before writing, then what the block it goes on into
    /// does; a flush ends it, and an exit leaving the region uses what its target wants.
    #[test]
    fn future_use_follows_the_trace() {
        let r = region(&[&[R(1), E(1)], &[R(2), W(1), Event::Exit(slots(&[8])), F, R(3)]], &[]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0, 1]]);
        let future = r.future_uses(&traces);
        assert_eq!(future[1].slots, slots(&[2, 8]));
        assert_eq!(future[0].slots, slots(&[1, 2, 8]));
        // 0 carries 2 and 8 into 1; 1 is read in 0 alone.
        assert!(Rc::ptr_eq(hint(&future, 0, 2), hint(&future, 1, 2)));
        assert!(Rc::ptr_eq(hint(&future, 0, 8), hint(&future, 1, 8)));
        assert!(!Rc::ptr_eq(hint(&future, 0, 2), hint(&future, 0, 8)));
    }

    fn hint(future: &[FutureUse], b: usize, slot: usize) -> &Rc<Hint> {
        future[b].hint(slot).expect("a future use of the slot")
    }

    /// A slot written before the block it goes on into reads it holds another value there, with a
    /// hint of its own.
    #[test]
    fn a_write_starts_a_value_of_its_own() {
        let r = region(&[&[R(1), W(1), E(1)], &[R(1)]], &[]);
        let future = r.future_uses(&r.traces(Policy::Unidirectional));
        assert_eq!(future[0].slots, slots(&[1]));
        assert_eq!(future[1].slots, slots(&[1]));
        assert!(!Rc::ptr_eq(hint(&future, 0, 1), hint(&future, 1, 1)));
    }

    /// A value the latch writes comes into the loop's header written; one the loop only reads
    /// doesn't, nor one a flush stores after the write.
    #[test]
    fn a_value_written_round_a_loop_comes_in_written() {
        // 0 enters the loop 1 -> 2 -> 3 -> 1: 1 reads 3, 2 reads 5, and 3 writes 5.
        let r = region(&[&[E(1)], &[R(3), E(2)], &[R(5), E(3)], &[W(5), E(1)]], &[]);
        let future = r.future_uses(&r.traces(Policy::Unidirectional));
        assert_eq!(future[1].slots, slots(&[3, 5]));
        assert!(hint(&future, 1, 5).written.get());
        assert!(!hint(&future, 1, 3).written.get());
        let r = region(&[&[E(1)], &[R(3), E(2)], &[R(5), E(3)], &[W(5), F, E(1)]], &[]);
        let future = r.future_uses(&r.traces(Policy::Unidirectional));
        assert!(!hint(&future, 1, 5).written.get());
    }

    /// Traces are planned hottest first, by their hottest block.
    #[test]
    fn the_hottest_trace_is_visited_first() {
        // 0 -> 1 -> 2 -> 1, and 2 out to 3, colder; the loop's blocks are the hottest.
        let r = region(&[&[E(1)], &[R(5), E(2)], &[R(6), E(1), E(3)], &[R(7)]], &[(0, 30), (1, 0), (2, 0), (3, 60)]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0], vec![1, 2], vec![3]]);
        assert_eq!(r.visiting_order(&traces).collect::<Vec<_>>(), vec![1, 0, 2]);
    }

    /// A loop split across two traces carries the uses of its whole body round it, but not the cold
    /// exit's.
    #[test]
    fn future_use_goes_round_a_split_loop() {
        // 0 -> 1 -> 2 -> 1, and 2 out to 3, colder.
        let r = region(&[&[E(1)], &[R(5), E(2)], &[R(6), E(1), E(3)], &[R(7)]], &[(3, 50)]);
        let future = r.future_uses(&[vec![0, 1], vec![2], vec![3]]);
        assert_eq!(future[0].slots, slots(&[5, 6]));
        assert_eq!(future[2].slots, slots(&[5, 6]));
        // Each value has one hint all the way round the loop, across both traces.
        for slot in [5, 6] {
            assert!((1..3).all(|b| Rc::ptr_eq(hint(&future, 0, slot), hint(&future, b, slot))));
        }
    }

    /// A block's code after its jump into the block it goes on into is the cold path.
    #[test]
    fn future_use_leaves_out_the_cold_path() {
        // 0 goes on into 1, the hotter; after its jump to 1 it reads 9 on the way to 2.
        let r = region(&[&[E(1), R(9), E(2)], &[R(4)], &[]], &[(2, 50)]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces[0], vec![0, 1]);
        assert_eq!(r.future_uses(&traces)[0].slots, slots(&[4]));
    }

    /// An edge back that didn't run recently enters no loop's header, but liveness still follows it.
    #[test]
    fn a_cold_edge_back_heads_no_loop() {
        // 0 -> 1 -> 2, and 2 back to 1, which reads slot 3, only cold.
        let block = |id: usize, events: &[Event], weights: &[(usize, u64)]| Block { events: events.to_vec(), weight: 1, weights: weights.iter().copied().collect(), id, ran: true };
        let r = Region::new(vec![block(0, &[E(1)], &[(1, 10)]), block(1, &[R(3), E(2)], &[(2, 10)]), block(2, &[E(1)], &[(1, 0)])]);
        assert!(r.is_retreating(2, 1));
        assert_eq!(r.loop_headers().count(), 0);
        check_liveness(&r);
        assert!(r.liveness()[2].contains(3), "slot 3 live along the cold edge");
    }

    #[test]
    fn irreducible_loop() {
        // 0 enters the cycle 1 <-> 2 at both 1 and 2.
        let r = region(&[&[E(1), E(2)], &[R(4), E(2)], &[R(5), E(1), E(3)], &[R(6)]], &[]);
        for policy in POLICIES {
            check(&r, policy);
        }
        check_liveness(&r);
        let live = r.liveness();
        for b in 0..4 {
            assert!([4, 5, 6].iter().all(|&slot| live[b].contains(slot)));
        }
    }

    /// A xorshift generator, for reproducible random regions.
    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % n as u64) as usize
        }
    }

    /// Random regions of up to 9 blocks and 6 slots: every block reachable
    /// through a spanning chain, plus random edges (back edges, self-loops,
    /// critical edges and irreducible cycles among them), random reads,
    /// writes and flushes, and random weights and PCs. Every policy's traces uphold
    /// the invariants, and liveness covers the exact one.
    #[test]
    fn random_regions() {
        let mut rng = Rng(0x9e3779b97f4a7c15);
        let mut irreducible = 0;
        for _ in 0..3000 {
            let n = 1 + rng.below(9);
            let blocks: Vec<Block> = (0..n)
                .map(|b| {
                    let mut events = Vec::new();
                    for _ in 0..rng.below(5) {
                        events.push(match rng.below(4) {
                            0 => Event::Read(rng.below(6)),
                            1 => Event::Write(rng.below(6)),
                            2 if rng.below(3) == 0 => Event::Flush,
                            _ => Event::Read(rng.below(6)),
                        });
                    }
                    for _ in 0..rng.below(3) {
                        events.push(Event::Edge(rng.below(n)));
                    }
                    Block { events, weight: rng.below(3) as u64 * 20, weights: SmallVec::new(), id: b, ran: rng.below(4) != 0 }
                })
                .collect();
            // The spanning tree: every block's parent jumps to it somewhere.
            let mut blocks = blocks;
            for b in 1..n {
                let parent = rng.below(b);
                let at = rng.below(blocks[parent].events.len() + 1);
                blocks[parent].events.insert(at, Event::Edge(b));
            }
            // Each edge's weight, at random.
            for block in &mut blocks {
                let targets: Vec<usize> = block.events.iter().filter_map(|event| match *event { Event::Edge(t) => Some(t), _ => None }).collect();
                for target in targets {
                    if !block.weights.iter().any(|&(t, _)| t == target) {
                        block.weights.push((target, rng.below(3) as u64 * 20));
                    }
                }
            }
            let r = Region::new(blocks);
            if r.retreating.iter().any(|&(s, h)| !r.dominates(h, s)) {
                irreducible += 1;
            }
            for policy in POLICIES {
                check(&r, policy);
            }
            check_liveness(&r);
        }
        assert!(irreducible > 100, "the random regions include irreducible ones ({irreducible})");
    }

    /// A region of `n` blocks shaped like compiled code: each jumps to the next, and a third also
    /// branch to a block at most 16 away, ahead or back, with up to 16 reads, writes and flushes of
    /// 64 slots each, and random weights.
    fn code_like_region(rng: &mut Rng, n: usize) -> Vec<Block> {
        (0..n)
            .map(|b| {
                let mut events = Vec::new();
                for _ in 0..rng.below(17) {
                    events.push(match rng.below(16) {
                        0 => Event::Flush,
                        1..=6 => Event::Write(rng.below(64)),
                        _ => Event::Read(rng.below(64)),
                    });
                }
                let mut weights = SmallVec::new();
                if b + 1 < n {
                    events.push(Event::Edge(b + 1));
                    weights.push((b + 1, rng.below(100) as u64));
                }
                if rng.below(3) == 0 {
                    let target = (b + rng.below(33)).saturating_sub(16).min(n - 1);
                    if !weights.iter().any(|&(t, _)| t == target) {
                        events.push(Event::Edge(target));
                        weights.push((target, rng.below(100) as u64));
                    }
                }
                Block { events, weight: rng.below(100) as u64, weights, id: b, ran: true }
            })
            .collect()
    }

    /// How long each pass over a region takes on regions of 100, 1000 and 10000 blocks, to see how
    /// it grows with them (`just trace-scaling`, in release).
    #[test]
    #[ignore = "a timing, run by `just trace-scaling`"]
    fn scaling() {
        use std::hint::black_box;
        use std::time::Instant;
        let mut rng = Rng(0x9e3779b97f4a7c15);
        println!("{:>6} {:>7} {:>12} {:>12} {:>12} {:>12} {:>12} {:>12} {:>12} {:>9}", "blocks", "events", "region", "traces",
            "headers", "liveness", "future use", "visiting", "total", "ns/event");
        for n in [100, 1000, 10000] {
            let blocks = code_like_region(&mut rng, n);
            let events: usize = blocks.iter().map(|block| block.events.len()).sum();
            // Enough runs of each pass to take a while, timed per run.
            let runs = 1_000_000 / n;
            let time = |pass: &mut dyn FnMut()| {
                let start = Instant::now();
                for _ in 0..runs {
                    pass();
                }
                start.elapsed().as_secs_f64() / runs as f64
            };
            let mut copies = vec![blocks.clone(); runs].into_iter();
            let region_time = time(&mut || {
                black_box(Region::new(copies.next().unwrap()));
            });
            let r = Region::new(blocks);
            let traces_time = time(&mut || {
                black_box(r.traces(Policy::Unidirectional));
            });
            let traces = r.traces(Policy::Unidirectional);
            let headers_time = time(&mut || {
                black_box(r.loop_headers().count());
            });
            let liveness_time = time(&mut || {
                black_box(r.liveness());
            });
            let future_time = time(&mut || {
                black_box(r.future_uses(&traces));
            });
            let visiting_time = time(&mut || {
                black_box(r.visiting_order(&traces).count());
            });
            let total = region_time + traces_time + headers_time + liveness_time + future_time + visiting_time;
            let us = |seconds: f64| format!("{:.1} us", seconds * 1e6);
            println!("{n:>6} {events:>7} {:>12} {:>12} {:>12} {:>12} {:>12} {:>12} {:>12} {:>9.1}", us(region_time), us(traces_time),
                us(headers_time), us(liveness_time), us(future_time), us(visiting_time), us(total), total * 1e9 / events as f64);
        }
    }
}
