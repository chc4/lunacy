//! Traces over a compiled region, and the liveness of stack slots across it,
//! for the window allocator. See Note [Trace register allocation].

use smallvec::SmallVec;

// Note [Trace register allocation]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// The window allocator follows trace register allocation (Eisl, "Trace Register
// Allocation", 2018; docs/trace-register-allocation.md). A compiled region's
// blocks are partitioned into traces: sequences of blocks where each is a
// successor of the one before it, joined by forward edges (not retreating edges
// of the region's depth-first walk from its root; see Note [Region root]).
// Building the partition is a policy
// (`Policy`); allocation is correct for any partition. Each trace is then
// allocated by one backward pass, with the slot liveness computed here, and
// every edge other than one between consecutive blocks of a trace is resolved
// at its jump.
//
// Liveness is of stack slots in the window's sense: a slot is live at a point
// if a later read in the region can take its value from a register, so a flush
// point, after which everything is loaded from the stack, ends every live range.
// It is one backward pass over the region in postorder, then for each loop (a
// retreating edge whose target dominates its source) adding what is live into
// the loop's header to every block of the loop. Slots aren't SSA values, so a
// slot redefined inside a loop is marked live across all of it: an
// over-approximation, which costs only register pressure since every slot has
// its stack home. A region with a retreating edge whose target doesn't
// dominate its source is irreducible; every block of it gets every slot the
// region reads, or that a block outside it wants in a register.

// Note [Region root]
// ~~~~~~~~~~~~~~~~~~
// Trace register allocation assumes a control-flow graph whose start block has
// no predecessors, so every loop is entered from outside it at its header, the
// target of its back edges, and a trace goes through a loop from its entry to
// its end. A region is compiled from the block an edge compiled (Note [Edge
// counts]), which may lie inside a loop: its entry can have predecessors in the region, and
// the loop's own entry, upstream of the entry, isn't in the region at all.
// Walking the region from its entry would make the edge into the entry the
// loop's back edge, cutting the loop wherever compilation was triggered.
//
// So the region is walked from its root instead: of the blocks on a cycle
// through the entry (those that reach it, since every block is reachable from
// the entry), the one at the lowest bytecode PC, the lowest id among versions of
// that PC. Lua bytecode lays a loop out as a contiguous range of PCs holding the
// loops nested in it, with its backward jump landing on the range's first
// instruction, so this is the header of the outermost loop around the entry.
// Block ids don't serve: they follow the order in which blocks were specialized,
// and the versions a loop settles into can first be reached anywhere inside it.
// When the entry is on no cycle it is the root.

/// What a block does with stack slots and control flow, in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    /// A window read of the slot.
    Read(usize),
    /// A window write of the slot.
    Write(usize),
    /// A residual that clobbers the window or reads the stack.
    Flush,
    /// An edge to the region's block with this index.
    Edge(usize),
    /// An edge leaving the region, to a block compiled already, which wants
    /// these slots in registers.
    Exit(Keys),
}

/// A block of a region. Its weight is how often it ran recently, and each of its edges into the
/// region has a weight of its own (Note [Most frequent edge]). Its PC finds the region's root
/// (Note [Region root]).
#[derive(Debug, Clone)]
pub struct Block {
    pub events: Vec<Event>,
    pub weight: u64,
    pub weights: SmallVec<[(usize, u64); 2]>,
    pub id: usize,
    pub pc: usize,
    pub ran: bool,
}

pub use crate::window::Slots;

/// The keys below which are a frame's slots: a Lua frame has at most 250.
pub const SLOT_KEYS: usize = 256;

/// A set of keys: a frame's slots, and past them, SSA values.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Keys {
    slots: Slots,
    /// The keys from `SLOT_KEYS` on, a bit each.
    values: Vec<u64>,
}

impl Keys {
    pub fn insert(&mut self, key: usize) {
        match key.checked_sub(SLOT_KEYS) {
            None => self.slots.insert(key),
            Some(value) => {
                if self.values.len() <= value / 64 {
                    self.values.resize(value / 64 + 1, 0);
                }
                self.values[value / 64] |= 1 << (value % 64);
            }
        }
    }

    pub fn remove(&mut self, key: usize) {
        match key.checked_sub(SLOT_KEYS) {
            None => self.slots.remove(key),
            Some(value) => {
                if let Some(word) = self.values.get_mut(value / 64) {
                    *word &= !(1 << (value % 64));
                }
            }
        }
    }

    pub fn union(&mut self, other: &Keys) {
        self.slots.union(&other.slots);
        if self.values.len() < other.values.len() {
            self.values.resize(other.values.len(), 0);
        }
        self.values.iter_mut().zip(&other.values).for_each(|(word, &bits)| *word |= bits);
    }

    pub fn intersect(&mut self, other: &Keys) {
        self.slots.intersect(&other.slots);
        self.values.truncate(other.values.len());
        self.values.iter_mut().zip(&other.values).for_each(|(word, &bits)| *word &= bits);
    }

    /// Whether every key of `other` is in it.
    pub fn covers(&self, other: &Keys) -> bool {
        self.slots.covers(&other.slots) && other.values.iter().enumerate().all(|(k, &bits)| self.values.get(k).copied().unwrap_or(0) & bits == bits)
    }

    pub fn contains(&self, key: usize) -> bool {
        match key.checked_sub(SLOT_KEYS) {
            None => self.slots.contains(key),
            Some(value) => self.values.get(value / 64).is_some_and(|word| word & (1 << (value % 64)) != 0),
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        let values = self.values.iter().enumerate().flat_map(|(word, &bits)| {
            (0..64).filter(move |bit| bits & (1 << bit) != 0).map(move |bit| SLOT_KEYS + word * 64 + bit)
        });
        self.slots.iter().chain(values)
    }

    pub fn is_empty(&self) -> bool {
        self.iter().next().is_none()
    }

    /// The largest key, if any.
    pub fn last(&self) -> Option<usize> {
        self.iter().last()
    }
}

impl From<Slots> for Keys {
    fn from(slots: Slots) -> Keys {
        Keys { slots, values: Vec::new() }
    }
}


/// A region's blocks, the entry at index 0, with the edges between them.
pub struct Region {
    pub blocks: Vec<Block>,
    succs: Vec<SmallVec<[usize; 2]>>,
    preds: Vec<SmallVec<[usize; 2]>>,
    /// Where the depth-first walk starts. See Note [Region root].
    root: usize,
    /// Blocks in postorder of the depth-first walk from the root.
    postorder: Vec<usize>,
    /// The retreating edges of that walk: to a block still on its stack.
    retreating: Vec<(usize, usize)>,
}

/// The depth-first walk of a region's blocks from its root: the root, the blocks in postorder, and
/// the walk's retreating edges, to a block still on its stack. Of the blocks on a cycle through
/// the entry, block 0, the root is the least by `key`. See Note [Region root].
pub struct Walk {
    pub root: usize,
    pub postorder: Vec<usize>,
    pub retreating: Vec<(usize, usize)>,
}

/// The walk of the blocks whose successors and predecessors are `succs` and `preds`.
pub fn walk(succs: &[SmallVec<[usize; 2]>], preds: &[SmallVec<[usize; 2]>], key: impl Fn(usize) -> (usize, usize)) -> Walk {
    let n = succs.len();
    let mut reaches_entry = vec![false; n];
    reaches_entry[0] = true;
    let mut work = vec![0];
    while let Some(b) = work.pop() {
        for &p in &preds[b] {
            if !reaches_entry[p] {
                reaches_entry[p] = true;
                work.push(p);
            }
        }
    }
    let root = (0..n).filter(|&b| reaches_entry[b]).min_by_key(|&b| key(b)).unwrap();
    // Depth-first walk: 0 unvisited, 1 on the stack, 2 finished.
    let mut state = vec![0u8; n];
    let mut postorder = Vec::with_capacity(n);
    let mut retreating = Vec::new();
    let mut stack = vec![(root, 0)];
    state[root] = 1;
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
    Walk { root, postorder, retreating }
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
        let Walk { root, postorder, retreating } = walk(&succs, &preds, |b| (blocks[b].pc, blocks[b].id));
        assert_eq!(postorder.len(), n, "every block reachable from the entry");
        Region { blocks, succs, preds, root, postorder, retreating }
    }

    pub fn succs(&self, b: usize) -> &[usize] {
        &self.succs[b]
    }

    pub fn postorder(&self) -> &[usize] {
        &self.postorder
    }

    pub fn root(&self) -> usize {
        self.root
    }

    /// The blocks entered by a retreating edge: the loops' headers.
    pub fn loop_headers(&self) -> impl Iterator<Item = usize> + '_ {
        self.retreating.iter().map(|&(_, header)| header)
    }

    pub fn is_retreating(&self, from: usize, to: usize) -> bool {
        self.retreating.contains(&(from, to))
    }

    /// Whether every path from the root to `b` passes through `d`.
    fn dominates(&self, d: usize, b: usize) -> bool {
        if d == self.root || d == b {
            return true;
        }
        let mut seen = vec![false; self.blocks.len()];
        seen[d] = true;
        seen[self.root] = true;
        let mut work = vec![self.root];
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
    pub fn liveness(&self) -> Vec<Keys> {
        let n = self.blocks.len();
        let mut live_in = vec![Keys::default(); n];
        for &b in &self.postorder {
            let computed = block_live_in(&self.blocks[b].events, |t| &live_in[t]);
            live_in[b] = computed;
        }
        if self.retreating.iter().any(|&(s, h)| !self.dominates(h, s)) {
            let mut every = Keys::default();
            for block in &self.blocks {
                for event in &block.events {
                    match event {
                        Event::Read(slot) => every.insert(*slot),
                        Event::Exit(slots) => every.union(slots),
                        _ => {}
                    }
                }
            }
            return vec![every; n];
        }
        for &(latch, header) in &self.retreating {
            let carried = live_in[header].clone();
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

    /// The region's loops, one per header.
    pub fn loops(&self) -> Loops {
        let mut loops: Vec<(usize, Vec<bool>)> = Vec::new();
        for &(latch, header) in &self.retreating {
            let blocks = self.loop_blocks(latch, header);
            match loops.iter_mut().find(|(h, _)| *h == header) {
                Some((_, inside)) => inside.iter_mut().zip(blocks).for_each(|(inside, b)| *inside |= b),
                None => loops.push((header, blocks)),
            }
        }
        Loops(
            loops
                .into_iter()
                .map(|(_, inside)| {
                    let (mut reads, mut writes) = (Keys::default(), Keys::default());
                    for block in self.blocks.iter().zip(&inside).filter(|(_, inside)| **inside).map(|(block, _)| block) {
                        for event in &block.events {
                            match event {
                                Event::Read(slot) => reads.insert(*slot),
                                Event::Write(slot) => writes.insert(*slot),
                                Event::Exit(slots) => reads.union(slots),
                                Event::Flush | Event::Edge(_) => {}
                            }
                        }
                    }
                    (inside, reads, writes)
                })
                .collect(),
        )
    }
}

/// A region's loops: per loop, whether each block is in it, and the slots its
/// blocks read and write. Code in a loop runs more often than the code around
/// it.
pub struct Loops(Vec<(Vec<bool>, Keys, Keys)>);

impl Loops {
    /// If the edge from `from` (outside the region, if `None`) into `to`
    /// enters more frequent code, loops `to` is in and `from` isn't, the slots
    /// those loops read and those they write.
    pub fn entered(&self, from: Option<usize>, to: usize) -> Option<(Keys, Keys)> {
        let mut entered = self.0.iter().filter(|(inside, ..)| inside[to] && !from.is_some_and(|from| inside[from])).peekable();
        entered.peek()?;
        let (mut reads, mut writes) = (Keys::default(), Keys::default());
        for (_, r, w) in entered {
            reads.union(r);
            writes.union(w);
        }
        Some((reads, writes))
    }
}

/// The slots live into a block with `events`, given what is live into its
/// successors.
pub fn block_live_in<'a>(events: &[Event], live_in: impl Fn(usize) -> &'a Keys) -> Keys {
    let mut live = Keys::default();
    for event in events.iter().rev() {
        match event {
            Event::Read(slot) => live.insert(*slot),
            Event::Write(slot) => live.remove(*slot),
            Event::Flush => live = Keys::default(),
            Event::Edge(target) => live.union(live_in(*target)),
            Event::Exit(slots) => live.union(slots),
        }
    }
    live
}

/// How a region is partitioned into traces. See docs/trace-register-allocation.md.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Policy {
    /// Every block its own trace, allocated in postorder.
    SingleBlock,
    /// Start at a block whose predecessors are all in traces (at first the
    /// root; the most frequent otherwise), and append the most frequent
    /// successor while it isn't in a trace or across a retreating edge. See
    /// Note [Most frequent edge].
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
// one can't extend it: already in a trace, or across a retreating edge. An
// edge's frequency is how often it ran recently (Note [Edge counts]). Among
// equally frequent neighbours, one that can extend the trace comes first, then
// the lowest id.
//
// A block the interpreter never entered is a trace of its own. The region
// compiles it only so that the code reaching it has somewhere to bail out: it
// was specialized ahead of running, so a discovery thunk in it is unforced.
// Taken into a trace, it would have the trace planned through code that
// hasn't run, and its thunk is a hot exit if it turns out to be the way on.

impl Region {
    /// The weight of the edge from block `from` to block `to`: none if it has none.
    pub fn edge(&self, from: usize, to: usize) -> u64 {
        self.blocks[from].weights.iter().find(|&&(target, _)| target == to).map_or(0, |&(_, weight)| weight)
    }

    /// The region's traces, in the order they are allocated.
    pub fn traces(&self, policy: Policy) -> Vec<Vec<usize>> {
        let n = self.blocks.len();
        let hotter = |b: usize| (std::cmp::Reverse(self.blocks[b].weight), self.blocks[b].id);
        let mut placed = vec![false; n];
        let mut traces = Vec::new();
        if policy == Policy::SingleBlock {
            return self.postorder.iter().map(|&b| vec![b]).collect();
        }
        while let Some(fallback) = (0..n).filter(|&b| !placed[b]).min_by_key(|&b| hotter(b)) {
            let start = match policy {
                Policy::Unidirectional if traces.is_empty() => self.root,
                Policy::Unidirectional => (0..n)
                    .filter(|&b| !placed[b] && self.preds[b].iter().all(|&p| placed[p]))
                    .min_by_key(|&b| hotter(b))
                    .unwrap_or(fallback),
                _ => fallback,
            };
            placed[start] = true;
            let mut trace = std::collections::VecDeque::from([start]);
            if policy == Policy::Bidirectional {
                let prepends = |placed: &[bool], head: usize, p: usize| !placed[p] && self.blocks[p].ran && self.blocks[head].ran;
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
                !placed[s] && !self.is_retreating(last, s) && self.blocks[last].ran && self.blocks[s].ran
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
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A block reading, writing and jumping as `events` say, with hotness 0
    /// unless `hot` says otherwise (lower is hotter), and its index as its id and PC.
    fn region(blocks: &[&[Event]], hot: &[(usize, usize)]) -> Region {
        region_at(blocks, hot, &(0..blocks.len()).collect::<Vec<_>>(), &(0..blocks.len()).collect::<Vec<_>>())
    }

    /// As `region`, with each block's id and PC. A block's weight is the higher the hotter it is,
    /// and an edge's the sum of its blocks': the heaviest edge out of a block goes to its hottest
    /// successor, and the heaviest into it comes from its hottest predecessor.
    fn region_at(blocks: &[&[Event]], hot: &[(usize, usize)], ids: &[usize], pcs: &[usize]) -> Region {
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
                    Block { events: events.to_vec(), weight: weight(b), weights, id: ids[b], pc: pcs[b], ran: true }
                })
                .collect(),
        )
    }

    /// Whether `to` is reachable from `from`.
    fn reaches(region: &Region, from: usize, to: usize) -> bool {
        let mut seen = vec![false; region.blocks.len()];
        let mut work = vec![from];
        while let Some(b) = work.pop() {
            if b == to {
                return true;
            }
            for &s in region.succs(b) {
                if !std::mem::replace(&mut seen[s], true) {
                    work.push(s);
                }
            }
        }
        false
    }

    use Event::{Edge as E, Flush as F, Read as R, Write as W};

    const POLICIES: [Policy; 3] = [Policy::SingleBlock, Policy::Unidirectional, Policy::Bidirectional];

    /// The invariants every policy upholds: the traces partition the region,
    /// and consecutive blocks of a trace are joined by a forward edge. The
    /// frequency-driven policies join each block to its most frequent successor
    /// (or, growing upwards, predecessor), and end a trace only where a more
    /// frequent neighbour than any that could extend it can't (Note [Most
    /// frequent edge]). And the region's root is the block at the lowest PC
    /// (then id) of those reaching the entry.
    fn check(region: &Region, policy: Policy) -> Vec<Vec<usize>> {
        let traces = region.traces(policy);
        let n = region.blocks.len();
        let key = |b: usize| (region.blocks[b].pc, region.blocks[b].id);
        let root = region.root();
        assert!(reaches(region, root, 0), "the root {root} is on a cycle through the entry");
        for b in (0..n).filter(|&b| reaches(region, b, 0)) {
            assert!(key(root) <= key(b), "block {b} reaches the entry at a lower PC than the root {root}");
        }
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
                        region.succs(last).iter().partition(|&&s| !region.is_retreating(last, s) && trace_of[s] > t && ran(last) && ran(s));
                    for s in open {
                        assert!(
                            closed.iter().any(|&c| edge(last, c) > edge(last, s)),
                            "{policy:?}: trace {t} could go on to {s}: {traces:?}"
                        );
                    }
                    if policy == Policy::Bidirectional {
                        let head = trace[0];
                        let preds = region.preds[head].iter().copied().filter(|&p| !region.is_retreating(p, head));
                        let (open, closed): (Vec<usize>, Vec<usize>) = preds.partition(|&p| trace_of[p] > t && ran(p) && ran(head));
                        for p in open {
                            assert!(
                                closed.iter().any(|&c| edge(c, head) > edge(p, head)),
                                "{policy:?}: trace {t} could start at {p}: {traces:?}"
                            );
                        }
                    }
                }
                if policy == Policy::Unidirectional {
                    assert_eq!(traces[0][0], root, "the first trace starts at the root");
                }
            }
        }
        traces
    }

    /// Liveness by iterating the blocks' transfer to a fixpoint.
    fn fixpoint(region: &Region) -> Vec<Keys> {
        let n = region.blocks.len();
        let mut live_in = vec![Keys::default(); n];
        loop {
            let mut changed = false;
            for b in 0..n {
                let computed = block_live_in(&region.blocks[b].events, |t| &live_in[t]);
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

    #[test]
    fn an_edge_into_a_loop_enters_more_frequent_code() {
        // 0 enters the loop 1 -> 2 -> 1, whose block 2 holds the loop 2 -> 3
        // -> 2; 1 exits to 4.
        let r = region(&[&[E(1)], &[R(5), W(1), E(2), E(4)], &[W(2), E(3), E(1)], &[R(6), W(3), E(2)], &[]], &[]);
        let loops = r.loops();
        let slots = |slots: &[usize]| slots.iter().fold(Keys::default(), |mut set, &slot| {
            set.insert(slot);
            set
        });
        assert_eq!(loops.entered(Some(0), 1), Some((slots(&[5, 6]), slots(&[1, 2, 3]))));
        assert_eq!(loops.entered(Some(1), 2), Some((slots(&[6]), slots(&[2, 3]))));
        assert_eq!(loops.entered(None, 3), Some((slots(&[5, 6]), slots(&[1, 2, 3]))));
        assert_eq!(loops.entered(Some(2), 3), None);
        assert_eq!(loops.entered(Some(3), 2), None);
        assert_eq!(loops.entered(Some(2), 1), None);
        assert_eq!(loops.entered(Some(1), 4), None);
        assert_eq!(loops.entered(None, 0), None);
    }

    #[test]
    fn loop_ends_its_trace_at_the_back_edge() {
        // 0 enters the loop 1 -> 2 -> 3 -> 1, which exits from 1 to 4.
        let r = region(&[&[E(1)], &[R(1), E(2), E(4)], &[W(1), E(3)], &[E(1)], &[]], &[(4, 30)]);
        let traces = check(&r, Policy::Unidirectional);
        assert_eq!(traces[0], vec![0, 1, 2, 3]);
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
    fn region_entered_inside_its_loop() {
        // The region's entry 0, the block an edge compiled,
        // is the end of the loop 1 -> 2 -> 0 -> 1, whose header 1 is at the
        // lowest PC and exits to 3. The loop is walked from its header.
        let r = region_at(&[&[R(3), E(1)], &[E(2), E(3)], &[W(3), E(0)], &[]], &[(3, 50)], &[0, 1, 2, 3], &[6, 2, 4, 8]);
        assert_eq!(r.root(), 1);
        assert!(r.is_retreating(0, 1));
        for policy in POLICIES {
            check(&r, policy);
        }
        assert_eq!(check(&r, Policy::Unidirectional), vec![vec![1, 2, 0], vec![3]]);
        check_liveness(&r);
    }

    #[test]
    fn nested_loop_entered_inside_its_inner_loop() {
        // The region of lua_tests/window_nested_loop.lua, compiled from its
        // inner loop's first block 0. The outer loop runs 7 -> 8 -> 9 (its body,
        // entering the inner loop) and 5 (its end, back to 7 or out to 6); the
        // inner loop is 0, branching to 1 -> 2 or 3 -> 4, which both end it (back
        // to 0 or on to 5). The lowest id is the inner loop's block 2, first
        // reached from outside the region; the lowest PC is the outer loop's
        // header 7, and the walk from it nests the inner loop in the outer.
        let r = region_at(
            &[
                &[R(12), E(1), E(3)],
                &[W(3), E(2)],
                &[W(9), E(0), E(5)],
                &[E(4)],
                &[W(3), E(0), E(5)],
                &[W(3), E(7), E(6)],
                &[],
                &[W(8), E(8)],
                &[E(9)],
                &[W(12), E(0), E(5)],
            ],
            &[(1, 30), (2, 29), (3, 34), (4, 34), (5, 57), (6, 64), (7, 57), (8, 57), (9, 57)],
            &[27, 30, 22, 28, 29, 23, 24, 25, 26, 31],
            &[10, 12, 16, 14, 16, 17, 20, 5, 8, 16],
        );
        assert_eq!(r.root(), 7);
        let mut retreating = r.retreating.clone();
        retreating.sort();
        assert_eq!(retreating, vec![(2, 0), (4, 0), (5, 7)]);
        for policy in POLICIES {
            check(&r, policy);
        }
        // The inner loop's header follows the outer loop's body into it, and
        // the trace ends at the inner loop's end 2, which goes back to 0 more
        // often than on to the outer loop's end 5.
        assert_eq!(check(&r, Policy::Unidirectional), vec![vec![7, 8, 9, 0, 1, 2], vec![3, 4], vec![5], vec![6]]);
        check_liveness(&r);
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
        assert_eq!(check(&r, Policy::Unidirectional), vec![vec![0, 1, 2], vec![3]]);
        assert_eq!(check(&r, Policy::Bidirectional), vec![vec![0, 1, 2], vec![3]]);
        check_liveness(&r);
        // An exit as frequent as the loop carries the trace on.
        let r = region(&[&[E(1)], &[R(1), E(2)], &[W(1), E(1), E(3)], &[R(1)]], &[]);
        assert_eq!(check(&r, Policy::Unidirectional), vec![vec![0, 1, 2, 3]]);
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
    fn a_flush_ends_live_ranges() {
        let r = region(&[&[W(1), E(1)], &[F, R(1)]], &[]);
        check_liveness(&r);
        assert_eq!(r.liveness()[1], Keys::default());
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
                    Block { events, weight: rng.below(3) as u64 * 20, weights: SmallVec::new(), id: b, pc: rng.below(n), ran: rng.below(4) != 0 }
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
}
