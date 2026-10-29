//! Traces over a compiled region, for the window allocator. See Note [Trace register allocation].

use std::cell::Cell;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::rc::Rc;

use ascent::aggregators::{count, max, min};
use ascent::lattice::ord_lattice::OrdLattice;
use ascent::lattice::Dual;
use ascent::Lattice;
use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use crate::vm::BlockId;

// Note [Trace register allocation]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// The window allocator follows trace register allocation (Eisl, "Trace Register
// Allocation", 2018; docs/trace-register-allocation.md). A compiled region's
// blocks are partitioned into traces: sequences of blocks where each is a
// successor of the one before it, made after it, so that no edge between
// consecutive blocks of a trace is a back edge (Eisl's Definition 30), with a
// back edge one into a block made no later, as loop headers are found. Building the partition is a
// policy (`Policy`); allocation is correct for any partition. Each trace is then
// planned on its own, and every edge other than one between consecutive blocks
// of a trace is resolved at its jump.
//
// There is no liveness of slots across the region. An exit to the interpreter
// reads every slot's stack home, so a value only goes unread if every path
// overwrites its slot before any exit, which is rare enough that a jump between
// traces stores every dirty value its target doesn't carry dirty. What is worth
// keeping in the window is the future use (Note [Future use]).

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
#[derive(Debug, Clone, Default)]
pub struct Block {
    pub events: Vec<Event>,
    pub weight: u64,
    pub weights: SmallVec<[(usize, u64); 2]>,
    pub id: usize,
    pub ran: bool,
    /// Each copy, as the index of the event writing its output, its input's slot and its output's.
    /// See Note [Value numbering].
    pub copies: Vec<(usize, usize, usize)>,
    /// The slots whose values may change unseen after the event at each index: the homes of the
    /// cells an op sets. See Note [Window memory].
    pub clobbers: Vec<(usize, Slots)>,
    /// The class of each slot's value at the block's start, if its context knows one.
    pub classes: Vec<Option<u32>>,
    /// The events whose ops take or give their slots' values unboxed, by index. See Note [Window
    /// forms].
    pub unboxed: Vec<usize>,
    /// The events whose ops take or give their slots' values in either form, by index.
    pub either: Vec<usize>,
    /// The index of each residual's first event, then the block's event count: a residual's events
    /// run up to the next one's first.
    pub firsts: Vec<usize>,
}

pub use crate::window::Slots;

/// A region's blocks, the entry at index 0, with the edges between them.
pub struct Region {
    pub blocks: Vec<Block>,
    succs: Vec<SmallVec<[usize; 2]>>,
    preds: Vec<SmallVec<[usize; 2]>>,
    /// Blocks in postorder of the depth-first walk from the entry.
    postorder: Vec<usize>,
}

impl Region {
    /// The region of `blocks`, each reachable from the first.
    pub fn new(blocks: Vec<Block>) -> Region {
        let n = blocks.len();
        let mut succs: Vec<SmallVec<[usize; 2]>> = vec![SmallVec::new(); n];
        for (b, block) in blocks.iter().enumerate() {
            assert_eq!(block.firsts.last(), Some(&block.events.len()), "block {b}'s residuals end with its events");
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
        let mut visited = vec![false; n];
        let mut postorder = Vec::with_capacity(n);
        let mut stack = vec![(0, 0)];
        visited[0] = true;
        while let Some((b, next)) = stack.last_mut() {
            let b = *b;
            match succs[b].get(*next).copied() {
                Some(target) => {
                    *next += 1;
                    if !visited[target] {
                        visited[target] = true;
                        stack.push((target, 0));
                    }
                }
                None => {
                    postorder.push(b);
                    stack.pop();
                }
            }
        }
        assert_eq!(postorder.len(), n, "every block reachable from the entry");
        Region { blocks, succs, preds, postorder }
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

    /// Whether the edge from `from` to `to` goes into a block made later. Any other is a back edge.
    fn forward(&self, from: usize, to: usize) -> bool {
        self.blocks[to].id > self.blocks[from].id
    }
}

/// How a region is partitioned into traces. See docs/trace-register-allocation.md.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Policy {
    /// Every block its own trace, allocated in postorder.
    SingleBlock,
    /// Start at a block whose predecessors are all in traces (at first the
    /// entry; the most frequent otherwise), and append the most frequent
    /// successor while it isn't in a trace or across a back edge. See Note
    /// [Most frequent edge].
    Unidirectional,
    /// Start at the most frequent block not in a trace, prepend its most
    /// frequent predecessor (not across a back edge) while it isn't in a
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
// one can't extend it: already in a trace, across a back edge, or a loop's
// header. A header starts its own trace, so that what its loop keeps in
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
// A trace's future use is the slots it, or the hot code it goes on into, uses:
// reads, or overwrites. Its future reads are those of them it reads before
// overwriting: the values worth having in the window at its start, to read
// them from registers. The others are worth carrying there only dirty round a
// loop (below).
// Each block goes on into its trace's next block, and a trace's last block into
// its most frequent successor in the region, which may be in the middle of
// another trace. So the hot path is followed across traces, and round a loop
// even when traces split it: each block of a loop uses what the loop does. It
// follows one path, so it says what the hot path reads, not what any path may.
//
// A flush ends every future use and read, as nothing after it reads a register,
// and a block's code after its jump into the block it goes on into is the cold
// path, which it leaves out. So no edge into a trace that flushes before its
// first use is worth loading registers for, even the edge round a loop. An exit
// is a read only where a trace leaves the region: the slots the block it jumps
// to wants in registers.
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
// carries in dirty, in its entry window, every value its future use says is
// written, which round a loop is what its own body writes, so that the edge
// round the loop stores none of them. That includes a value the loop overwrites
// before reading it, which the header keeps though its trace doesn't read it
// there.

// Note [Value numbering]
// ~~~~~~~~~~~~~~~~~~~~~~
// The window holds values, which stack slots name: several slots may name one
// value, which one register holds. A trace's blocks, each up to its jump into
// the next, are one run of events, along which each slot the trace touches
// names a value from the trace's start to its end. A renaming of the slot ends
// the value it names there and starts a new one: a write of the slot, an op
// setting a cell it may be the home of (Note [Window memory]), or a flush, after
// which every slot names a new value, whatever the stack holds. Each value has a
// number of its own, which it keeps through every block it lasts into. A block's
// cold path, its events after its jump into the next block of its trace, goes on
// from the values its slots name at the jump, and a renaming there starts a
// value that lasts to the block's end.
//
// A copy's output names its input's value to its block's end, and at a block's
// start the slots its context knows hold one value name one. A block that isn't
// exposed, which only its region's own jumps enter (Note [Exposed blocks]), and
// which one jump enters, starts with the values its slots name at that jump. The
// values a copy, a class or such a jump joins are one value, known by the lowest
// of their numbers. Any other block may be entered by edges bringing its slots
// apart, so only its context says which of them are one value: where a trace
// goes on into such a block, each slot starts a value of its own there, in a
// register from the block's start, a copy of the value the jump has. The JIT's
// window names values the same way, from the same classes and copies.

// Note [Window forms]
// ~~~~~~~~~~~~~~~~~~~
// A register holds its value boxed, or unboxed in its paired XMM register (Note
// [Unboxed doubles]). Each op takes and gives its operands in forms of its own,
// and a copy in either. A value is unboxed if an op takes or gives it unboxed and
// none boxed, and boxed otherwise: a block's entry window holds its values in
// those forms, and code generation converts a value where an op takes it in the
// other.

// Note [Window liveness]
// ~~~~~~~~~~~~~~~~~~~~~~
// A value is live where a register must hold it: along each line it is on,
// from where a register first holds it to its last use there. An op's output is
// in a register from just after the op, and a value a trace's line starts with
// from the line's start; a value a flush or a cell's setting starts is in its
// slot's stack home until a use loads it. A use is a read of a slot naming the
// value; a store of the window, at an exit, a thunk or a flush, while a slot
// naming it may be dirty, written since the last flush along some path, as the
// store reads it from its register; an edge leaving its line into a block a slot
// naming it is live into; and its line's jump into a cold path that uses it. The
// region's entry may be entered with slots dirty, as the window of a thunk linked
// into it has them (Note [Thunk stitching]). A loop's header uses the values its
// back edges bring written whose stack homes it observes, so that they are
// carried round dirty. A block has dirty only the slots its trace names values
// for: no register holds the others there, so an edge into it stores their dirty
// values. A spilled value's slot is clean from the value's start, where it is
// stored (Note [Window planning]). A slot is live into a block if the value naming it at the block's start
// is used there or after along its trace, so liveness crosses from one trace to
// another only by the edges between them, each a copy of the values on its two
// sides. Two values interfere where they are live at the same place on a line
// (Note [Window planning]).
//
// A slot's stack home is observed from a block's start if something may read it
// before the slot is written: a read of the slot, a store of the window, an op
// setting a cell that may be the home, or an edge into a block observing it. A
// block entered with a dirty value of a slot it doesn't observe writes the slot
// before anything sees the value, so the edge drops the value instead of storing
// it. Within a block, a slot it writes before anything may observe its home is
// dead from the last thing that may, and the window drops it there too.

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
    pub uses: Slots,
    /// The slots of `uses` read before they are overwritten.
    pub reads: Slots,
    /// Each of `uses`, in order, with its value's hint.
    pub hints: Vec<(usize, Rc<Hint>)>,
}

impl FutureUse {
    pub fn hint(&self, slot: usize) -> Option<&Rc<Hint>> {
        self.hints.binary_search_by_key(&slot, |&(s, _)| s).ok().map(|at| &self.hints[at].1)
    }
}

/// The hot path through a region's traces: the block each block goes on into, each block's
/// future use from its start, and the values its slots name. See Notes [Future use] and [Value
/// numbering].
pub struct HotPath {
    pub next: Vec<Option<usize>>,
    /// The index of each block's last jump to the block it goes on into.
    pub ends: Vec<Option<usize>>,
    pub future: Vec<FutureUse>,
    /// The slots each block may come into written along the hot path.
    pub dirty: Vec<Slots>,
    pub numbers: Vec<Vec<Number>>,
    /// Each value read along its trace, by its number, and where along it it is live.
    pub live: HashMap<u32, Live, FxBuildHasher>,
    /// Where each value is read along its trace, as places in the trace and residuals there, in
    /// order: the trace's end too, if the block it goes on into reads the value.
    pub reads: HashMap<u32, Vec<(usize, usize)>, FxBuildHasher>,
    /// The slots each block may be entered with written since the last flush, along any edge.
    pub stale: Vec<Slots>,
    /// The slots whose stack homes each block may read from its start before it writes them. See
    /// Note [Window liveness].
    pub observed: Vec<Slots>,
    /// The values held unboxed, by number. See Note [Window forms].
    pub unboxed: HashSet<u32, FxBuildHasher>,
    /// The slots dead at the start of each block's residuals: the block writes them before
    /// anything may observe their stack homes. See Note [Window liveness].
    pub kills: Vec<Vec<Slots>>,
    /// Where each value is live, by its number: a range along each line it is on. See Note [Window
    /// liveness].
    pub ranges: HashMap<u32, SmallVec<[Range; 1]>, FxBuildHasher>,
    /// Each copy an edge leaving its line makes: the values on either side, and how often the edge
    /// runs.
    pub pairs: Vec<(u32, u32, u64)>,
    /// How often each value is read or made: each read and its start, as often as its block runs.
    pub spill_weights: HashMap<u32, u64, FxBuildHasher>,
}

/// Where along a line of events a value is live, as places on the line: a block's place on it,
/// and a half residual, `2 * r` before residual `r` and `2 * r + 1` after it. A trace's line is the
/// trace's index, and a block's cold path the count of traces and the block's index. See Note
/// [Window liveness].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Range {
    pub line: usize,
    pub from: (usize, usize),
    pub to: (usize, usize),
}

impl Range {
    /// Whether two values are live at the same time.
    pub fn overlaps(self, other: Range) -> bool {
        self.line == other.line && self.from <= other.to && other.from <= self.to
    }

    /// Whether the value is live before and after residual `residual` of the block at `place` on
    /// its line.
    pub fn across(self, line: usize, place: usize, residual: usize) -> bool {
        self.line == line && self.from <= (place, 2 * residual) && (place, 2 * residual + 1) <= self.to
    }
}

/// Where along its trace a value is live: from the residual making it to its last read, as places
/// in the trace and residuals there.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Live {
    pub trace: usize,
    pub from: (usize, usize),
    pub to: (usize, usize),
}

impl Live {
    /// Whether two values are live at the same time.
    pub fn overlaps(self, other: Live) -> bool {
        self.trace == other.trace && self.from <= other.to && other.from <= self.to
    }
}

/// A run of events along which slots name values, one after another. See Note [Value numbering].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Line {
    /// A trace's blocks, each up to its jump into the next.
    Trace(usize),
    /// A block's cold path, its events after its jump into the next block of its trace.
    Cold(BlockId),
}

/// A value a block's slot names over a run of its events. See Note [Value numbering].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Number {
    pub slot: usize,
    /// The event it starts at.
    pub start: usize,
    /// Its last event, or the block's event count for one named to the block's end.
    pub last: usize,
    /// The value's number: the lowest of those it is one value with.
    pub value: u32,
}

/// What a block's slots name at one of its events.
#[derive(Debug, Clone, Copy)]
pub struct At<'a> {
    pub numbers: &'a [Number],
    pub event: usize,
}

impl<'a> At<'a> {
    /// Each slot with a value here, and the value.
    pub fn values(self) -> impl Iterator<Item = (usize, u32)> + 'a {
        self.numbers.iter().filter(move |number| number.start <= self.event && self.event <= number.last).map(|number| (number.slot, number.value))
    }

    /// The value `slot` names here, if the block numbers one.
    pub fn value(self, slot: usize) -> Option<u32> {
        self.values().find(|&(s, _)| s == slot).map(|(_, value)| value)
    }

    /// The slots naming `value` here.
    pub fn named(self, value: u32) -> impl Iterator<Item = usize> + 'a {
        self.values().filter(move |&(_, v)| v == value).map(|(slot, _)| slot)
    }
}

thread_local! {
    /// The next value's number, from 0 as a region's program runs. See Note [Value numbering].
    static NEXT_VALUE: Cell<u32> = const { Cell::new(0) };
}

/// A new value's number.
fn fresh() -> u32 {
    NEXT_VALUE.with(|next| {
        let value = next.get();
        next.set(value + 1);
        value
    })
}

/// Sets of slots ordered by inclusion, joined by union.
impl PartialOrd for Slots {
    fn partial_cmp(&self, other: &Slots) -> Option<std::cmp::Ordering> {
        match (other.covers(self), self.covers(other)) {
            (true, true) => Some(std::cmp::Ordering::Equal),
            (true, false) => Some(std::cmp::Ordering::Less),
            (false, true) => Some(std::cmp::Ordering::Greater),
            (false, false) => None,
        }
    }
}

impl Lattice for Slots {
    fn meet_mut(&mut self, other: Slots) -> bool {
        let was = *self;
        self.intersect(&other);
        *self != was
    }

    fn join_mut(&mut self, other: Slots) -> bool {
        let was = *self;
        self.union(&other);
        *self != was
    }
}

ascent::ascent! {
    /// The hot path through a region's traces, and each block's future use along it, over the
    /// blocks' events by their index. See Note [Future use].
    struct HotPathProgram;

    relation edge(BlockId, BlockId, u64);
    // Each trace's blocks, by their position in it.
    relation trace(usize, usize, BlockId);
    // The region's loop headers.
    relation header(BlockId);
    relation events(BlockId, usize);
    relation read(BlockId, usize, usize);
    relation write(BlockId, usize, usize);
    relation flush(BlockId, usize);
    relation jump(BlockId, usize, BlockId);
    relation exit(BlockId, usize, Slots);
    // A thunk the code may leave through, storing the window.
    relation leave(BlockId, usize);

    // The heaviest edge out of each block, among equally heavy ones the one into the lowest id.
    // See Note [Most frequent edge].
    relation edge_key(BlockId, (u64, std::cmp::Reverse<BlockId>, BlockId));
    edge_key(*b, (*weight, std::cmp::Reverse(*s), *s)) <-- edge(b, s, weight);
    relation hottest(BlockId, BlockId);
    hottest(*b, key.2) <-- edge(b, _, _), agg key = max(k) in edge_key(b, k);

    // Each block goes on into its trace's next block, and a trace's last block into the block its
    // hottest edge goes to.
    relation followed(BlockId);
    followed(*b) <-- trace(t, at, b), let after = *at + 1, trace(t, after, _);
    relation step(BlockId, BlockId);
    step(*b, *n) <-- trace(t, at, b), let after = *at + 1, trace(t, after, n);
    relation next(BlockId, BlockId);
    next(*b, *n) <-- step(b, n);
    next(*b, *n) <-- trace(_, _, b), !followed(b), hottest(b, n);

    // A block goes on at its last jump into the block it goes on into: its events before it are on
    // the hot path. One leaving the region has all of them on it.
    relation end(BlockId, usize);
    end(*b, e) <-- next(b, n), agg e = max(i) in jump(b, i, n);
    relation leaves(BlockId);
    leaves(*b) <-- events(b, _), !next(b, _);
    relation hot(BlockId, usize);
    hot(*b, i) <-- end(b, e), for i in 0..*e;
    hot(*b, i) <-- leaves(b), events(b, count), for i in 0..*count;

    // The flushes on a block's hot path, and its hot events before the first and after the last.
    relation hot_flush(BlockId, usize);
    hot_flush(*b, *i) <-- hot(b, i), flush(b, i);
    relation flushed_on_hot_path(BlockId);
    flushed_on_hot_path(*b) <-- hot_flush(b, _);
    relation first_flush(BlockId, usize);
    first_flush(*b, first) <-- flushed_on_hot_path(b), agg first = min(i) in hot_flush(b, i);
    relation last_flush(BlockId, usize);
    last_flush(*b, last) <-- flushed_on_hot_path(b), agg last = max(i) in hot_flush(b, i);
    relation before_flush(BlockId, usize);
    before_flush(*b, *i) <-- hot(b, i), !flushed_on_hot_path(b);
    before_flush(*b, *i) <-- hot(b, i), first_flush(b, first), if i < first;
    relation after_flush(BlockId, usize);
    after_flush(*b, *i) <-- hot(b, i), !flushed_on_hot_path(b);
    after_flush(*b, *i) <-- hot(b, i), last_flush(b, last), if i > last;

    // What a block's own hot events do with slots.
    relation hot_write(BlockId, usize, usize);
    hot_write(*b, *i, *slot) <-- hot(b, i), write(b, i, slot);
    relation wrote(BlockId, usize);
    wrote(*b, *slot) <-- hot_write(b, _, slot);
    relation first_write(BlockId, usize, usize);
    first_write(*b, *slot, first) <-- wrote(b, slot), agg first = min(i) in hot_write(b, i, slot);
    lattice uses(BlockId, Slots);
    uses(*b, Slots::of(*slot)) <-- before_flush(b, i), read(b, i, slot);
    uses(*b, Slots::of(*slot)) <-- before_flush(b, i), write(b, i, slot);
    uses(*b, *slots) <-- leaves(b), before_flush(b, i), exit(b, i, slots);
    relation read_first(BlockId, usize);
    read_first(*b, *slot) <-- before_flush(b, i), read(b, i, slot), !wrote(b, slot);
    read_first(*b, *slot) <-- before_flush(b, i), read(b, i, slot), first_write(b, slot, first), if i < first;
    read_first(*b, slot) <-- leaves(b), before_flush(b, i), exit(b, i, slots), for slot in slots.iter(), !wrote(b, slot);
    read_first(*b, slot) <-- leaves(b), before_flush(b, i), exit(b, i, slots), for slot in slots.iter(), first_write(b, slot, first), if i < first;
    lattice reads_first(BlockId, Slots);
    reads_first(*b, Slots::of(*slot)) <-- read_first(b, slot);
    lattice kills(BlockId, Slots);
    kills(*b, Slots::of(*slot)) <-- wrote(b, slot);
    lattice written_last(BlockId, Slots);
    written_last(*b, Slots::of(*slot)) <-- after_flush(b, i), write(b, i, slot);

    // A block's future use is what it uses itself, together with its hot successor's when no
    // flush lies on its hot path. Its future reads are those it reads first, together with those
    // of its successor's it doesn't write.
    lattice future_use(BlockId, Slots);
    future_use(*b, *slots) <-- uses(b, slots);
    future_use(*b, *slots) <-- next(b, n), !flushed_on_hot_path(b), future_use(n, slots);
    lattice future_read(BlockId, Slots);
    future_read(*b, *slots) <-- reads_first(b, slots);
    future_read(*b, slots.without(killed)) <-- next(b, n), !flushed_on_hot_path(b), future_read(n, slots), kills(b, killed);
    future_read(*b, *slots) <-- next(b, n), !flushed_on_hot_path(b), future_read(n, slots), !wrote(b, _);

    // The slots whose values the hot path into a block wrote with no flush since.
    // A loop's header comes in written only in what its back edges bring: what the loop writes. Its
    // other edges store what they bring written.
    relation into(BlockId, BlockId);
    into(*b, *n) <-- next(b, n), !header(n);
    into(*b, *n) <-- next(b, n), header(n), if n.0 <= b.0;
    lattice dirty_in(BlockId, Slots);
    dirty_in(*n, *slots) <-- into(b, n), written_last(b, slots);
    dirty_in(*n, *slots) <-- into(b, n), !flushed_on_hot_path(b), dirty_in(b, slots);

    // A slot of a block's future use holds the same value at the start of the block it goes on
    // into when the block neither writes the slot nor flushes before going on. Each value has one
    // hint, kept by the first of the blocks it is carried through.
    relation member(BlockId, usize);
    member(*b, slot) <-- future_use(b, slots), for slot in slots.iter();
    relation carried(BlockId, BlockId, usize);
    carried(*b, *n, *slot) <-- next(b, n), member(b, slot), member(n, slot), !wrote(b, slot), !flushed_on_hot_path(b);
    lattice cell(BlockId, usize, Dual<OrdLattice<BlockId>>);
    cell(*b, *slot, Dual(OrdLattice(*b))) <-- member(b, slot);
    cell(*b, *slot, *first) <-- carried(b, n, slot), cell(n, slot, first);
    cell(*n, *slot, *first) <-- carried(b, n, slot), cell(b, slot, first);

    // The values each block's slots name. See Note [Value numbering].
    relation copy(BlockId, usize, usize, usize);
    relation clobber(BlockId, usize, Slots);
    relation class(BlockId, usize, u32);
    relation touched(BlockId, usize);
    touched(*b, *slot) <-- read(b, _, slot);
    touched(*b, *slot) <-- write(b, _, slot);
    touched(*b, slot) <-- clobber(b, _, slots), for slot in slots.iter();
    touched(*b, slot) <-- exit(b, _, slots), for slot in slots.iter();
    // The slots naming values along a trace: those it touches, and its future use.
    relation traced(usize, usize);
    traced(*t, *slot) <-- trace(t, _, b), touched(b, slot);
    traced(*t, slot) <-- trace(t, 0, b), future_use(b, slots), for slot in slots.iter();
    // The events after which a slot names a new value: after a flush every slot its trace touches.
    relation renamed(BlockId, usize, usize);
    renamed(*b, *slot, *i) <-- write(b, i, slot);
    renamed(*b, slot, *i) <-- clobber(b, i, slots), for slot in slots.iter();
    renamed(*b, *slot, *i) <-- flush(b, i), trace(t, _, b), traced(t, slot);
    // The events before which a block's are on its trace: up to its jump into the next block of its
    // trace, or all of the trace's last block's.
    relation limit(BlockId, usize);
    limit(*b, *e + 1) <-- step(b, _), end(b, e);
    limit(*b, *count) <-- trace(_, _, b), !step(b, _), events(b, count);
    // Each block's events on a line, from `lo` up to `hi`, at its place `k` on the line: on its
    // trace up to its limit, on its own cold path after it.
    relation span(Line, BlockId, usize, usize, usize);
    span(Line::Trace(*t), *b, *k, 0, *l) <-- trace(t, k, b), limit(b, l);
    span(Line::Cold(*b), *b, *k, *l, *count) <-- trace(_, k, b), step(b, _), limit(b, l), events(b, count);
    // A line's first and last positions.
    relation bounds(Line, (usize, usize), (usize, usize));
    bounds(Line::Trace(*t), (0, 0), (*k, *l)) <-- trace(t, k, b), !step(b, _), limit(b, l);
    bounds(Line::Cold(*b), (*k, *l), (*k, *count)) <-- trace(_, k, b), step(b, _), limit(b, l), events(b, count);
    // The slots naming values along a line: those its trace touches.
    relation lined(Line, usize);
    lined(*line, *slot) <-- span(line, b, _, _, _), trace(t, _, b), traced(t, slot);
    // A renaming on a line, at its position there.
    relation cut(Line, usize, (usize, usize));
    cut(*line, *slot, (*k, *i)) <-- span(line, b, k, lo, hi), renamed(b, slot, i), if lo <= i && i < hi;
    // Every slot, at a block's jump into the next block of its trace, unless that jump alone
    // enters it. See Note [Value numbering].
    relation handed(Line, usize, (usize, usize));
    handed(Line::Trace(*t), *slot, (*k, *e)) <-- trace(t, k, b), step(b, n), !entered_by(n, b), end(b, e), lined(Line::Trace(*t), slot);
    cut(*line, *slot, *at) <-- handed(line, slot, at);
    // Where each value a slot names along a line starts, at the line's start or after a cut, and
    // its last position: the slot's next cut, else the line's end.
    relation start(Line, usize, (usize, usize));
    start(*line, *slot, *first) <-- bounds(line, first, _), lined(line, slot);
    start(*line, *slot, (at.0, at.1 + 1)) <-- cut(line, slot, at);
    lattice range(Line, usize, (usize, usize), Dual<(usize, usize)>);
    range(*line, *slot, *from, Dual(*last)) <-- start(line, slot, from), bounds(line, _, last);
    range(*line, *slot, *from, Dual(*at)) <-- start(line, slot, from), cut(line, slot, at), if at >= from;
    // Each value, by its number: a new one at a trace's start or after a cut, in rules that read
    // only relations the numbering doesn't make, so that each value is numbered once. A cold path
    // starts with the values its trace's slots name at its block's jump into the next.
    relation begins(Line, usize, (usize, usize), u32);
    begins(Line::Trace(*t), *slot, (0, 0), fresh()) <-- traced(t, slot);
    begins(*line, *slot, (at.0, at.1 + 1), fresh()) <-- cut(line, slot, at);
    relation valued(Line, usize, (usize, usize), u32);
    valued(*line, *slot, *from, *value) <-- begins(line, slot, from, value);
    valued(Line::Cold(*b), *slot, (*k, *l), *value) <-- trace(t, k, b), step(b, _), limit(b, l), let line = Line::Trace(*t), let jump = (*k, *l - 1),
        range(line, slot, from, ?Dual(to)), if *from <= jump && jump <= *to, valued(line, slot, from, value);
    // Each run of a block's events over which a slot names one value, with its first and last
    // events and its value: a range's part in each block of its line it reaches.
    relation segment(BlockId, usize, usize, usize, u32);
    segment(*b, *slot, first, last, *value) <-- valued(line, slot, from, value), range(line, slot, from, ?Dual(to)), span(line, b, k, lo, hi),
        if from.0 <= *k && *k <= to.0, let first = if from.0 == *k { from.1 } else { *lo }, let last = if to.0 == *k { to.1 } else { *hi - 1 },
        if first <= last;
    // The values a copy joins, and those the slots of a class name at a block's start, are one,
    // known by the lowest of their numbers.
    lattice value(u32, Dual<u32>);
    value(*value, Dual(*value)) <-- begins(_, _, _, value);
    value(*ours, *first) <-- class(b, slot, class), segment(b, slot, 0, _, ours), class(b, other, class), segment(b, other, 0, _, theirs), value(theirs, first);
    relation joined(u32, u32);
    joined(*output, *input) <-- copy(b, i, from, to), let after = *i + 1, segment(b, to, after, _, output), segment(b, from, start, last, input), if start <= i && i <= last;
    // A block one jump enters, from inside the region alone, starts with the values its slots
    // name at the jump.
    relation entry(BlockId);
    relation jumps_into(BlockId, usize);
    jumps_into(*n, c) <-- events(n, _), agg c = count() in jump(_, _, n);
    relation entered_once(BlockId, BlockId, usize);
    entered_once(*n, *b, *i) <-- jumps_into(n, c), if *c == 1, jump(b, i, n), !header(n), !entry(n);
    relation entered_by(BlockId, BlockId);
    entered_by(*n, *b) <-- entered_once(n, b, _);
    joined(*ours, *theirs) <-- entered_once(n, b, i), segment(n, slot, 0, _, ours), segment(b, slot, start, last, theirs), if start <= i && i <= last;
    value(*output, *first) <-- joined(output, input), value(input, first);
    value(*input, *first) <-- joined(output, input), value(output, first);
    // Where each value starts along its trace, and where it is read there: at a read of a slot
    // naming it, and at the trace's end if the block the trace goes on into is entered with a slot
    // naming it there.
    relation born(u32, usize, (usize, usize));
    born(*value, *t, *from) <-- begins(line, _, from, value), if let Line::Trace(t) = line;
    relation read_at(u32, usize, (usize, usize));
    read_at(*value, *t, (*k, *i)) <-- trace(t, k, b), read(b, i, slot), limit(b, l), if i < l, segment(b, slot, first, last, value), if first <= i && i <= last;
    read_at(*value, *t, (*k, *e)) <-- trace(t, k, b), !step(b, _), next(b, n), end(b, e), future_read(n, reads),
        segment(b, slot, first, last, value), if first <= e && e <= last && reads.contains(*slot);
    // A loop's header is entered with the values its back edges bring written too.
    read_at(*value, *t, (*k, *e)) <-- trace(t, k, b), !step(b, _), next(b, n), header(n), end(b, e), future_use(n, uses), dirty_in(n, written),
        segment(b, slot, first, last, value), if first <= e && e <= last && uses.contains(*slot) && written.contains(*slot);

    // The slots that may be written since the last flush at each block's start, along any edge
    // into it. See Note [Window liveness].
    relation final_flush(BlockId, usize);
    final_flush(*b, f) <-- flush(b, _), agg f = max(i) in flush(b, i);
    // A spilled value is stored where it leaves the registers, so its slot is clean from its start.
    // Each value's form, by its number. See Note [Window forms].
    relation unboxed_event(BlockId, usize);
    relation either_event(BlockId, usize);
    relation read_access(BlockId, usize, u32);
    read_access(*b, *i, *v) <-- read(b, i, slot), segment(b, slot, first, last, v), if first <= i && i <= last;
    relation access(BlockId, usize, u32);
    access(*b, *i, *v) <-- read_access(b, i, v);
    access(*b, *i, *v) <-- write(b, i, slot), let after = *i + 1, segment(b, slot, after, _, v);
    relation boxed_value(u32);
    boxed_value(*first) <-- access(b, i, v), !unboxed_event(b, i), !either_event(b, i), value(v, ?Dual(first));
    relation unboxed_value(u32);
    unboxed_value(*first) <-- access(b, i, v), unboxed_event(b, i), value(v, ?Dual(first)), !boxed_value(first);
    relation spill(u32);
    relation spilled(u32);
    spilled(*value) <-- value(value, ?Dual(first)), spill(first);
    relation spilled_write(BlockId, usize, usize);
    spilled_write(*b, *i, *slot) <-- write(b, i, slot), let after = *i + 1, segment(b, slot, after, _, value), spilled(value);
    lattice spilled_start(BlockId, Slots);
    spilled_start(*b, Slots::default()) <-- events(b, _);
    spilled_start(*b, Slots::of(*slot)) <-- segment(b, slot, 0, _, value), spilled(value);
    lattice dirty_end(BlockId, Slots);
    dirty_end(*b, Slots::of(*slot)) <-- write(b, i, slot), !spilled_write(b, i, slot), final_flush(b, f), if i > f;
    dirty_end(*b, Slots::of(*slot)) <-- write(b, i, slot), !spilled_write(b, i, slot), !final_flush(b, _);
    dirty_end(*b, *slots) <-- dirty_start(b, slots), !final_flush(b, _);
    lattice dirty_reaching(BlockId, Slots);
    dirty_reaching(*n, *slots) <-- edge(b, n, _), dirty_end(b, slots);
    relation entering(BlockId, Slots);
    dirty_reaching(*b, *slots) <-- entering(b, slots);
    // A block's window holds only the slots its trace names values for, so an edge into it stores
    // the others' dirty values.
    lattice traced_slots(usize, Slots);
    traced_slots(*t, Slots::of(*slot)) <-- traced(t, slot);
    lattice dirty_start(BlockId, Slots);
    dirty_start(*b, both) <-- dirty_reaching(b, slots), trace(t, _, b), traced_slots(t, named), spilled_start(b, stored),
        let both = { let mut both = slots.without(stored); both.intersect(named); both };

    // The slots whose stack homes may be read from each block's start before they are written.
    // See Note [Window liveness].
    relation writes_slot(BlockId, usize);
    writes_slot(*b, *slot) <-- write(b, _, slot);
    relation first_write_at(BlockId, usize, usize);
    first_write_at(*b, *slot, first) <-- writes_slot(b, slot), agg first = min(i) in write(b, i, slot);
    // The slots a block writes before each of its stores and jumps.
    lattice written_by(BlockId, usize, Slots);
    written_by(*b, *i, Slots::default()) <-- stores(b, i);
    written_by(*b, *i, Slots::default()) <-- jump(b, i, _);
    written_by(*b, *i, Slots::of(*slot)) <-- written_by(b, i, _), write(b, k, slot), if k < i;
    // The slots dead at the start of each residual: the block writes them later, and nothing before
    // the write may observe their stack homes, a read of one, an op setting a cell that may be its
    // home, a store of the window or a jump. See Note [Window liveness].
    relation residual_start(BlockId, usize, usize);
    relation stop(BlockId, usize, usize);
    stop(*b, *i, *slot) <-- read(b, i, slot);
    stop(*b, *i, slot) <-- clobber(b, i, slots), for slot in slots.iter();
    relation barrier(BlockId, usize);
    barrier(*b, *i) <-- stores(b, i);
    barrier(*b, *i) <-- jump(b, i, _);
    relation stopped(BlockId, usize, usize, usize);
    stopped(*b, *j, *slot, *i) <-- write(b, j, slot), stop(b, i, slot), if i < j;
    stopped(*b, *j, *slot, *i) <-- write(b, j, slot), barrier(b, i), if i < j;
    relation last_stop(BlockId, usize, usize, usize);
    last_stop(*b, *j, *slot, last) <-- write(b, j, slot), agg last = max(i) in stopped(b, j, slot, i);
    lattice killed(BlockId, usize, Slots);
    killed(*b, *r, Slots::of(*slot)) <-- residual_start(b, r, p), write(b, j, slot), if p <= j, last_stop(b, j, slot, last), if last < p;
    killed(*b, *r, Slots::of(*slot)) <-- residual_start(b, r, p), write(b, j, slot), if p <= j, !stopped(b, j, slot, _);
    lattice observed(BlockId, Slots);
    observed(*b, Slots::of(*slot)) <-- read(b, _, slot), !writes_slot(b, slot);
    observed(*b, Slots::of(*slot)) <-- read(b, i, slot), first_write_at(b, slot, first), if i < first;
    observed(*b, Slots::every().without(written)) <-- stores(b, i), written_by(b, i, written);
    observed(*b, *slots) <-- clobber(b, _, slots);
    observed(*b, slots.without(written)) <-- jump(b, i, n), observed(n, slots), written_by(b, i, written);
    // An event where the window is stored, and the slots that may be dirty there: written before it
    // in its block since a flush, or dirty at the block's start with no flush before it.
    relation stores(BlockId, usize);
    stores(*b, *i) <-- exit(b, i, _);
    stores(*b, *i) <-- leave(b, i);
    stores(*b, *i) <-- flush(b, i);
    relation flush_before(BlockId, usize, usize);
    flush_before(*b, *i, *j) <-- stores(b, i), flush(b, j), if j < i;
    relation last_flush_before(BlockId, usize, usize);
    last_flush_before(*b, *i, f) <-- stores(b, i), agg f = max(j) in flush_before(b, i, j);
    relation dirty_at(BlockId, usize, usize);
    dirty_at(*b, *i, *slot) <-- stores(b, i), write(b, j, slot), if j < i, !spilled_write(b, j, slot), last_flush_before(b, i, f), if j > f;
    dirty_at(*b, *i, *slot) <-- stores(b, i), write(b, j, slot), if j < i, !spilled_write(b, j, slot), !flush_before(b, i, _);
    dirty_at(*b, *i, slot) <-- stores(b, i), !flush_before(b, i, _), dirty_start(b, slots), for slot in slots.iter();
    // An edge leaving its block's line: any but the jump into the next block of its trace.
    relation crossing(BlockId, usize, BlockId);
    crossing(*b, *i, *t) <-- jump(b, i, t), !step(b, t);
    crossing(*b, *i, *t) <-- jump(b, i, t), step(b, t), end(b, e), if i != e;
    // Where each value is used along a line it is on: where a slot naming it is read; where the
    // window is stored while a slot naming it may be dirty; where an edge leaves the line into a
    // block a slot naming it is live into; and where its line jumps into a cold path that uses it.
    // A slot is live into a block if the value naming it at the block's start is used there or
    // after along the block's trace.
    relation used(u32, Line, (usize, usize));
    used(*value, *line, (*k, *i)) <-- read(b, i, slot), span(line, b, k, lo, hi), if lo <= i && i < hi,
        segment(b, slot, first, last, value), if first <= i && i <= last;
    used(*value, *line, (*k, *i)) <-- dirty_at(b, i, slot), span(line, b, k, lo, hi), if lo <= i && i < hi,
        segment(b, slot, first, last, value), if first <= i && i <= last;
    relation live_into(BlockId, usize);
    live_into(*t, *slot) <-- trace(tr, k, t), let line = Line::Trace(*tr), segment(t, slot, 0, _, value), used(value, line, at), if *at >= (*k, 0);
    used(*value, *line, (*k, *i)) <-- crossing(b, i, t), live_into(t, slot), span(line, b, k, lo, hi), if lo <= i && i < hi,
        segment(b, slot, first, last, value), if first <= i && i <= last;
    used(*value, line, (*k, *e)) <-- valued(cold, _, from, value), if let Line::Cold(b) = cold, bounds(cold, first, _), if from == first,
        used(value, cold, _), trace(t, k, b), end(b, e), let line = Line::Trace(*t);
    // A loop's header is entered with the values its back edges bring written that it may observe,
    // so that the back edges carry them dirty, and the edges into the loop pay for them instead.
    used(*value, line, (*k, 0)) <-- header(h), trace(t, k, h), let line = Line::Trace(*t), dirty_in(h, written), observed(h, seen),
        segment(h, slot, 0, _, value), if written.contains(*slot) && seen.contains(*slot);
    // The values on either side of an edge leaving its line, for each slot live into its target: a
    // copy the edge makes, as often as the edge runs.
    relation pair(u32, u32, u64);
    pair(*from, *to, *w) <-- handed(line, slot, at), if let Line::Trace(t) = line, trace(t, k, b), if *k == at.0, step(b, n), edge(b, n, w),
        segment(b, slot, first, last, from), if *first <= at.1 && at.1 <= *last, segment(n, slot, 0, _, to);
    pair(*from, *to, *w) <-- crossing(b, i, t), live_into(t, slot), edge(b, t, w),
        segment(b, slot, first, last, from), if first <= i && i <= last, segment(t, slot, 0, _, to);
}

// The values a window or emitted op makes that the residual after it along its line reads, which
// it could pass in an accumulator, a register the op writes and the next reads, and those only that
// residual reads, which an accumulator could hold without a window register, for `just trace-sql`.
// Blocks and residuals are by index, and values by their numbers. `follows(b, r, c, s)` is that
// residual `s` of block `c` comes after residual `r` of block `b`.
//
// It also counts the moves window ops would need if each took one operand in the accumulator and
// left its output there. `window(b, r)` is a window op, `acc_in` the values a residual may take in
// the accumulator, `acc_out` the value it leaves there, and `register_read` the values it reads in
// other operands. A window op whose accumulator input the residual before it did not leave there
// moves it in, and a window op's output that is not the next residual's accumulator input alone,
// and nothing else's, moves out.
#[cfg(feature = "tracing")]
ascent::ascent! {
    pub struct AccumulatorProbe;
    relation op(usize, usize);
    relation writes(usize, usize, u32);
    relation reads(usize, usize, u32);
    relation follows(usize, usize, usize, usize);
    relation made(u32, usize, usize);
    made(*value, *b, *r) <-- op(b, r), writes(b, r, value);
    relation read_next(u32, usize);
    read_next(*value, *b) <-- made(value, b, r), follows(b, r, c, s), reads(c, s, value);
    relation read_elsewhere(u32);
    read_elsewhere(*value) <-- made(value, b, r), reads(c, s, value), !follows(b, r, c, s);
    relation accumulated(u32, usize);
    accumulated(*value, *b) <-- read_next(value, b), !read_elsewhere(value);
    relation window(usize, usize);
    relation acc_in(usize, usize, u32);
    relation acc_out(usize, usize, u32);
    relation register_read(usize, usize, u32);
    relation fed(usize, usize);
    fed(*c, *s) <-- acc_in(c, s, value), follows(b, r, c, s), acc_out(b, r, value);
    relation move_in(usize, usize);
    move_in(*b, *r) <-- window(b, r), acc_in(b, r, _), !fed(b, r);
    relation kept(u32);
    kept(*value) <-- acc_out(b, r, value), follows(b, r, c, s), acc_in(c, s, value), !register_read(c, s, value), !read_elsewhere(value);
    relation move_out(u32, usize);
    move_out(*value, *b) <-- window(b, r), acc_out(b, r, value), !kept(value);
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
                    .filter(|&p| self.forward(p, head))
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
                !placed[s] && !header[s] && self.forward(last, s) && self.blocks[last].ran && self.blocks[s].ran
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

    /// The hot path through `traces`, and each block's future use along it, the region entered with
    /// the slots `entering` dirty, and the values of `spilled` in their stack homes. See Note
    /// [Future use].
    pub fn hot_path(&self, traces: &[Vec<usize>], entering: &Slots, spilled: &[u32]) -> HotPath {
        let n = self.blocks.len();
        let id = |b: usize| BlockId(self.blocks[b].id);
        let index: HashMap<BlockId, usize, FxBuildHasher> = (0..n).map(|b| (id(b), b)).collect();
        let mut program = HotPathProgram::default();
        for (b, block) in self.blocks.iter().enumerate() {
            program.edge.extend(self.succs[b].iter().map(|&s| (id(b), id(s), self.edge(b, s))));
            program.events.push((id(b), block.events.len()));
            for (i, event) in block.events.iter().enumerate() {
                match *event {
                    Event::Read(slot) => program.read.push((id(b), i, slot)),
                    Event::Write(slot) => program.write.push((id(b), i, slot)),
                    Event::Flush => program.flush.push((id(b), i)),
                    Event::Edge(target) => program.jump.push((id(b), i, id(target))),
                    Event::Exit(slots) => program.exit.push((id(b), i, slots)),
                    Event::Leave => program.leave.push((id(b), i)),
                }
            }
        }
        for (b, block) in self.blocks.iter().enumerate() {
            program.copy.extend(block.copies.iter().map(|&(at, from, to)| (id(b), at, from, to)));
            program.clobber.extend(block.clobbers.iter().map(|&(at, slots)| (id(b), at, slots)));
            program.class.extend(block.classes.iter().enumerate().filter_map(|(slot, class)| Some((id(b), slot, (*class)?))));
            program.unboxed_event.extend(block.unboxed.iter().map(|&i| (id(b), i)));
            program.residual_start.extend(block.firsts[..block.firsts.len() - 1].iter().enumerate().map(|(r, &first)| (id(b), r, first)));
            program.either_event.extend(block.either.iter().map(|&i| (id(b), i)));
        }
        for (t, trace) in traces.iter().enumerate() {
            program.trace.extend(trace.iter().enumerate().map(|(at, &b)| (t, at, id(b))));
        }
        program.header.extend(self.loop_headers().map(|b| (id(b),)));
        program.entering.push((id(0), *entering));
        program.entry.push((id(0),));
        program.spill.extend(spilled.iter().map(|&value| (value,)));
        NEXT_VALUE.with(|next| next.set(0));
        program.run();
        assert_eq!(NEXT_VALUE.with(Cell::get) as usize, program.begins.len(), "a value numbered more than once");
        let by_block = |facts: &[(BlockId, Slots)]| {
            let mut sets = vec![Slots::default(); n];
            for &(b, slots) in facts {
                sets[index[&b]] = slots;
            }
            sets
        };
        let (uses, reads, dirty) = (by_block(&program.future_use), by_block(&program.future_read), by_block(&program.dirty_in));
        let mut next = vec![None; n];
        for &(b, to) in &program.next {
            next[index[&b]] = Some(index[&to]);
        }
        let mut ends = vec![None; n];
        for &(b, end) in &program.end {
            ends[index[&b]] = Some(end);
        }
        // One hint for each value, keyed by its slot and the first block it is carried through.
        let mut hints: HashMap<(usize, BlockId), Rc<Hint>, FxBuildHasher> = HashMap::default();
        let mut cell_of: HashMap<(BlockId, usize), BlockId, FxBuildHasher> = HashMap::default();
        for &(b, slot, Dual(OrdLattice(first))) in &program.cell {
            cell_of.insert((b, slot), first);
        }
        let future = (0..n)
            .map(|b| {
                let hints = uses[b]
                    .iter()
                    .map(|slot| {
                        let hint = hints.entry((slot, cell_of[&(id(b), slot)])).or_default().clone();
                        if dirty[b].contains(slot) {
                            hint.written.set(true);
                        }
                        (slot, hint)
                    })
                    .collect();
                FutureUse { uses: uses[b], reads: reads[b], hints }
            })
            .collect();
        let mut first_of: HashMap<u32, u32, FxBuildHasher> = HashMap::default();
        for &(value, Dual(first)) in &program.value {
            first_of.insert(value, first);
        }
        let mut runs: HashSet<(BlockId, usize, usize), FxBuildHasher> = HashSet::default();
        let mut numbers = vec![Vec::new(); n];
        for &(b, slot, start, last, value) in &program.segment {
            assert!(runs.insert((b, slot, start)), "a run of {slot}'s events with two values");
            numbers[index[&b]].push(Number { slot, start, last, value: first_of[&value] });
        }
        for block in &mut numbers {
            block.sort_unstable_by_key(|number| (number.slot, number.start));
        }
        // Each place in a trace by the residual its event is of, so that an op's inputs are live at
        // the same time as its outputs.
        let residual = |trace: usize, (k, event): (usize, usize)| {
            let firsts = &self.blocks[traces[trace][k]].firsts;
            (k, firsts[..firsts.len() - 1].partition_point(|&first| first <= event).saturating_sub(1))
        };
        let mut live: HashMap<u32, Live, FxBuildHasher> = HashMap::default();
        let mut reads: HashMap<u32, Vec<(usize, usize)>, FxBuildHasher> = HashMap::default();
        for &(value, trace, at) in &program.read_at {
            let at = residual(trace, at);
            let entry = live.entry(first_of[&value]).or_insert(Live { trace, from: at, to: at });
            entry.to = entry.to.max(at);
            reads.entry(first_of[&value]).or_default().push(at);
        }
        for at in reads.values_mut() {
            at.sort_unstable();
            at.dedup();
        }
        // A value starts at the event after the one making it, which is of the residual making it.
        for &(value, trace, (k, event)) in &program.born {
            if let Some(entry) = live.get_mut(&first_of[&value]) {
                entry.from = entry.from.min(residual(trace, (k, event.saturating_sub(1))));
            }
        }
        // Each value's range along each line it is on, from where a register first holds it, or its
        // first use if that is sooner, to its last use. An op's output is in a register just after
        // the op, used or not, and a value a line starts with is in one from the line's start if
        // it is used. A value a flush or a cell an op sets starts is in its slot's stack home until
        // its first use loads it.
        let line_of = |line: &Line| match line {
            Line::Trace(t) => *t,
            Line::Cold(b) => traces.len() + index[b],
        };
        let block_on = |line: &Line, k: usize| match line {
            Line::Trace(t) => traces[*t][k],
            Line::Cold(b) => index[b],
        };
        // The half residual before the residual of event `event` of block `b`, or past its last.
        let before = |b: usize, event: usize| {
            let firsts = &self.blocks[b].firsts;
            let count = firsts.len() - 1;
            2 * if event >= self.blocks[b].events.len() { count } else { firsts[..count].partition_point(|&first| first <= event) - 1 }
        };
        #[derive(Default)]
        struct Span {
            held: Option<(usize, usize)>,
            made: bool,
            first: Option<(usize, usize)>,
            last: Option<(usize, usize)>,
        }
        let firsts: HashMap<Line, (usize, usize), FxBuildHasher> = program.bounds.iter().map(|&(line, first, _)| (line, first)).collect();
        let mut spans: HashMap<(u32, usize), Span, FxBuildHasher> = HashMap::default();
        let mut spill_weights: HashMap<u32, u64, FxBuildHasher> = HashMap::default();
        let handed: HashSet<(Line, usize, (usize, usize)), FxBuildHasher> = program.handed.iter().map(|&(line, slot, (k, e))| (line, slot, (k, e + 1))).collect();
        for &(line, slot, (k, event), value) in &program.valued {
            let b = block_on(&line, k);
            let value = first_of[&value];
            let span = spans.entry((value, line_of(&line))).or_default();
            let held = if firsts[&line] == (k, event) {
                // A trace's line starts before its first block's first residual, which may have
                // no events.
                (k, if matches!(line, Line::Trace(_)) { 0 } else { before(b, event) })
            } else if handed.contains(&(line, slot, (k, event))) {
                (k + 1, 0)
            } else if self.blocks[b].events[event - 1] == Event::Write(slot) {
                *spill_weights.entry(value).or_default() += self.blocks[b].weight;
                span.made = true;
                (k, before(b, event - 1) + 1)
            } else {
                continue;
            };
            span.held = Some(span.held.map_or(held, |at| at.min(held)));
        }
        for &(value, line, (k, event)) in &program.used {
            let b = block_on(&line, k);
            let value = first_of[&value];
            let at = (k, before(b, event));
            let span = spans.entry((value, line_of(&line))).or_default();
            span.first = Some(span.first.map_or(at, |first| first.min(at)));
            span.last = Some(span.last.map_or(at, |last| last.max(at)));
        }
        // A spilled value is loaded where it is read: a store of the window finds its slot clean.
        for &(b, _, value) in &program.read_access {
            *spill_weights.entry(first_of[&value]).or_default() += self.blocks[index[&b]].weight;
        }
        let mut ranges: HashMap<u32, SmallVec<[Range; 1]>, FxBuildHasher> = HashMap::default();
        for ((value, line), span) in spans {
            let Some(from) = span.held.into_iter().chain(span.first).min() else { continue };
            let Some(to) = span.last.into_iter().chain(span.made.then_some(from)).max() else { continue };
            ranges.entry(value).or_default().push(Range { line, from, to });
        }
        let pairs = program.pair.iter().map(|&(from, to, weight)| (first_of[&from], first_of[&to], weight)).collect();
        let stale = by_block(&program.dirty_start);
        let observed = by_block(&program.observed);
        let unboxed = program.unboxed_value.iter().map(|&(value,)| value).collect();
        let mut kills: Vec<Vec<Slots>> = self.blocks.iter().map(|block| vec![Slots::default(); block.firsts.len() - 1]).collect();
        for &(b, r, slots) in &program.killed {
            kills[index[&b]][r] = slots;
        }
        HotPath { next, ends, future, dirty, numbers, live, reads, stale, observed, unboxed, kills, ranges, pairs, spill_weights }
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
pub(crate) mod tests {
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
                    Block { events: events.to_vec(), weight: weight(b), weights, id: b, ran: true, firsts: residuals(events), ..Block::default() }
                })
                .collect(),
        )
    }

    use Event::{Edge as E, Flush as F, Read as R, Write as W};

    /// The first event of each residual of a block whose `events` are each of a residual of their
    /// own.
    fn residuals(events: &[Event]) -> Vec<usize> {
        (0..=events.len()).collect()
    }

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
                assert!(region.forward(pair[0], pair[1]), "{policy:?}: {pair:?} goes back: {traces:?}");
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
                            region.preds[b].iter().all(|&p| !region.forward(p, b) || edge(a, b) >= edge(p, b));
                        assert!(
                            hottest_succ || (policy == Policy::Bidirectional && hottest_pred),
                            "{policy:?}: {pair:?} doesn't follow the most frequent edge: {traces:?}"
                        );
                    }
                    // A neighbour that could have extended the trace when it
                    // ended is colder than one that couldn't.
                    let last = *trace.last().unwrap();
                    let (open, closed): (Vec<usize>, Vec<usize>) =
                        region.succs(last).iter().partition(|&&s| region.forward(last, s) && !header(s) && trace_of[s] > t && ran(last) && ran(s));
                    for s in open {
                        assert!(
                            closed.iter().any(|&c| edge(last, c) > edge(last, s)),
                            "{policy:?}: trace {t} could go on to {s}: {traces:?}"
                        );
                    }
                    if policy == Policy::Bidirectional {
                        let head = trace[0];
                        let preds = region.preds[head].iter().copied().filter(|&p| region.forward(p, head));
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
        for policy in POLICIES {
            check(&r, policy);
        }
    }

    fn slots(of: &[usize]) -> Slots {
        let mut slots = Slots::default();
        of.iter().for_each(|&slot| slots.insert(slot));
        slots
    }

    /// A block's future use is what it reads or overwrites, then what the block it goes on into
    /// does; a flush ends it, and an exit leaving the region uses what its target wants.
    #[test]
    fn future_use_follows_the_trace() {
        let r = region(&[&[R(1), E(1)], &[R(2), W(1), Event::Exit(slots(&[8])), F, R(3)]], &[]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0, 1]]);
        let future = r.hot_path(&traces, &Slots::default(), &[]).future;
        assert_eq!(future[1].uses, slots(&[1, 2, 8]));
        assert_eq!(future[1].reads, slots(&[2, 8]));
        assert_eq!(future[0].uses, slots(&[1, 2, 8]));
        assert_eq!(future[0].reads, slots(&[1, 2, 8]));
        // 0 carries 2 and 8 into 1; 1 is read in 0 alone.
        assert!(Rc::ptr_eq(hint(&future, 0, 2), hint(&future, 1, 2)));
        assert!(Rc::ptr_eq(hint(&future, 0, 8), hint(&future, 1, 8)));
        assert!(!Rc::ptr_eq(hint(&future, 0, 2), hint(&future, 0, 8)));
    }

    fn hint(future: &[FutureUse], b: usize, slot: usize) -> &Rc<Hint> {
        future[b].hint(slot).expect("a future use of the slot")
    }

    /// A value the latch writes comes into the loop's header written; one the loop only reads
    /// doesn't, nor one a flush stores after the write.
    #[test]
    fn a_value_written_round_a_loop_comes_in_written() {
        // 0 enters the loop 1 -> 2 -> 3 -> 1: 1 reads 3, 2 reads 5, and 3 writes 5.
        let r = region(&[&[E(1)], &[R(3), E(2)], &[R(5), E(3)], &[W(5), E(1)]], &[]);
        let future = r.hot_path(&r.traces(Policy::Unidirectional), &Slots::default(), &[]).future;
        assert_eq!(future[1].uses, slots(&[3, 5]));
        assert!(hint(&future, 1, 5).written.get());
        assert!(!hint(&future, 1, 3).written.get());
        let r = region(&[&[E(1)], &[R(3), E(2)], &[R(5), E(3)], &[W(5), F, E(1)]], &[]);
        let future = r.hot_path(&r.traces(Policy::Unidirectional), &Slots::default(), &[]).future;
        assert!(!hint(&future, 1, 5).written.get());
    }

    /// A slot a loop's header overwrites before its body reads it is a future use of the header,
    /// the value carried round the loop, which comes in written.
    #[test]
    fn a_slot_overwritten_round_a_loop_comes_in_written() {
        // 0 enters the loop 1 -> 2 -> 1: 1 writes 5 then reads 2, 2 reads 5.
        let r = region(&[&[E(1)], &[W(5), R(2), E(2)], &[R(5), E(1)]], &[]);
        let future = r.hot_path(&r.traces(Policy::Unidirectional), &Slots::default(), &[]).future;
        assert_eq!(future[1].uses, slots(&[2, 5]));
        assert_eq!(future[1].reads, slots(&[2]));
        assert_eq!(future[2].reads, slots(&[2, 5]));
        assert!(Rc::ptr_eq(hint(&future, 1, 5), hint(&future, 2, 5)));
        assert!(hint(&future, 1, 5).written.get());
        assert!(!hint(&future, 1, 2).written.get());
    }

    /// A block after another in its trace is entered with the values the other's slots name as it
    /// goes on into it, a slot the other doesn't touch carrying its value through.
    #[test]
    fn values_keep_their_numbers_along_a_trace() {
        // 0 reads 0, writes 1 and goes on into 1, which reads 0, 1 and 2.
        let r = region(&[&[R(0), W(1), E(1)], &[R(0), R(1), R(2)]], &[]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0, 1]]);
        let numbers = r.hot_path(&traces, &Slots::default(), &[]).numbers;
        let value = |b: usize, slot: usize, start: usize| {
            numbers[b].iter().find(|number| number.slot == slot && number.start == start).expect("a value").value
        };
        assert_eq!(value(1, 0, 0), value(0, 0, 0));
        assert_eq!(value(1, 1, 0), value(0, 1, 2));
        assert_eq!(value(1, 2, 0), value(0, 2, 0), "carried through the block that doesn't touch it");
        assert_ne!(value(0, 1, 0), value(0, 1, 2));
        // A slot a block writes before going on enters the next with the written value alone.
        let r = region(&[&[R(0), W(0), E(1)], &[R(0)]], &[]);
        let numbers = r.hot_path(&r.traces(Policy::Unidirectional), &Slots::default(), &[]).numbers;
        let entry: Vec<u32> = numbers[1].iter().filter(|number| number.slot == 0 && number.start == 0).map(|number| number.value).collect();
        let written = numbers[0].iter().find(|number| number.slot == 0 && number.start == 2).expect("the written value").value;
        assert_eq!(entry, vec![written]);
        // A block touching no slot names the values the trace's slots name as it is entered, and a
        // write after a block's jump into the next renames its slot on its cold path alone.
        let r = region(&[&[R(0), E(1), W(1)], &[]], &[]);
        assert_eq!(r.traces(Policy::Unidirectional), vec![vec![0, 1]]);
        let numbers = r.hot_path(&r.traces(Policy::Unidirectional), &Slots::default(), &[]).numbers;
        let value = |b: usize, slot: usize, start: usize| {
            numbers[b].iter().find(|number| number.slot == slot && number.start == start).expect("a value").value
        };
        assert_eq!(value(1, 0, 0), value(0, 0, 0));
        assert_eq!(value(1, 1, 0), value(0, 1, 0), "the trace's value, not the cold path's");
        assert_ne!(value(0, 1, 3), value(0, 1, 0));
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
        let future = r.hot_path(&[vec![0, 1], vec![2], vec![3]], &Slots::default(), &[]).future;
        assert_eq!(future[0].uses, slots(&[5, 6]));
        assert_eq!(future[2].uses, slots(&[5, 6]));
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
        assert_eq!(r.hot_path(&traces, &Slots::default(), &[]).future[0].uses, slots(&[4]));
    }

    /// An edge back that didn't run recently enters no loop's header.
    #[test]
    fn a_cold_edge_back_heads_no_loop() {
        // 0 -> 1 -> 2, and 2 back to 1, which reads slot 3, only cold.
        let block = |id: usize, events: &[Event], weights: &[(usize, u64)]| Block { events: events.to_vec(), weight: 1, weights: weights.iter().copied().collect(), id, ran: true, firsts: residuals(events), ..Block::default() };
        let r = Region::new(vec![block(0, &[E(1)], &[(1, 10)]), block(1, &[R(3), E(2)], &[(2, 10)]), block(2, &[E(1)], &[(1, 0)])]);
        assert_eq!(r.loop_headers().count(), 0);
    }

    /// A xorshift generator, for reproducible random regions.
    pub(crate) struct Rng(pub(crate) u64);

    impl Rng {
        pub(crate) fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % n as u64) as usize
        }
    }

    /// Random regions of up to 9 blocks and 6 slots: every block reachable
    /// through a spanning chain, plus random edges (back edges, self-loops,
    /// critical edges and irreducible cycles among them), random reads,
    /// writes and flushes, and random weights. Every policy's traces uphold the
    /// invariants.
    #[test]
    fn random_regions() {
        let mut rng = Rng(0x9e3779b97f4a7c15);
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
                    Block { firsts: residuals(&events), events, weight: rng.below(3) as u64 * 20, weights: SmallVec::new(), id: b, ran: rng.below(4) != 0, ..Block::default() }
                })
                .collect();
            // The spanning tree: every block's parent jumps to it somewhere.
            let mut blocks = blocks;
            for b in 1..n {
                let parent = rng.below(b);
                let at = rng.below(blocks[parent].events.len() + 1);
                blocks[parent].events.insert(at, Event::Edge(b));
                blocks[parent].firsts = residuals(&blocks[parent].events);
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
            for policy in POLICIES {
                check(&r, policy);
            }
        }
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
                Block { firsts: residuals(&events), events, weight: rng.below(100) as u64, weights, id: b, ran: true, ..Block::default() }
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
        println!("{:>6} {:>7} {:>12} {:>12} {:>12} {:>12} {:>12} {:>12} {:>9}", "blocks", "events", "region", "traces", "headers",
            "future use", "visiting", "total", "ns/event");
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
            let future_time = time(&mut || {
                black_box(r.hot_path(&traces, &Slots::default(), &[]));
            });
            let visiting_time = time(&mut || {
                black_box(r.visiting_order(&traces).count());
            });
            let total = region_time + traces_time + headers_time + future_time + visiting_time;
            let us = |seconds: f64| format!("{:.1} us", seconds * 1e6);
            println!("{n:>6} {events:>7} {:>12} {:>12} {:>12} {:>12} {:>12} {:>12} {:>9.1}", us(region_time), us(traces_time),
                us(headers_time), us(future_time), us(visiting_time), us(total), total * 1e9 / events as f64);
        }
    }
}
