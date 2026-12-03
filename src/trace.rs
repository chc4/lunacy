//! Traces over a compiled region, for the window allocator. See Note [Trace register allocation].

use std::cell::Cell;
use std::collections::{BinaryHeap, HashMap, HashSet};

use ascent::aggregators::{count, max, min};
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
// back edge one into a block made no later. Building the partition is a
// policy (`Policy`); allocation is correct for any partition. Each trace is then
// planned on its own, and every edge other than one between consecutive blocks
// of a trace is resolved at its jump.
//
// An exit to the interpreter reads every slot's stack home, so a value goes
// unstored only where every path rewrites its slot before anything may observe
// the home (Note [Window liveness]).

/// What a block does with stack slots and control flow, in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    /// A window read of the slot.
    Read(usize),
    /// A window write of the slot.
    Write(usize),
    /// A write of the slot with a value that is never live: the frame a return leaves above its
    /// caller's top.
    Kill(usize),
    /// A residual that clobbers the window or reads the stack.
    Flush,
    /// An exit to the interpreter, which reads the stack.
    Leave,
    /// An edge to the region's block with this index.
    Edge(usize),
    /// An edge leaving the region, to a block compiled already, which wants
    /// these slots in registers.
    Exit(Slots),
    /// The end of one half of an instruction's events. See Note [Instruction halves].
    Split,
}

// Note [Instruction halves]
// ~~~~~~~~~~~~~~~~~~~~~~~~~
// An instruction's events are two halves, each ended by a split: those before it runs and those
// after. Instruction `r` of a block is at positions `before(r)` and `after(r)` of it, `2r` and
// `2r + 1`, and a position along a line is a block's place on it and a position in the block.
// Before an instruction come its kills, a bailout before it, its reads, its exits and jumps, and a
// flush, which reads every stack home; after it come its writes and a bailout after it. A value an
// instruction writes is the slot's from its position after it, so a bailout after it stores that
// value, and a value it kills is the slot's from its position before it, so no bailout stores it.
// No value starts or ends between an instruction's two positions. A block's first instruction
// kills nothing: the block is entered with what its slots name.

/// A block of a region. Its weight is how often it ran recently, and each of its edges into the
/// region has a weight of its own (Note [Most frequent edge]).
#[derive(Debug, Clone, Default)]
pub struct Block {
    pub events: Vec<Event>,
    pub weight: u64,
    pub weights: SmallVec<[(usize, u64); 2]>,
    pub id: usize,
    pub ran: bool,
    /// Each copy, as the position of the half writing its output, its input's slot and its
    /// output's. See Note [Value numbering].
    pub copies: Vec<(usize, usize, usize)>,
    /// The class of each slot's value at the block's start, if its context knows one.
    pub classes: Vec<Option<u32>>,
    /// The reads of ops that take their slots' values in one form, by position and slot, and
    /// whether unboxed. See Note [Unboxed doubles].
    pub forms: Vec<(usize, usize, bool)>,
}

/// Instruction `r`'s position before it runs. See Note [Instruction halves].
pub const fn before(r: usize) -> usize {
    2 * r
}

/// Instruction `r`'s position after it runs. See Note [Instruction halves].
pub const fn after(r: usize) -> usize {
    2 * r + 1
}

impl Block {
    /// Its events but the splits, each at the position of its half. See Note [Instruction halves].
    pub fn placed(&self) -> impl Iterator<Item = (usize, &Event)> + '_ {
        let mut at = 0;
        self.events.iter().filter_map(move |event| match event {
            Event::Split => {
                at += 1;
                None
            }
            event => Some((at, event)),
        })
    }

    /// How many positions its instructions' halves take.
    pub fn positions(&self) -> usize {
        self.events.iter().filter(|event| matches!(event, Event::Split)).count()
    }
}

pub use crate::window::Slots;

/// A region's blocks, the entry at index 0, with the edges between them.
pub struct Region {
    pub blocks: Vec<Block>,
    succs: Vec<SmallVec<[usize; 2]>>,
    preds: Vec<SmallVec<[usize; 2]>>,
    /// Blocks in postorder of the depth-first walk from the entry.
    postorder: Vec<usize>,
    /// The edges of that walk into a block still on its stack, from latch to header. See Note
    /// [Loops].
    back: Vec<(usize, usize)>,
}

impl Region {
    /// The region of `blocks`, each reachable from the first.
    pub fn new(blocks: Vec<Block>) -> Region {
        let n = blocks.len();
        let mut succs: Vec<SmallVec<[usize; 2]>> = vec![SmallVec::new(); n];
        for (b, block) in blocks.iter().enumerate() {
            assert!(matches!(block.events.last(), None | Some(Event::Split)) && block.positions() % 2 == 0, "block {b}'s instructions have two halves each");
            for (at, event) in block.placed() {
                let runs = at % 2 == 0;
                match *event {
                    Event::Write(_) => assert!(!runs, "block {b}: a write before its instruction runs, at {at}"),
                    Event::Read(_) | Event::Flush | Event::Edge(_) | Event::Exit(_) => assert!(runs, "block {b}: {event:?} after its instruction runs, at {at}"),
                    Event::Kill(_) => assert!(runs && at > 0, "block {b}: a kill on its first instruction, or after an instruction runs, at {at}"),
                    Event::Leave | Event::Split => {}
                }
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
        let (mut visited, mut on_stack) = (vec![false; n], vec![false; n]);
        let mut postorder = Vec::with_capacity(n);
        let mut back = Vec::new();
        let mut stack = vec![(0, 0)];
        (visited[0], on_stack[0]) = (true, true);
        while let Some((b, next)) = stack.last_mut() {
            let b = *b;
            match succs[b].get(*next).copied() {
                Some(target) => {
                    *next += 1;
                    if on_stack[target] {
                        back.push((b, target));
                    } else if !visited[target] {
                        (visited[target], on_stack[target]) = (true, true);
                        stack.push((target, 0));
                    }
                }
                None => {
                    on_stack[b] = false;
                    postorder.push(b);
                    stack.pop();
                }
            }
        }
        assert_eq!(postorder.len(), n, "every block reachable from the entry");
        Region { blocks, succs, preds, postorder, back }
    }

    pub fn succs(&self, b: usize) -> &[usize] {
        &self.succs[b]
    }

    pub fn postorder(&self) -> &[usize] {
        &self.postorder
    }
}

/// How a region is partitioned into traces. See docs/trace-register-allocation.md.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Policy {
    /// Every block its own trace, allocated in postorder.
    SingleBlock,
    /// Start at the most frequent block whose predecessors are all in traces, else the most
    /// frequent block not in a trace, which is the entry at first, and append the most frequent
    /// successor while it isn't in a trace. See Note [Most frequent edge].
    Unidirectional,
    /// Start at the most frequent block not in a trace, prepend its most frequent predecessor
    /// while it isn't in a trace, then append as `Unidirectional`.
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
// one can't extend it, being in a trace already. An edge's frequency is how often it ran recently (Note [Edge counts]). Among
// equally frequent neighbours, one that can extend the trace comes first, then
// the lowest id.
//
// A block the interpreter never entered is a trace of its own. The region
// compiles it only so that the code reaching it has somewhere to bail out: it
// was specialized ahead of running, so a discovery thunk in it is unforced.
// Taken into a trace, it would have the trace planned through code that
// hasn't run, and its thunk is a hot exit if it turns out to be the way on.

// Note [Loops]
// ~~~~~~~~~~~~
// A loop's back edge is an edge of the depth-first walk of the region from its
// entry into a block still on the walk's stack. That block is the loop's
// header, whichever traces the edge and the header are in.
//
// A loop's header is entered with the slots its back edges may bring written
// since the last flush written, and no others. The back edges then store
// nothing, and every other edge into the header stores the rest once, rather
// than the loop on every way round. The header holds the values read along each
// back edge's trace up to where the edge leaves it. On the header's own trace
// those are read from the header's start. A back edge on another trace is
// reached along the header's trace from its start and then along the edge's
// own trace from that trace's start: there, a value the trace starts with
// stands for the value its slot names at the header's start, if the header
// observes the slot. One it doesn't is dead there, and no edge into the header
// need bring it.
// A loop's header is exposed to other regions as the region's entry is (Note
// [Exposed blocks]).

// Note [Value numbering]
// ~~~~~~~~~~~~~~~~~~~~~~
// The window holds values, which stack slots name: several slots may name one
// value, which one register holds. A trace's blocks, each up to its jump into
// the next, are one run of events, along which each slot the region names
// names a value from the trace's start to its end, whether or not the trace
// touches it, so that a trace goes on with the window of the edge into it. A renaming of the slot ends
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

// Note [Window liveness]
// ~~~~~~~~~~~~~~~~~~~~~~
// A value is live where the code needs it, from a register or from its stack
// home: at a read of a slot naming it; at a store of the window, at an exit, a
// thunk or a flush, while a slot naming it may be dirty, written since the last
// flush along some path; at an edge leaving its line into a block a slot naming
// it is live into; and at its line's jump into a cold path it is live along. The
// region's entry may be entered with slots dirty, as the window of a thunk
// linked into it has them (Note [Thunk stitching]).
// A slot is live into a block if the value naming it at the block's start is
// live there or after along its trace, so liveness crosses from one trace to
// another only by the edges between them.
//
// A value is worth its register where holding it there saves a load: at a read
// of a slot naming it, and at its line's jump into a cold path that reads it.
// A value is live wherever it is worth its register. The allocator adds the
// jumps into blocks whose entries it has planned (Note [Window allocation]).
//
// A slot's stack home is observed from a block's start if something may read it
// before the slot is written: a read of the slot, a store of the window, an op
// setting a cell that may be the home, or an edge into a block observing it. A
// block entered with a dirty value of a slot it doesn't observe writes the slot
// before anything sees the value, so the edge drops the value instead of storing
// it.
//
// A value's stack home is read where a slot naming it is read, which reloads it
// if no register holds it then; where the stack is read while a slot names it;
// where a jump goes into a block observing a slot naming it; and where its line
// jumps into a cold path along which its home is read. A dirty value is stored
// where it loses its register only with such a read ahead, so one whose slots
// are rewritten before anything observes them is let go. A return writes the
// slots above its caller's top with values that are never live, the callee's
// dead frame: no register holds them and nothing stores them.

/// Items by value and line, each value's items on a line in order: a sorted run of them per value
/// and line, found by its key.
#[derive(Debug, Clone)]
pub struct Grouped<T> {
    keys: Vec<(u32, usize)>,
    starts: Vec<usize>,
    items: Vec<T>,
}

impl<T: Ord> Grouped<T> {
    fn new(mut facts: Vec<((u32, usize), T)>) -> Self {
        facts.sort_unstable();
        facts.dedup();
        let (mut keys, mut starts, mut items) = (Vec::new(), Vec::new(), Vec::with_capacity(facts.len()));
        for (key, item) in facts {
            if keys.last() != Some(&key) {
                keys.push(key);
                starts.push(items.len());
            }
            items.push(item);
        }
        Grouped { keys, starts, items }
    }

    /// The items of `value` on `line`, in order.
    pub fn get(&self, value: u32, line: usize) -> &[T] {
        match self.keys.binary_search(&(value, line)) {
            Ok(group) => &self.items[self.starts[group]..self.starts.get(group + 1).copied().unwrap_or(self.items.len())],
            Err(_) => &[],
        }
    }
}

/// What a region's traces do, from their dataflow: where each block's trace goes on, the values
/// its slots name, and where each is live, worth a register, written and observed. See Notes [Value numbering] and
/// [Window liveness].
pub struct HotPath {
    /// The block each block goes on into along its trace.
    pub next: Vec<Option<usize>>,
    /// The residual of each block's last jump to the block it goes on into.
    pub jumps: Vec<Option<usize>>,
    /// The residual of each trace's last jump, by its last block, and the block it goes into.
    pub last_jumps: Vec<Option<(usize, usize)>>,
    pub numbers: Vec<Vec<Number>>,
    /// The slots each block may be entered with written since the last flush, along any edge into
    /// it, or for a loop's header along its back edges. See Note [Window liveness] and Note [Loops].
    pub stale: Vec<Slots>,
    /// The slots whose stack homes each block may read from its start before it writes them. See
    /// Note [Window liveness].
    pub observed: Vec<Slots>,
    /// Whether each block is a loop's header. See Note [Loops].
    pub headers: Vec<bool>,
    /// The values the loops each header heads read along them. See Note [Loops].
    pub loop_reads: Vec<Vec<u32>>,
    /// Where each value is live along each line it is on, by its number and the line, in order, as
    /// places on the line: a block's place on it, and a half residual, `2 * r` before residual `r`
    /// and `2 * r + 1` after it. A trace's line is the trace's index, and a block's cold path the
    /// count of traces and the block's index. See Note [Window liveness].
    pub live: Grouped<(usize, usize)>,
    /// Where each value is worth its register along each line it is on, as `live` has them, which
    /// rank the values a register is given up by. See Note [Window liveness].
    pub worth: Grouped<(usize, usize)>,
    /// Where each value is live at edges leaving each line it is on, as `live` has them: into a
    /// block it is live into, or into a block compiled already whose window holds it.
    pub live_off: Grouped<(usize, usize)>,
    /// Where ops read each value along each line it is on in one form, as `live` has them, and
    /// whether unboxed.
    pub forms: Grouped<((usize, usize), bool)>,
    /// Where along each line it is on each value's stack home is read last, as `live` has
    /// places: the last of the value's items. See Note [Window liveness].
    pub home_reads: Grouped<(usize, usize)>,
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
    /// The position it starts at. See Note [Instruction halves].
    pub start: usize,
    /// Its last position, or the block's count of positions for one named to the block's end.
    pub last: usize,
    /// The value's number: the lowest of those it is one value with.
    pub value: u32,
    /// Whether a kill begins it: it is never live.
    pub dead: bool,
}

/// What a block's slots name at one of its positions.
#[derive(Debug, Clone, Copy)]
pub struct At<'a> {
    pub numbers: &'a [Number],
    pub at: usize,
}

impl<'a> At<'a> {
    /// Each slot with a value here, and the value.
    pub fn values(self) -> impl Iterator<Item = (usize, u32)> + 'a {
        self.numbers.iter().filter(move |number| number.start <= self.at && self.at <= number.last).map(|number| (number.slot, number.value))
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

/// The aggregate of where a value that begins at `from` ends along its line: its slot's first cut
/// at or after `from`, else the line's last position `last`.
fn cut_after<'a, Cuts: Iterator<Item = (&'a (usize, usize),)>>(from: (usize, usize), last: (usize, usize)) -> impl Fn(Cuts) -> std::option::IntoIter<(usize, usize)> {
    move |cuts| Some(cuts.map(|(&at,)| at).filter(|&at| at >= from).min().unwrap_or(last)).into_iter()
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
    #![measure_rule_times]
    /// The slots that may be written since the last flush at each block's start, along any edge
    /// into it, or into a loop's header along its back edges alone: every other edge into a header
    /// stores the rest. See Notes [Window liveness] and [Loops].
    struct DirtyProgram;

    relation edge(BlockId, BlockId);
    relation events(BlockId, usize);
    relation write(BlockId, usize, usize);
    relation kill(BlockId, usize, usize);
    relation flush(BlockId, usize);
    relation back(BlockId, BlockId);
    relation header(BlockId);
    relation entering(BlockId, Slots);

    // The slots a block leaves written after its last flush. A slot whose last write is a kill
    // leaves the block dead, not written.
    relation final_flush(BlockId, usize);
    final_flush(*b, f) <-- flush(b, _), agg f = max(i) in flush(b, i);
    relation last_write_at(BlockId, usize, usize);
    last_write_at(*b, *slot, last) <-- write(b, _, slot), agg last = max(i) in write(b, i, slot);
    lattice killed_at_end(BlockId, Slots);
    killed_at_end(*b, Slots::default()) <-- events(b, _);
    killed_at_end(*b, Slots::of(*slot)) <-- last_write_at(b, slot, last), kill(b, last, slot);
    lattice written_after_flush(BlockId, Slots);
    written_after_flush(*b, Slots::of(*slot)) <-- last_write_at(b, slot, last), !kill(b, last, slot), final_flush(b, f), if last > f;
    written_after_flush(*b, Slots::of(*slot)) <-- last_write_at(b, slot, last), !kill(b, last, slot), !final_flush(b, _);

    // An edge brings its target what its block writes after its last flush and, without one, what
    // the block is entered with but doesn't kill last.
    relation enters(BlockId, BlockId);
    enters(*b, *n) <-- edge(b, n), !header(n);
    enters(*b, *h) <-- back(b, h);
    lattice dirty_start(BlockId, Slots);
    dirty_start(*b, *slots) <-- entering(b, slots), !header(b);
    dirty_start(*n, *slots) <-- enters(b, n), written_after_flush(b, slots);
    dirty_start(*n, slots.without(killed)) <-- enters(b, n), dirty_start(b, slots), !final_flush(b, _), killed_at_end(b, killed);
}

ascent::ascent! {
    #![measure_rule_times]
    /// What a region's traces do, over the blocks' events by their index. See Notes [Value
    /// numbering] and [Window liveness].
    struct HotPathProgram;

    relation edge(BlockId, BlockId, u64);
    // Each trace's blocks, by their position in it.
    relation trace(usize, usize, BlockId);
    // Each block's count of positions, and its events, at theirs. See Note [Instruction halves].
    relation events(BlockId, usize);
    relation event_at(BlockId, usize);
    relation read(BlockId, usize, usize);
    relation write(BlockId, usize, usize);
    // The writes of values that are never live.
    relation kill(BlockId, usize, usize);
    relation flush(BlockId, usize);
    relation jump(BlockId, usize, BlockId);
    relation exit(BlockId, usize, Slots);
    // A thunk the code may leave through, storing the window.
    relation leave(BlockId, usize);

    // Each block goes on into its trace's next block.
    relation step(BlockId, BlockId);
    step(*b, *n) <-- trace(t, at, b), let after = *at + 1, trace(t, after, n);

    // A block goes on at its last jump into the block it goes on into.
    relation end(BlockId, usize);
    end(*b, e) <-- step(b, n), agg e = max(i) in jump(b, i, n);
    // The values each block's slots name. See Note [Value numbering].
    relation copy(BlockId, usize, usize, usize);
    relation class(BlockId, usize, u32);
    relation touched(BlockId, usize);
    touched(*b, *slot) <-- read(b, _, slot);
    touched(*b, *slot) <-- write(b, i, slot), !kill(b, i, slot);
    touched(*b, slot) <-- exit(b, _, slots), for slot in slots.iter();
    // Every line names values for every slot the region names, so that a trace goes on with the
    // window of the edge into it. A kill alone doesn't name its slot, as nothing reads its value.
    relation named(usize);
    named(*slot) <-- touched(_, slot);
    named(slot) <-- entering(_, slots), for slot in slots.iter();
    // The positions after which a slot names a new value: the one before a write or a kill, and a
    // flush, after which every slot does. See Note [Instruction halves].
    relation renamed(BlockId, usize, usize);
    renamed(*b, *slot, *i - 1) <-- write(b, i, slot), named(slot);
    renamed(*b, *slot, *i) <-- flush(b, i), named(slot);
    // The positions before which a block's are on its trace: up to its jump into the next block of
    // its trace, or all of the trace's last block's.
    relation limit(BlockId, usize);
    limit(*b, *e + 1) <-- step(b, _), end(b, e);
    limit(*b, *count) <-- trace(_, _, b), !step(b, _), events(b, count);
    // The blocks with events after their jump into the next block of their trace: a cold path.
    relation tail(BlockId);
    tail(*b) <-- step(b, _), limit(b, l), event_at(b, i), if i >= l;
    // Each block's positions on a line, from `lo` up to `hi`, at its place `k` on the line: on its
    // trace up to its limit, on its own cold path after it.
    relation span(Line, BlockId, usize, usize, usize);
    span(Line::Trace(*t), *b, *k, 0, *l) <-- trace(t, k, b), limit(b, l);
    span(Line::Cold(*b), *b, *k, *l, *count) <-- tail(b), trace(_, k, b), limit(b, l), events(b, count);
    // A line's first and last positions.
    relation bounds(Line, (usize, usize), (usize, usize));
    bounds(Line::Trace(*t), (0, 0), (*k, *l)) <-- trace(t, k, b), !step(b, _), limit(b, l);
    bounds(Line::Cold(*b), (*k, *l), (*k, *count)) <-- tail(b), trace(_, k, b), limit(b, l), events(b, count);
    // The slots naming values along a line.
    relation lined(Line, usize);
    lined(*line, *slot) <-- span(line, _, _, _, _), named(slot);
    // A renaming on a line, at its position there.
    relation cut(Line, usize, (usize, usize));
    cut(*line, *slot, (*k, *i)) <-- span(line, b, k, lo, hi), renamed(b, slot, i), if lo <= i && i < hi;
    // Every slot, at a block's jump into the next block of its trace, unless that jump alone
    // enters it. See Note [Value numbering].
    relation handed(Line, usize, (usize, usize));
    handed(Line::Trace(*t), *slot, (*k, *e)) <-- trace(t, k, b), step(b, n), !entered_by(n, b), end(b, e), lined(Line::Trace(*t), slot);
    // And the slots the next block's context joins to others, whatever enters it: the class may hold
    // on that edge alone, as one a branch learns does.
    handed(Line::Trace(*t), *slot, (*k, *e)) <-- trace(t, k, b), step(b, n), shares(n, slot), end(b, e), lined(Line::Trace(*t), slot);
    relation shares(BlockId, usize);
    shares(*b, *slot) <-- class(b, slot, c), class(b, other, c), if other != slot;
    cut(*line, *slot, *at) <-- handed(line, slot, at);
    // Each value, by its number: a new one at a trace's start or after a cut, in rules that read
    // only relations the numbering doesn't make, so that each value is numbered once. A cold path
    // starts with the values its trace's slots name at its block's jump into the next.
    relation begins(Line, usize, (usize, usize), u32);
    begins(Line::Trace(*t), *slot, (0, 0), fresh()) <-- trace(t, 0, _), named(slot);
    begins(*line, *slot, (at.0, at.1 + 1), fresh()) <-- cut(line, slot, at);
    // Where on its trace the value each slot names at a block's jump into its cold path begins.
    lattice cold_from(BlockId, usize, (usize, usize));
    cold_from(*b, *slot, *from) <-- trace(t, k, b), step(b, _), limit(b, l), lined(Line::Cold(*b), slot),
        begins(Line::Trace(*t), slot, from, _), if *from <= (*k, *l - 1);
    // Each value along a line, by the slot naming it, its first position there, its number, and
    // its last position: the slot's next cut, else the line's end. A trace's start or a cut begins
    // one, and a cold path starts with the value each slot names on its trace at its block's jump
    // into the next.
    relation run(Line, usize, (usize, usize), u32, (usize, usize));
    run(*line, *slot, *from, *value, end) <-- begins(line, slot, from, value), bounds(line, _, last),
        agg end = (cut_after(*from, *last))(at) in cut(line, slot, at);
    run(cold, *slot, start, *value, end) <-- cold_from(b, slot, from), trace(t, k, b), limit(b, l),
        begins(Line::Trace(*t), slot, from, value), let cold = Line::Cold(*b), let start = (*k, *l), bounds(cold, _, last),
        agg end = (cut_after(start, *last))(at) in cut(cold, slot, at);
    // The values a copy joins, and those the slots of a class name at a block's start, are one,
    // known by the lowest of their numbers.
    lattice value(u32, Dual<u32>);
    value(*value, Dual(*value)) <-- begins(_, _, _, value);
    value(*ours, *first) <-- class(b, slot, class), trace(t, k, b), let line = Line::Trace(*t), let start = (*k, 0),
        run(line, slot, f, ours, l), if *f <= start && start <= *l, class(b, other, class), run(line, other, g, theirs, m), if *g <= start && start <= *m,
        value(theirs, first);
    relation joined(u32, u32);
    joined(*output, *input) <-- copy(b, i, from, to), span(line, b, k, lo, hi), if lo <= i && i < hi, run(line, to, (*k, *i), output, _),
        let read = (*k, *i - 1), run(line, from, f, input, l), if *f <= read && read <= *l;
    // A block one jump enters, from inside the region alone, starts with the values its slots
    // name at the jump.
    relation entry(BlockId);
    relation jumps_into(BlockId, usize);
    jumps_into(*n, c) <-- events(n, _), agg c = count() in jump(_, _, n);
    relation entered_once(BlockId, BlockId, usize);
    entered_once(*n, *b, *i) <-- jumps_into(n, c), if *c == 1, jump(b, i, n), !header(n), !entry(n);
    relation entered_by(BlockId, BlockId);
    entered_by(*n, *b) <-- entered_once(n, b, _);
    joined(*ours, *theirs) <-- entered_once(n, b, i), named(slot), !shares(n, slot), trace(t, kn, n), let start = (*kn, 0),
        run(Line::Trace(*t), slot, f, ours, l), if *f <= start && start <= *l, span(line, b, k, lo, hi), if lo <= i && i < hi, let at = (*k, *i),
        run(line, slot, g, theirs, m), if *g <= at && at <= *m;
    value(*output, *first) <-- joined(output, input), value(input, first);
    value(*input, *first) <-- joined(output, input), value(output, first);
    // The region's loops, by their back edges from latch to header. See Note [Loops].
    relation back(BlockId, BlockId);
    relation header(BlockId);
    relation entering(BlockId, Slots);
    // The slots that may be written since the last flush at each block's start, as `DirtyProgram`
    // finds them.
    relation dirty_start(BlockId, Slots);

    // The slots whose stack homes may be read from each block's start before they are written.
    // See Note [Window liveness].
    relation writes_slot(BlockId, usize);
    writes_slot(*b, *slot) <-- write(b, _, slot);
    relation first_write_at(BlockId, usize, usize);
    first_write_at(*b, *slot, first) <-- writes_slot(b, slot), agg first = min(i) in write(b, i, slot);
    // The slots a block writes up to each of its stores and jumps.
    lattice written_by(BlockId, usize, Slots);
    written_by(*b, *i, Slots::default()) <-- reads_stack(b, i);
    written_by(*b, *i, Slots::default()) <-- jump(b, i, _);
    written_by(*b, *i, Slots::of(*slot)) <-- written_by(b, i, _), write(b, k, slot), if k <= i;
    lattice observed(BlockId, Slots);
    observed(*b, Slots::of(*slot)) <-- read(b, _, slot), !writes_slot(b, slot);
    observed(*b, Slots::of(*slot)) <-- read(b, i, slot), first_write_at(b, slot, first), if i < first;
    observed(*b, Slots::every().without(written)) <-- reads_stack(b, i), written_by(b, i, written);
    observed(*b, slots.without(written)) <-- jump(b, i, n), observed(n, slots), written_by(b, i, written);
    // A position that may read every slot's stack home, an exit, a bailout or a flush, and the
    // slots that may be dirty there: written up to it in its block since a flush, or dirty at the
    // block's start with no flush before it.
    relation reads_stack(BlockId, usize);
    reads_stack(*b, *i) <-- exit(b, i, _);
    reads_stack(*b, *i) <-- leave(b, i);
    reads_stack(*b, *i) <-- flush(b, i);
    relation flush_before(BlockId, usize, usize);
    flush_before(*b, *i, *j) <-- reads_stack(b, i), flush(b, j), if j < i;
    relation last_flush_before(BlockId, usize, usize);
    last_flush_before(*b, *i, f) <-- reads_stack(b, i), agg f = max(j) in flush_before(b, i, j);
    relation dirty_at(BlockId, usize, usize);
    dirty_at(*b, *i, *slot) <-- reads_stack(b, i), write(b, j, slot), if j <= i, last_flush_before(b, i, f), if j > f;
    dirty_at(*b, *i, *slot) <-- reads_stack(b, i), write(b, j, slot), if j <= i, !flush_before(b, i, _);
    dirty_at(*b, *i, slot) <-- reads_stack(b, i), !flush_before(b, i, _), dirty_start(b, slots), for slot in slots.iter();
    // A trace's last jump is its last block's last jump to the block it would go on into: the
    // trace's own code, as its jumps into its next blocks are.
    relation way_on(BlockId, BlockId);
    relation last_jump(BlockId, usize, BlockId);
    last_jump(*b, e, *s) <-- way_on(b, s), agg e = max(i) in jump(b, i, s);
    // An edge leaving its block's line: any but the jump into the next block of its trace, and its
    // trace's last jump.
    relation crossing(BlockId, usize, BlockId);
    crossing(*b, *i, *t) <-- jump(b, i, t), !step(b, t), !last_jump(b, i, t);
    crossing(*b, *i, *t) <-- jump(b, i, t), step(b, t), end(b, e), if i != e;
    // The blocks an edge from another trace enters.
    relation entered_across(BlockId);
    entered_across(*t) <-- crossing(_, _, t);
    entered_across(*t) <-- last_jump(_, _, t);
    // Where each value is live along a line it is on: where it is read there; where the window is
    // stored while a slot naming it may be dirty; and where its line jumps into a cold path it is
    // live along. Apart from those, where an edge leaves the line into a block it is live into, or
    // into a block compiled already whose window holds a slot naming it. A block wants the value a
    // slot names at its start if it is live there or after along the block's trace. See Note
    // [Window liveness].
    relation live_at(u32, Line, (usize, usize));
    // The last place along each line each value is live, live at an edge leaving it, and worth its
    // register: whether it is anywhere after a place is whether its last place is.
    lattice last_live(u32, Line, (usize, usize));
    last_live(*value, *line, *at) <-- live_at(value, line, at);
    lattice last_live_off(u32, Line, (usize, usize));
    last_live_off(*value, *line, *at) <-- live_off(value, line, at);
    lattice last_worth(u32, Line, (usize, usize));
    last_worth(*value, *line, *at) <-- worth_at(value, line, at);
    // Where each value is worth its register along a line it is on, which holding it there saves a
    // load for: where a slot naming it is read; and where its line jumps into a cold path that
    // reads it.
    relation worth_at(u32, Line, (usize, usize));
    live_at(*value, *line, *at) <-- worth_at(value, line, at);
    relation live_off(u32, Line, (usize, usize));
    // Where each value is read along a line it is on by an op taking it in one form, and whether
    // unboxed.
    relation read_in(BlockId, usize, usize, bool);
    relation read_form(u32, Line, (usize, usize), bool);
    read_form(*value, *line, (*k, *i), *unboxed) <-- read_in(b, i, slot, unboxed), span(line, b, k, lo, hi), if lo <= i && i < hi,
        run(line, slot, from, value, to), if *from <= (*k, *i) && (*k, *i) <= *to;
    worth_at(*value, *line, (*k, *i)) <-- read(b, i, slot), span(line, b, k, lo, hi), if lo <= i && i < hi,
        run(line, slot, from, value, to), if *from <= (*k, *i) && (*k, *i) <= *to;
    live_at(*value, *line, (*k, *i)) <-- dirty_at(b, i, slot), span(line, b, k, lo, hi), if lo <= i && i < hi,
        run(line, slot, from, value, to), if *from <= (*k, *i) && (*k, *i) <= *to, !born_dead(value);
    // The slots whose values at the start of a block an edge from another trace enters are live
    // there or after along its trace.
    relation live_into(BlockId, usize);
    live_into(*t, *slot) <-- entered_across(t), trace(tr, k, t), let line = Line::Trace(*tr), named(slot), let start = (*k, 0),
        run(line, slot, from, value, to), if *from <= start && start <= *to, last_live(value, line, at), if *at >= start;
    live_into(*t, *slot) <-- entered_across(t), trace(tr, k, t), let line = Line::Trace(*tr), named(slot), let start = (*k, 0),
        run(line, slot, from, value, to), if *from <= start && start <= *to, last_live_off(value, line, at), if *at >= start;
    live_off(*value, *line, (*k, *i)) <-- crossing(b, i, t), live_into(t, slot), span(line, b, k, lo, hi), if lo <= i && i < hi,
        run(line, slot, from, value, to), if *from <= (*k, *i) && (*k, *i) <= *to;
    live_at(*value, *line, (*k, *i)) <-- last_jump(b, i, t), live_into(t, slot), span(line, b, k, lo, hi), if lo <= i && i < hi,
        run(line, slot, from, value, to), if *from <= (*k, *i) && (*k, *i) <= *to;
    live_off(*value, *line, (*k, *i)) <-- exit(b, i, slots), for slot in slots.iter(), span(line, b, k, lo, hi), if lo <= i && i < hi,
        run(line, slot, from, value, to), if *from <= (*k, *i) && (*k, *i) <= *to;
    live_at(*value, line, (*k, *e)) <-- run(cold, _, from, value, _), if let Line::Cold(b) = cold, bounds(cold, first, _), if from == first,
        live_at(value, cold, _), trace(t, k, b), end(b, e), let line = Line::Trace(*t);
    worth_at(*value, line, (*k, *e)) <-- run(cold, _, from, value, _), if let Line::Cold(b) = cold, bounds(cold, first, _), if from == first,
        worth_at(value, cold, _), trace(t, k, b), end(b, e), let line = Line::Trace(*t);
    // A value a trace's jump hands on into its next block, which starts the slot with a value of
    // its own, is live and worth its register at the jump, or live at an edge leaving the line,
    // where that value is along the line after: the jump carries it on in its register.
    live_at(*old, *line, *at) <-- handed(line, slot, at), run(line, slot, (at.0, at.1 + 1), new, _), last_live(new, line, later), if *later > *at,
        run(line, slot, from, old, to), if *from <= *at && *at <= *to;
    live_off(*old, *line, *at) <-- handed(line, slot, at), run(line, slot, (at.0, at.1 + 1), new, _), last_live_off(new, line, later), if *later > *at,
        run(line, slot, from, old, to), if *from <= *at && *at <= *to;
    worth_at(*old, *line, *at) <-- handed(line, slot, at), run(line, slot, (at.0, at.1 + 1), new, _), last_worth(new, line, later), if *later > *at,
        run(line, slot, from, old, to), if *from <= *at && *at <= *to;
    // Where along its block's trace each back edge leaves it: at its jump, or at the jump into its
    // block's cold path, where the cold path's reads are.
    relation back_at(BlockId, usize, (usize, usize));
    back_at(*h, *t, (*k, *i)) <-- back(b, h), jump(b, i, h), trace(t, k, b), span(Line::Trace(*t), b, k, lo, hi), if lo <= i && i < hi;
    back_at(*h, *t, (*k, *e)) <-- back(b, h), jump(b, i, h), trace(t, k, b), limit(b, l), if i >= l, end(b, e);
    // The values each loop reads along its back edges' traces, which its header holds. See Note
    // [Loops].
    relation loop_read(BlockId, u32);
    loop_read(*h, *value) <-- back_at(h, t, at), trace(th, kh, h), if th == t && (*kh, 0) <= *at, worth_at(value, Line::Trace(*t), r),
        if (*kh, 0) <= *r && *r <= *at;
    loop_read(*h, *value) <-- back_at(h, t, at), trace(th, kh, h), if th != t || (*kh, 0) > *at, worth_at(value, Line::Trace(*th), r),
        if *r >= (*kh, 0);
    loop_read(*h, *ours) <-- back_at(h, t, at), trace(th, kh, h), if th != t || (*kh, 0) > *at, worth_at(value, Line::Trace(*t), r), if *r <= *at,
        run(Line::Trace(*t), slot, (0, 0), value, _), observed(h, seen), if seen.contains(*slot), let start = (*kh, 0),
        run(Line::Trace(*th), slot, f, ours, l), if *f <= start && start <= *l;

    // The values a kill begins, which are never live.
    relation born_dead(u32);
    born_dead(*value) <-- kill(b, i, slot), span(line, b, k, lo, hi), if lo <= i && i < hi, let at = (*k, *i),
        begins(line, slot, from, value), if *from == at;
    // The last place along each line it is on that each value's stack home is read. See Note
    // [Window liveness].
    lattice home_read(u32, Line, (usize, usize));
    home_read(*value, *line, (*k, *i)) <-- read(b, i, slot), span(line, b, k, lo, hi), if lo <= i && i < hi,
        run(line, slot, from, value, to), if *from <= (*k, *i) && (*k, *i) <= *to;
    home_read(*value, *line, (*k, *i)) <-- reads_stack(b, i), span(line, b, k, lo, hi), if lo <= i && i < hi, named(slot),
        run(line, slot, from, value, to), if *from <= (*k, *i) && (*k, *i) <= *to, !born_dead(value);
    home_read(*value, *line, (*k, *i)) <-- jump(b, i, t), observed(t, seen), span(line, b, k, lo, hi), if lo <= i && i < hi,
        named(slot), if seen.contains(*slot), run(line, slot, from, value, to), if *from <= (*k, *i) && (*k, *i) <= *to;
    home_read(*value, line, (*k, *e)) <-- run(cold, _, from, value, _), if let Line::Cold(b) = cold, bounds(cold, first, _), if from == first,
        home_read(value, cold, _), trace(t, k, b), end(b, e), let line = Line::Trace(*t);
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

    /// Block `b`'s most frequent successor, and among equally frequent ones the lowest id: the
    /// block a trace ending at `b` would go on into, if it could extend the trace.
    fn way_on(&self, b: usize) -> Option<usize> {
        self.succs[b].iter().copied().min_by_key(|&s| (std::cmp::Reverse(self.edge(b, s)), self.blocks[s].id))
    }

    /// The region's traces, in the order they are allocated.
    pub fn traces(&self, policy: Policy) -> Vec<Vec<usize>> {
        let n = self.blocks.len();
        // The hottest block first, and among equally hot ones the lowest id.
        let hotter = |b: usize| (self.blocks[b].weight, std::cmp::Reverse(self.blocks[b].id), b);
        let mut placed = vec![false; n];
        let mut traces: Vec<Vec<usize>> = Vec::new();
        if policy == Policy::SingleBlock {
            return self.postorder.iter().map(|&b| vec![b]).collect();
        }
        // Every block, and the blocks whose predecessors are all placed, hottest first. A block
        // already placed is skipped when it is popped.
        let mut every: BinaryHeap<_> = (0..n).map(hotter).collect();
        let mut ready = BinaryHeap::new();
        let mut unplaced_preds: Vec<usize> = (0..n).map(|b| self.preds[b].len()).collect();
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
                let prepends = |placed: &[bool], head: usize, p: usize| !placed[p] && self.blocks[p].ran && self.blocks[head].ran;
                let mut head = start;
                while let Some(p) = self.preds[head]
                    .iter()
                    .copied()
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
                !placed[s] && self.blocks[last].ran && self.blocks[s].ran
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

    /// What `traces` do, the region entered with the slots `entering` dirty. See Notes [Value
    /// numbering] and [Window liveness].
    pub fn hot_path(&self, traces: &[Vec<usize>], entering: &Slots) -> HotPath {
        let n = self.blocks.len();
        let id = |b: usize| BlockId(self.blocks[b].id);
        let index: HashMap<BlockId, usize, FxBuildHasher> = (0..n).map(|b| (id(b), b)).collect();
        let mut program = HotPathProgram::default();
        for (b, block) in self.blocks.iter().enumerate() {
            program.edge.extend(self.succs[b].iter().map(|&s| (id(b), id(s), self.edge(b, s))));
            program.events.push((id(b), block.positions()));
            for (i, event) in block.placed() {
                program.event_at.push((id(b), i));
                match *event {
                    Event::Read(slot) => program.read.push((id(b), i, slot)),
                    Event::Write(slot) => program.write.push((id(b), i, slot)),
                    Event::Kill(slot) => {
                        program.write.push((id(b), i, slot));
                        program.kill.push((id(b), i, slot));
                    }
                    Event::Flush => program.flush.push((id(b), i)),
                    Event::Edge(target) => program.jump.push((id(b), i, id(target))),
                    Event::Exit(slots) => program.exit.push((id(b), i, slots)),
                    Event::Leave => program.leave.push((id(b), i)),
                    Event::Split => unreachable!("placed events are no splits"),
                }
            }
        }
        for (b, block) in self.blocks.iter().enumerate() {
            program.copy.extend(block.copies.iter().map(|&(at, from, to)| (id(b), at, from, to)));
            program.read_in.extend(block.forms.iter().map(|&(at, slot, unboxed)| (id(b), at, slot, unboxed)));
            program.class.extend(block.classes.iter().enumerate().filter_map(|(slot, class)| Some((id(b), slot, (*class)?))));
        }
        for (t, trace) in traces.iter().enumerate() {
            program.trace.extend(trace.iter().enumerate().map(|(at, &b)| (t, at, id(b))));
            let last = *trace.last().expect("a trace has a block");
            program.way_on.extend(self.way_on(last).map(|s| (id(last), id(s))));
        }
        program.back.extend(self.back.iter().map(|&(latch, header)| (id(latch), id(header))));
        program.header.extend(self.back.iter().map(|&(_, header)| (id(header),)));
        program.entering.push((id(0), *entering));
        program.entry.push((id(0),));
        let mut dirty = DirtyProgram::default();
        dirty.edge.extend(program.edge.iter().map(|&(b, n, _)| (b, n)));
        dirty.events = program.events.clone();
        dirty.write = program.write.clone();
        dirty.kill = program.kill.clone();
        dirty.flush = program.flush.clone();
        dirty.back = program.back.clone();
        dirty.header = program.header.clone();
        dirty.entering = program.entering.clone();
        dirty.run();
        #[cfg(feature = "ascent_profiling")]
        eprintln!("ascent rule times DirtyProgram\n{}{}", dirty.scc_times_summary(), dirty.relation_sizes_summary());
        program.dirty_start = dirty.dirty_start;
        NEXT_VALUE.with(|next| next.set(0));
        program.run();
        #[cfg(feature = "ascent_profiling")]
        eprintln!("ascent rule times HotPathProgram\n{}{}", program.scc_times_summary(), program.relation_sizes_summary());
        assert_eq!(NEXT_VALUE.with(Cell::get) as usize, program.begins.len(), "a value numbered more than once");
        let by_block = |facts: &[(BlockId, Slots)]| {
            let mut sets = vec![Slots::default(); n];
            for &(b, slots) in facts {
                sets[index[&b]] = slots;
            }
            sets
        };
        let mut next = vec![None; n];
        for &(b, to) in &program.step {
            next[index[&b]] = Some(index[&to]);
        }
        let mut jumps = vec![None; n];
        for &(b, at) in &program.end {
            jumps[index[&b]] = Some(at / 2);
        }
        let mut last_jumps = vec![None; n];
        for &(b, at, to) in &program.last_jump {
            last_jumps[index[&b]] = Some((at / 2, index[&to]));
        }
        let line_of = |line: &Line| match line {
            Line::Trace(t) => *t,
            Line::Cold(b) => traces.len() + index[b],
        };
        // Each value's number is its place among the values in the order of their lines, slots and
        // starts, and values joined into one are known by the lowest of their numbers.
        let mut begun: Vec<(usize, usize, (usize, usize), u32)> = program.begins.iter().map(|&(line, slot, from, value)| (line_of(&line), slot, from, value)).collect();
        begun.sort_unstable();
        // fresh() numbers the values from 0 up, so tables over them are vectors.
        let mut place = vec![u32::MAX; begun.len()];
        for (n, &(.., value)) in begun.iter().enumerate() {
            place[value as usize] = n as u32;
        }
        let mut lowest = vec![u32::MAX; begun.len()];
        for &(value, Dual(first)) in &program.value {
            lowest[first as usize] = lowest[first as usize].min(place[value as usize]);
        }
        let mut first_of = vec![u32::MAX; begun.len()];
        for &(value, Dual(first)) in &program.value {
            first_of[value as usize] = lowest[first as usize];
        }
        let dead: HashSet<u32, FxBuildHasher> = program.born_dead.iter().map(|&(value,)| value).collect();
        // Each value's part in each block of its line it reaches.
        let mut spans: HashMap<(Line, usize), (BlockId, usize, usize), FxBuildHasher> = HashMap::default();
        for &(line, b, k, lo, hi) in &program.span {
            spans.insert((line, k), (b, lo, hi));
        }
        let mut runs: HashSet<(BlockId, usize, usize), FxBuildHasher> = HashSet::default();
        let mut numbers = vec![Vec::new(); n];
        for &(line, slot, from, value, to) in &program.run {
            for k in from.0..=to.0 {
                let (b, lo, hi) = spans[&(line, k)];
                let start = if from.0 == k { from.1 } else { lo };
                let last = if to.0 == k { to.1 } else { hi - 1 };
                if start <= last {
                    assert!(runs.insert((b, slot, start)), "a run of {slot}'s positions with two values");
                    numbers[index[&b]].push(Number { slot, start, last, value: first_of[value as usize], dead: dead.contains(&value) });
                }
            }
        }
        for block in &mut numbers {
            block.sort_unstable_by_key(|number| (number.slot, number.start));
        }
        // Each value's places along each line it is on.
        let placed = |facts: &[(u32, Line, (usize, usize))]| Grouped::new(facts.iter().map(|&(value, line, at)| ((first_of[value as usize], line_of(&line)), at)).collect());
        let (live, worth, live_off, home_reads) = (placed(&program.live_at), placed(&program.worth_at), placed(&program.live_off), placed(&program.home_read));
        let forms = Grouped::new(program.read_form.iter().map(|&(value, line, at, unboxed)| ((first_of[value as usize], line_of(&line)), (at, unboxed))).collect());
        let mut headers = vec![false; n];
        for &(h,) in &program.header {
            headers[index[&h]] = true;
        }
        let mut loop_reads = vec![Vec::new(); n];
        for &(h, value) in &program.loop_read {
            loop_reads[index[&h]].push(first_of[value as usize]);
        }
        for reads in &mut loop_reads {
            reads.sort_unstable();
            reads.dedup();
        }
        let stale = by_block(&program.dirty_start);
        let observed = by_block(&program.observed);
        HotPath { next, jumps, last_jumps, numbers, stale, observed, headers, loop_reads, live, worth, live_off, forms, home_reads }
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
                    Block { events: instructions(events), weight: weight(b), weights, id: b, ran: true, ..Block::default() }
                })
                .collect(),
        )
    }

    use Event::{Edge as E, Flush as F, Kill as K, Read as R, Write as W};

    /// The events of a block whose `events` are each an instruction's: a write after it runs, any
    /// other before. See Note [Instruction halves].
    fn instructions(events: &[Event]) -> Vec<Event> {
        events
            .iter()
            .flat_map(|event| match event {
                Event::Write(_) => [Event::Split, event.clone(), Event::Split],
                _ => [event.clone(), Event::Split, Event::Split],
            })
            .collect()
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
                            region.preds[b].iter().all(|&p| edge(a, b) >= edge(p, b));
                        assert!(
                            hottest_succ || (policy == Policy::Bidirectional && hottest_pred),
                            "{policy:?}: {pair:?} doesn't follow the most frequent edge: {traces:?}"
                        );
                    }
                    // A neighbour that could have extended the trace when it
                    // ended is colder than one that couldn't.
                    let last = *trace.last().unwrap();
                    let (open, closed): (Vec<usize>, Vec<usize>) =
                        region.succs(last).iter().partition(|&&s| trace_of[s] > t && ran(last) && ran(s));
                    for s in open {
                        assert!(
                            closed.iter().any(|&c| edge(last, c) > edge(last, s)),
                            "{policy:?}: trace {t} could go on to {s}: {traces:?}"
                        );
                    }
                    if policy == Policy::Bidirectional {
                        let head = trace[0];
                        let preds = region.preds[head].iter().copied();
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
                    assert_eq!(traces[0][0], 0, "the first trace starts at the entry");
                }
            }
        }
        traces
    }

    /// A loop's header is the block an edge goes back to while the depth-first walk from the
    /// region's entry is still in it, whichever traces the edge and the header are in.
    #[test]
    fn a_loop_header_is_where_an_edge_goes_back_to() {
        // 0 -> 1 -> 2 -> 3, and 2 back to 1 on the trace's line before its jump on.
        let r = region(&[&[E(1)], &[R(5), E(2)], &[W(5), E(1), E(3)], &[]], &[]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0, 1, 2, 3]]);
        assert_eq!(r.hot_path(&traces, &Slots::default()).headers, vec![false, true, false, false]);
        // 0 -> 1 -> 3, and the colder 1 -> 2, a trace of its own, back to 1.
        let r = region(&[&[E(1)], &[R(5), E(2), E(3)], &[W(5), E(1)], &[]], &[(2, 500)]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0, 1, 3], vec![2]]);
        assert_eq!(r.hot_path(&traces, &Slots::default()).headers, vec![false, true, false, false]);
        // 0 -> 1 -> 2 and 0 -> 2: a join, not a loop.
        let r = region(&[&[E(1), E(2)], &[E(2)], &[]], &[]);
        assert_eq!(r.hot_path(&r.traces(Policy::Unidirectional), &Slots::default()).headers, vec![false; 3]);
    }

    #[test]
    fn loop_ends_its_trace_at_the_back_edge() {
        // 0 enters the loop 1 -> 2 -> 3 -> 1, which exits from 1 to 4.
        let r = region(&[&[E(1)], &[R(1), E(2), E(4)], &[W(1), E(3)], &[E(1)], &[]], &[(4, 30)]);
        let traces = check(&r, Policy::Unidirectional);
        // The trace goes on from the code entering the loop round to its back edge.
        assert_eq!(traces[0], vec![0, 1, 2, 3]);
        for policy in POLICIES {
            check(&r, policy);
        }
    }

    fn slots(of: &[usize]) -> Slots {
        let mut slots = Slots::default();
        of.iter().for_each(|&slot| slots.insert(slot));
        slots
    }

    /// A loop's header is entered written with what its back edges may bring written since the
    /// last flush, along any trace: a value only read isn't, nor one a flush stores after the
    /// write, nor one written before the loop, nor one killed after its write.
    #[test]
    fn a_loop_brings_its_header_what_it_writes() {
        let stale = |r: &Region| r.hot_path(&r.traces(Policy::Unidirectional), &Slots::default()).stale[1];
        // 0 enters the loop 1 -> 2 -> 3 -> 1: 1 reads 3, 2 reads 5, and 3 writes 5.
        assert_eq!(stale(&region(&[&[E(1)], &[R(3), E(2)], &[R(5), E(3)], &[W(5), E(1)]], &[])), slots(&[5]));
        assert_eq!(stale(&region(&[&[E(1)], &[R(3), E(2)], &[R(5), E(3)], &[W(5), F, E(1)]], &[])), Slots::default());
        // The header's own write before a flush-free way round counts.
        assert_eq!(stale(&region(&[&[E(1)], &[W(5), R(2), E(2)], &[R(5), E(1)]], &[])), slots(&[5]));
        // 1 -> 2 -> 1 along the trace, and 6, which the colder 3, a trace of its own, writes on its
        // way back, but not 7, which 0 writes.
        assert_eq!(stale(&region(&[&[W(7), E(1)], &[R(3), E(2), E(3)], &[W(5), E(1)], &[W(6), E(1)]], &[(3, 1)])), slots(&[5, 6]));
        // Nor 7 when the loop reads it.
        assert_eq!(stale(&region(&[&[W(7), E(1)], &[R(7), E(2)], &[W(5), E(1)]], &[])), slots(&[5]));
        // Nor 8, which a return kills after the loop writes it, in the block writing it or after.
        assert_eq!(stale(&region(&[&[E(1)], &[R(3), E(2)], &[W(8), W(5), K(8), E(1)]], &[])), slots(&[5]));
        assert_eq!(stale(&region(&[&[E(1)], &[W(8), W(5), E(2)], &[R(5), K(8), E(1)]], &[])), slots(&[5]));
    }

    /// A loop's header holds what the loop reads along each of its back edges' traces: on its own
    /// trace from its start up to the back edge; for a back edge on another trace, along its own
    /// trace from its start, and along the other from that trace's start, as the slot naming it
    /// there names a value at the header's start.
    #[test]
    fn a_loop_header_holds_what_its_back_edges_traces_read() {
        let start = |hot: &HotPath, b: usize, slot: usize| hot.numbers[b].iter().find(|number| number.slot == slot && number.start == 0).expect("a value").value;
        // 0 -> 1 -> 3, which reads 5 and 7, and the colder 1 -> 2, a trace of its own, which reads 4
        // and back to 1.
        let r = region(&[&[E(1)], &[R(5), E(2), E(3)], &[R(4), W(6), E(1)], &[R(7)]], &[(2, 500)]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0, 1, 3], vec![2]]);
        let hot = r.hot_path(&traces, &Slots::default());
        let mut reads = vec![start(&hot, 1, 4), start(&hot, 1, 5), start(&hot, 1, 7)];
        reads.sort_unstable();
        assert_eq!(hot.loop_reads[1], reads);
        // 0 -> 1 -> 2 -> 3, 2 back to 1: 1 and 2 read 5 and 4 before the back edge, 3 reads 7 after.
        let r = region(&[&[E(1)], &[R(5), E(2)], &[R(4), E(1), E(3)], &[R(7)]], &[]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0, 1, 2, 3]]);
        let hot = r.hot_path(&traces, &Slots::default());
        let mut reads = vec![start(&hot, 1, 4), start(&hot, 1, 5)];
        reads.sort_unstable();
        assert_eq!(hot.loop_reads[1], reads);
    }

    /// A trace's last jump, into the block it would go on into, is the trace's own code: a value
    /// that block wants is live there along the trace, not at an edge leaving it.
    #[test]
    fn a_traces_last_jump_is_its_own() {
        // 0 -> 1 -> 2 and back to 1, which reads 5.
        let r = region(&[&[E(1)], &[R(5), E(2)], &[W(6), E(1)]], &[]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0, 1, 2]]);
        let hot = r.hot_path(&traces, &Slots::default());
        let value = hot.numbers[2].iter().find(|number| number.slot == 5 && number.start == 0).expect("a value").value;
        let jump = (2, before(1));
        assert!(hot.live.get(value, 0).contains(&jump), "{:?}", hot.live.get(value, 0));
        assert!(!hot.live_off.get(value, 0).contains(&jump));
    }

    /// A block after another in its trace is entered with the values the other's slots name as it
    /// goes on into it, a slot the other doesn't touch carrying its value through.
    #[test]
    fn values_keep_their_numbers_along_a_trace() {
        // 0 reads 0, writes 1 and goes on into 1, which reads 0, 1 and 2.
        let r = region(&[&[R(0), W(1), E(1)], &[R(0), R(1), R(2)]], &[]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0, 1]]);
        let numbers = r.hot_path(&traces, &Slots::default()).numbers;
        let value = |b: usize, slot: usize, start: usize| {
            numbers[b].iter().find(|number| number.slot == slot && number.start == start).expect("a value").value
        };
        assert_eq!(value(1, 0, 0), value(0, 0, 0));
        assert_eq!(value(1, 1, 0), value(0, 1, after(1)));
        assert_eq!(value(1, 2, 0), value(0, 2, 0), "carried through the block that doesn't touch it");
        assert_ne!(value(0, 1, 0), value(0, 1, after(1)));
        // A slot a block writes before going on enters the next with the written value alone.
        let r = region(&[&[R(0), W(0), E(1)], &[R(0)]], &[]);
        let numbers = r.hot_path(&r.traces(Policy::Unidirectional), &Slots::default()).numbers;
        let entry: Vec<u32> = numbers[1].iter().filter(|number| number.slot == 0 && number.start == 0).map(|number| number.value).collect();
        let written = numbers[0].iter().find(|number| number.slot == 0 && number.start == after(1)).expect("the written value").value;
        assert_eq!(entry, vec![written]);
        // A block touching no slot names the values the trace's slots name as it is entered, and a
        // write after a block's jump into the next renames its slot on its cold path alone.
        let r = region(&[&[R(0), E(1), W(1)], &[]], &[]);
        assert_eq!(r.traces(Policy::Unidirectional), vec![vec![0, 1]]);
        let numbers = r.hot_path(&r.traces(Policy::Unidirectional), &Slots::default()).numbers;
        let value = |b: usize, slot: usize, start: usize| {
            numbers[b].iter().find(|number| number.slot == slot && number.start == start).expect("a value").value
        };
        assert_eq!(value(1, 0, 0), value(0, 0, 0));
        assert_eq!(value(1, 1, 0), value(0, 1, 0), "the trace's value, not the cold path's");
        assert_ne!(value(0, 1, after(2)), value(0, 1, 0));
    }

    /// Traces are planned hottest first, by their hottest block, whatever order they are built in.
    #[test]
    fn the_hottest_trace_is_visited_first() {
        // 0 -> 1 -> 2 is three traces because 1 never ran. 2 is the hottest and is built last.
        let block = |id: usize, events: &[Event], weight: u64, ran: bool| {
            let weights = events.iter().filter_map(|event| match *event {
                Event::Edge(to) => Some((to, weight)),
                _ => None,
            }).collect();
            Block { events: instructions(events), weight, weights, id, ran, ..Block::default() }
        };
        let r = Region::new(vec![block(0, &[E(1)], 10, true), block(1, &[E(2)], 10, false), block(2, &[R(5)], 100, true)]);
        let traces = r.traces(Policy::Unidirectional);
        assert_eq!(traces, vec![vec![0], vec![1], vec![2]]);
        assert_eq!(r.visiting_order(&traces).next(), Some(2));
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
                    Block { events, weight: rng.below(3) as u64 * 20, weights: SmallVec::new(), id: b, ran: rng.below(4) != 0, ..Block::default() }
                })
                .collect();
            // The spanning tree: every block's parent jumps to it somewhere.
            let mut blocks = blocks;
            for b in 1..n {
                let parent = rng.below(b);
                let at = rng.below(blocks[parent].events.len() + 1);
                blocks[parent].events.insert(at, Event::Edge(b));
            }
            for block in &mut blocks {
                block.events = instructions(&block.events);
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
                Block { events: instructions(&events), weight: rng.below(100) as u64, weights, id: b, ran: true, ..Block::default() }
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
        println!("{:>6} {:>7} {:>12} {:>12} {:>12} {:>12} {:>12} {:>9}", "blocks", "events", "region", "traces", "dataflow", "visiting",
            "total", "ns/event");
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
            let dataflow_time = time(&mut || {
                black_box(r.hot_path(&traces, &Slots::default()));
            });
            let visiting_time = time(&mut || {
                black_box(r.visiting_order(&traces).count());
            });
            let total = region_time + traces_time + dataflow_time + visiting_time;
            let us = |seconds: f64| format!("{:.1} us", seconds * 1e6);
            println!("{n:>6} {events:>7} {:>12} {:>12} {:>12} {:>12} {:>12} {:>9.1}", us(region_time), us(traces_time), us(dataflow_time),
                us(visiting_time), us(total), total * 1e9 / events as f64);
        }
    }
}
