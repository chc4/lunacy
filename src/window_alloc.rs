//! The window allocator: which values the window's registers hold through a region, and the code
//! that keeps them there. See Note [Register window].
//!
//! The allocator takes a region as data, [`Input`], and gives its allocation as data,
//! [`Allocation`], code and all: the JIT lowers its residuals into the input in one place, and
//! lays out the allocation's code as it finds it. [`check`] verifies an allocation against its
//! input, in tests and in real compiles.

use ascent::aggregators::min;
use smallvec::SmallVec;

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use rustc_hash::FxBuildHasher;

use crate::trace::{after, before, Block, Event, HotPath, Number, Policy, Region, Slots};
use crate::window::{Access, WINDOW};

// Note [Unboxed doubles]
// ~~~~~~~~~~~~~~~~~~~~~~
// Each window register is a pair: its general register, which holds a value
// boxed, and the XMM register of the same index, which holds a double unboxed.
// A value in the window is in one of the two, its register's form. A window op
// takes and gives each operand in one form: the allocator brings a value into
// the form its op wants as it moves it into the op's operand register, unboxing
// or boxing it on the way. Nothing outside the JIT knows a value is unboxed: on
// the stack, and to every residual, values are boxed, so every edge leaving the
// window (a store, a flush, a snapshot's stores) boxes what it stores.

/// A window register's index for [`Emit`]: `0..WINDOW`, or `SCRATCH`.
pub const SCRATCH: usize = WINDOW;

/// Half of a window register (or of `SCRATCH`): its general register, holding
/// a value boxed, or if `unboxed` its paired XMM register, holding a double
/// unboxed. See Note [Unboxed doubles].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Loc {
    pub reg: usize,
    pub unboxed: bool,
}

/// Code the JIT emits for the window, over [`SCRATCH`] and the window registers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Emit {
    /// Load `slot`'s stack home into `reg`, unboxing it into its XMM half if
    /// `unboxed`.
    Load { reg: usize, slot: usize, unboxed: bool },
    /// Store `reg` to `slot`'s stack home, boxing it from its XMM half if
    /// `unboxed`.
    Store { slot: usize, reg: usize, unboxed: bool },
    /// Copy `src` to `dst`, boxing or unboxing it if their halves differ.
    Move { dst: Loc, src: Loc },
}

/// A register half by name, for dumps: `w3` boxed, `x3` unboxed.
impl std::fmt::Display for Loc {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match (self.reg, self.unboxed) {
            (SCRATCH, false) => write!(f, "scratch"),
            (SCRATCH, true) => write!(f, "xscratch"),
            (reg, false) => write!(f, "w{reg}"),
            (reg, true) => write!(f, "x{reg}"),
        }
    }
}

impl std::fmt::Display for Emit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match *self {
            Emit::Load { reg, slot, unboxed } => write!(f, "{} <- [{slot}]", Loc { reg, unboxed }),
            Emit::Store { slot, reg, unboxed } => write!(f, "[{slot}] <- {}", Loc { reg, unboxed }),
            Emit::Move { dst, src } => write!(f, "{dst} <- {src}"),
        }
    }
}

/// A region, as the allocator takes it: its blocks, the first its entry, and the window it is
/// entered with.
#[derive(Debug, Clone)]
pub struct Input {
    pub blocks: Vec<BlockIn>,
    /// The window the region is entered with: empty, or a thunk's that is linked into it.
    pub entered: Contents,
    /// How the region's blocks are partitioned into traces.
    pub policy: Policy,
}

/// A block of a region.
#[derive(Debug, Clone)]
pub struct BlockIn {
    /// Its id, which orders blocks otherwise alike.
    pub id: usize,
    /// How often it ran recently: the weights of the edges into it.
    pub weight: u64,
    /// Whether it ran at all.
    pub ran: bool,
    /// How often each edge from it ran recently, by target.
    pub weights: SmallVec<[(usize, u64); 2]>,
    /// The class of each slot's value at its start, if its context knows one: slots of one class
    /// hold one value on every edge into it.
    pub classes: Vec<Option<u32>>,
    /// Its instructions, in order.
    pub insts: Vec<Inst>,
}

/// An instruction of a block.
#[derive(Debug, Clone)]
pub struct Inst {
    /// The slots it writes values that are never live at its start: the frame a return leaves
    /// above its caller's top. No register holds them, and no store makes their stack homes current.
    pub kills: Slots,
    /// Where it may leave for the interpreter, which reads every slot's stack home, besides where
    /// its kind does: a leave before it runs, a flush before and after.
    pub bails: Bails,
    pub kind: Kind,
}

/// Where an instruction may leave for the interpreter. The allocation has a snapshot for each.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Bails {
    /// Before it runs, once its code before it has: the interpreter running it.
    pub before: bool,
    /// After it runs, the interpreter going on past it. Never a jump, which goes on by its edges.
    pub after: bool,
}

impl Inst {
    /// Where it may leave for the interpreter, its kind's places included.
    pub fn bails(&self) -> Bails {
        let Bails { before, after } = self.bails;
        Bails {
            before: before || matches!(self.kind, Kind::Leave | Kind::Flush),
            after: after || matches!(self.kind, Kind::Flush),
        }
    }
}

/// What an instruction does to the window and the stack.
#[derive(Debug, Clone)]
pub enum Kind {
    /// A window op, which runs at a `SKIP` of those it has a stencil at. A copy's output is its
    /// input's value. `stack` is the stack homes it reads and writes itself.
    Window { operands: SmallVec<[Operand; WINDOW]>, skips: SmallVec<[usize; WINDOW]>, copy: bool, stack: Stack },
    /// An emitted op, which runs on any registers. See Note [Emitted ops].
    Emitted { operands: SmallVec<[Operand; WINDOW]> },
    /// An inline guard, testing a slot's value in a register or else in its stack home.
    Guard(usize),
    /// Writes these slots' stack homes.
    StackWrite(Slots),
    /// An exit to the interpreter.
    Leave,
    /// May read or write any slot's stack home.
    Flush,
    /// A jump to each of its targets. Before its block's last instruction, it may fall through.
    Jump(SmallVec<[Target; 2]>),
    /// Touches neither the window nor the stack.
    Neutral,
}

/// An operand of a window or emitted op.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Operand {
    pub slot: usize,
    pub access: Access,
    /// Whether the op takes or gives it unboxed. See Note [Unboxed doubles].
    pub unboxed: bool,
    /// Whether a window op takes it in the accumulator, not its run. See Note [Accumulator].
    pub accumulated: bool,
}

/// The stack homes an op reads and writes itself, besides its operands. See Note [Window memory].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Stack {
    /// Read before it runs: their homes must be current.
    pub reads: Slots,
    /// Written as it runs: their homes hold new values after it.
    pub writes: Slots,
}

/// Where a jump goes.
#[derive(Debug, Clone)]
pub enum Target {
    /// A block of the region, by index.
    Block(usize),
    /// A block compiled in another region, entered with this window.
    Compiled {
        window: Contents,
        /// The class of each slot's value at its start, if its context knows one: slots of one class
        /// hold one value on every edge into it.
        classes: Vec<Option<u32>>,
    },
    /// A block with no code: the jump exits to the interpreter, which reads every slot's stack
    /// home.
    Cold,
}

/// What a slot holds, in a window's symbol table: a value, by its id in the window, and whether
/// the slot's stack home holds it too.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Slot {
    pub value: u32,
    pub flushed: bool,
}

/// What a window knows of a value its table names: the slot it is found by, one of those holding
/// it; how many slots hold it; and how many of those don't hold it on their stack homes yet, which
/// a register then holds it for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Named {
    pub home: usize,
    pub names: usize,
    pub unflushed: usize,
}

/// A window's symbol table: what each slot holds, and each value it holds.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Table {
    slots: BTreeMap<usize, Slot>,
    values: BTreeMap<u32, Named>,
}

/// What the window holds at a point of the code: the symbol table, what each slot holds; the
/// register window, the value each register holds and its form; and the slots whose values nothing
/// reads again before the slots are written, whose stack homes may hold anything. A slot neither
/// the table names nor dead holds a value of its own, on its stack home, which no register holds.
/// Copies share the table until one of them changes it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Contents {
    table: Rc<Table>,
    /// The value each register holds, by its id, and whether it holds it unboxed. A value the
    /// table doesn't have is one no slot holds any more.
    pub regs: [Option<(u32, bool)>; WINDOW],
    pub dead: Slots,
}

impl Contents {
    /// What `slot` holds, if the table names it.
    pub fn slot(&self, slot: usize) -> Option<Slot> {
        self.table.slots.get(&slot).copied()
    }

    /// The value `slot` holds, if the table names it.
    pub fn value(&self, slot: usize) -> Option<u32> {
        self.slot(slot).map(|held| held.value)
    }

    /// What the window knows of `value`, if a slot holds it.
    pub fn of(&self, value: u32) -> Option<Named> {
        self.table.values.get(&value).copied()
    }

    /// The slots the table names, and what each holds.
    pub fn slots(&self) -> impl Iterator<Item = (usize, Slot)> + '_ {
        self.table.slots.iter().map(|(&slot, &held)| (slot, held))
    }

    /// The slots holding `value`.
    pub fn names(&self, value: u32) -> impl Iterator<Item = usize> + '_ {
        self.slots().filter(move |&(_, held)| held.value == value).map(|(slot, _)| slot)
    }

    /// The slots whose stack homes don't hold their values yet.
    pub fn unflushed(&self) -> impl Iterator<Item = usize> + '_ {
        self.slots().filter(|&(_, held)| !held.flushed).map(|(slot, _)| slot)
    }

    fn is_unflushed(&self, slot: usize) -> bool {
        self.slot(slot).is_some_and(|held| !held.flushed)
    }

    /// Make `slot` hold `value`, its stack home too if `flushed`.
    pub fn name(&mut self, slot: usize, value: u32, flushed: bool) {
        self.unname(slot);
        self.dead.remove(slot);
        let table = Rc::make_mut(&mut self.table);
        table.slots.insert(slot, Slot { value, flushed });
        let entry = table.values.entry(value).or_insert(Named { home: slot, names: 0, unflushed: 0 });
        entry.names += 1;
        entry.unflushed += usize::from(!flushed);
    }

    /// Make `slot` hold a value nothing reads again before it is written.
    pub fn kill(&mut self, slot: usize) {
        self.unname(slot);
        self.dead.insert(slot);
    }

    /// Make `slot` hold a value of its own, current on its stack home.
    fn unname(&mut self, slot: usize) {
        let Some(held) = self.slot(slot) else { return };
        let table = Rc::make_mut(&mut self.table);
        table.slots.remove(&slot);
        let value = table.values.get_mut(&held.value).expect("a held value");
        value.names -= 1;
        value.unflushed -= usize::from(!held.flushed);
        if value.names == 0 {
            table.values.remove(&held.value);
        } else if value.home == slot {
            // The value is found by another slot holding it.
            value.home = table.slots.iter().find(|(_, other)| other.value == held.value).map(|(&other, _)| other).expect("another slot holding the value");
        }
    }

    /// Record that `slot`'s stack home holds its value.
    pub fn flush(&mut self, slot: usize) {
        let Some(held) = self.slot(slot).filter(|held| !held.flushed) else { return };
        let table = Rc::make_mut(&mut self.table);
        table.slots.insert(slot, Slot { flushed: true, ..held });
        table.values.get_mut(&held.value).expect("a held value").unflushed -= 1;
    }

    /// Record that every slot's stack home holds its value.
    fn flush_all(&mut self) {
        for slot in self.unflushed().collect::<SmallVec<[usize; WINDOW]>>() {
            self.flush(slot);
        }
    }

    /// The register half holding `value`, in form `unboxed` if one does.
    fn holding(&self, value: u32, unboxed: bool) -> Option<Loc> {
        let held = |reg: &usize| self.regs[*reg].is_some_and(|(v, _)| v == value);
        let reg = (0..WINDOW).filter(held).find(|&reg| self.regs[reg].is_some_and(|(_, u)| u == unboxed)).or_else(|| (0..WINDOW).find(held))?;
        Some(Loc { reg, unboxed: self.regs[reg].expect("held").1 })
    }

    /// The slots holding the values its registers hold.
    pub fn held(&self) -> Slots {
        let mut slots = Slots::default();
        for (slot, held) in self.slots() {
            if self.regs.iter().flatten().any(|&(value, _)| value == held.value) {
                slots.insert(slot);
            }
        }
        slots
    }

    /// The code that fills this window from the stack.
    pub fn loads(&self) -> SmallVec<[Emit; 16]> {
        Contents::default().transfer(self)
    }

    /// The stores that make every slot's stack home current. The window keeps its values.
    pub fn stores(&self) -> SmallVec<[Emit; WINDOW]> {
        self.unflushed().map(|slot| self.store(slot)).collect()
    }

    /// The store of `slot`, not flushed, from the register holding its value.
    fn store(&self, slot: usize) -> Emit {
        let loc = self.value(slot).and_then(|value| self.holding(value, false)).expect("an unflushed slot's value in a register");
        Emit::Store { slot, reg: loc.reg, unboxed: loc.unboxed }
    }

    /// The code that leaves this window for code entered with `to`: the stores of the slots `to`
    /// has neither unflushed nor dead, then one parallel move filling its registers, each from a
    /// register holding its value's home's value here, else from that slot's stack home. See Note
    /// [Parallel moves].
    pub fn transfer(&self, to: &Contents) -> SmallVec<[Emit; 16]> {
        let mut emits: SmallVec<[Emit; 16]> = self.unflushed().filter(|&slot| !to.is_unflushed(slot) && !to.dead.contains(slot)).map(|slot| self.store(slot)).collect();
        let holding: SmallVec<[(Loc, u32); WINDOW]> = (0..WINDOW).filter_map(|reg| self.regs[reg].map(|(value, unboxed)| (Loc { reg, unboxed }, value))).collect();
        let wants: SmallVec<[(Loc, From<u32>); WINDOW]> = (0..WINDOW)
            .filter_map(|reg| {
                let (value, unboxed) = to.regs[reg]?;
                // A slot `to` finds the value by, which holds a value here: one this window may
                // let die is no source for `to`.
                let home = to.of(value)?.home;
                let slot = if self.dead.contains(home) { to.names(value).find(|&slot| !self.dead.contains(slot))? } else { home };
                // A value no register holds here is current on its slots' stack homes.
                let from = match self.value(slot) {
                    Some(ours) if self.holding(ours, unboxed).is_some() => From::Held(ours),
                    _ => From::Memory(slot),
                };
                Some((Loc { reg, unboxed }, from))
            })
            .collect();
        resolve(&holding, &wants, &mut emits);
        emits
    }
}

impl std::fmt::Display for Contents {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let named = |value: u32| self.names(value).map(|slot| format!("{slot}{}", if self.is_unflushed(slot) { "*" } else { "" })).collect::<Vec<_>>().join(",");
        let mut parts: Vec<String> = (0..WINDOW).filter_map(|reg| self.regs[reg].map(|(value, unboxed)| format!("{}={}", Loc { reg, unboxed }, named(value)))).collect();
        if self.dead != Slots::default() {
            parts.push(format!("dead {}", self.dead.iter().map(|slot| slot.to_string()).collect::<Vec<_>>().join(",")));
        }
        write!(f, "{}", parts.join(" "))
    }
}

/// A region's allocation.
#[derive(Debug, Clone, Default)]
pub struct Allocation {
    pub blocks: Vec<BlockOut>,
    /// Each place an instruction may leave for the interpreter, by its block, its index there and
    /// the place: the stores that make every slot's stack home current there.
    pub snapshots: BTreeMap<(usize, usize), SmallVec<[Emit; WINDOW]>>,
}

/// A block's allocation.
#[derive(Debug, Clone)]
pub struct BlockOut {
    /// The window it is entered with.
    pub entry: Contents,
    /// Each instruction's, in order.
    pub insts: Vec<InstOut>,
}

/// An instruction's allocation.
#[derive(Debug, Clone)]
pub struct InstOut {
    /// The code before it. A jump has none, its code being on its edges in `out`, and a leave has
    /// none, its code being its snapshot: the path going on past either comes from a guard's pass
    /// edge, which skips it.
    pub before: SmallVec<[Emit; 16]>,
    /// Where it runs.
    pub at: At,
    /// A jump's code on each target's edge, in its targets' order.
    pub out: SmallVec<[SmallVec<[Emit; 16]>; 2]>,
}

/// Where an instruction runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum At {
    /// A window op, at its `SKIP`.
    Skip(usize),
    /// A copy that runs no code: its output's slot names its input's value.
    Renamed,
    /// An emitted op, on these registers, one for each operand.
    Registers(SmallVec<[usize; WINDOW]>),
    /// A guard, testing the value in this register half, or none to test its stack home.
    Guard(Option<Loc>),
    /// A leave, exiting with this window: code linked into the exit later starts from it.
    Leave(Contents),
    /// Anything else.
    Nowhere,
}


/// The window registers of a window op's operands at `skip`. See Note [Accumulator].
pub fn run(operands: &[Operand], skip: usize) -> SmallVec<[usize; WINDOW]> {
    let accumulated: SmallVec<[usize; WINDOW]> = (0..operands.len()).filter(|&i| operands[i].accumulated).collect();
    (0..operands.len()).map(|i| crate::window::register(&accumulated, skip, i)).collect()
}

/// A value in the checker's model of the window and the stack.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Value {
    Is(u64),
    /// The value of a slot an entry window says is dead, which nothing may read.
    Poison,
    /// The value of a slot its input kills, which nothing reads: any stack home holds it.
    Killed,
}

ascent::ascent! {
    /// The slots known to hold one value, each by the least of them: those a window's table says
    /// hold one, and those of one class.
    struct Joined;
    relation together(usize, usize);
    relation same(usize, usize);
    same(*a, *b), same(*b, *a), same(*a, *a), same(*b, *b) <-- together(a, b);
    same(*a, *c) <-- same(a, b), same(b, c);
    relation first(usize, usize);
    first(*a, least) <-- same(a, _), agg least = min(b) in same(a, b);
}

/// The checker's model of the window and the stack at a point of the code.
#[derive(Debug, Clone)]
struct State {
    /// Each slot's current value. A slot never named holds a value of its own.
    current: std::collections::HashMap<usize, Value>,
    /// Each slot's stack home's value.
    memory: std::collections::HashMap<usize, Value>,
    /// Each register half's value, by register and form.
    halves: [[Option<Value>; 2]; WINDOW + 1],
    next: u64,
}

impl State {
    fn current(&self, slot: usize) -> Value {
        self.current.get(&slot).copied().unwrap_or(Value::Is(slot as u64))
    }

    fn memory(&self, slot: usize) -> Value {
        self.memory.get(&slot).copied().unwrap_or(Value::Is(slot as u64))
    }

    fn half(&mut self, loc: Loc) -> &mut Option<Value> {
        &mut self.halves[loc.reg][usize::from(loc.unboxed)]
    }

    /// A value no slot has had.
    fn fresh(&mut self) -> Value {
        self.next += 1;
        Value::Is(1 << 40 | self.next)
    }

    /// The state code entered with `window` relies on, in a block whose slots of one class of
    /// `classes` hold one value. Its slots' values are new, but those its table says are one value,
    /// and those of a class.
    fn entered(window: &Contents, classes: &[Option<u32>], next: u64) -> State {
        let mut state = State { current: Default::default(), memory: Default::default(), halves: [[None; 2]; WINDOW + 1], next };
        let mut joined = Joined::default();
        joined.together = window.slots().map(|(slot, held)| (window.of(held.value).expect("a held value").home, slot)).collect();
        let mut firsts: BTreeMap<u32, usize> = BTreeMap::new();
        for (slot, class) in classes.iter().enumerate() {
            if let Some(class) = *class {
                joined.together.push((*firsts.entry(class).or_insert(slot), slot));
            }
        }
        joined.run();
        let firsts: BTreeMap<usize, usize> = joined.first.iter().copied().collect();
        let mut values: BTreeMap<usize, Value> = BTreeMap::new();
        for (&slot, &first) in &firsts {
            let value = *values.entry(first).or_insert_with(|| state.fresh());
            state.current.insert(slot, value);
            state.memory.insert(slot, value);
        }
        for (reg, held) in window.regs.iter().enumerate() {
            let Some((value, unboxed)) = *held else { continue };
            let current = window.of(value).map(|named| state.current(named.home));
            *state.half(Loc { reg, unboxed }) = current;
        }
        for slot in window.unflushed() {
            let stale = state.fresh();
            state.memory.insert(slot, stale);
        }
        for slot in window.dead.iter() {
            state.current.insert(slot, Value::Poison);
            state.memory.insert(slot, Value::Poison);
        }
        state
    }

    /// Run `emits`, at `what` in the code.
    fn run(&mut self, emits: &[Emit], what: &dyn Fn() -> String) -> Result<(), String> {
        for &emit in emits {
            match emit {
                Emit::Load { reg, slot, unboxed } => *self.half(Loc { reg, unboxed }) = Some(self.memory(slot)),
                Emit::Store { slot, reg, unboxed } => {
                    let held = *self.half(Loc { reg, unboxed });
                    let current = self.current(slot);
                    if held != Some(current) || current == Value::Poison {
                        return Err(format!("{}: {emit} stores another value than slot {slot}'s current one", what()));
                    }
                    self.memory.insert(slot, current);
                }
                Emit::Move { dst, src } => *self.half(dst) = *self.half(src),
            }
        }
        Ok(())
    }

    /// Check that `loc` holds `slot`'s current value.
    fn holds(&mut self, loc: Loc, slot: usize, what: &dyn Fn() -> String) -> Result<(), String> {
        let current = self.current(slot);
        if matches!(current, Value::Poison | Value::Killed) || *self.half(loc) != Some(current) {
            return Err(format!("{}: {loc} doesn't hold slot {slot}'s current value", what()));
        }
        Ok(())
    }

    /// Check that every one of `slots` is current on the stack, for code that may read any of them.
    fn all_stored(&self, slots: &Slots, what: &dyn Fn() -> String) -> Result<(), String> {
        for slot in slots.iter() {
            self.stored(slot, what)?;
        }
        Ok(())
    }

    /// Check that `slot`'s stack home is current.
    fn stored(&self, slot: usize, what: &dyn Fn() -> String) -> Result<(), String> {
        let current = self.current(slot);
        if current != Value::Killed && (current == Value::Poison || self.memory(slot) != current) {
            return Err(format!("{}: slot {slot}'s stack home isn't current", what()));
        }
        Ok(())
    }

    /// Check that the code entered with `window`, whose slots of one class of `classes` hold one
    /// value, can rely on this state: the slots its table says hold one value do, every register
    /// it says holds a value holds the current value of that value's slots in its form, and every
    /// one of
    /// `slots` it has neither unflushed nor dead is current on the stack.
    fn establishes(&mut self, window: &Contents, classes: &[Option<u32>], slots: &Slots, what: &dyn Fn() -> String) -> Result<(), String> {
        let class = |slot: usize| classes.get(slot).copied().flatten();
        let mut named: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
        for (slot, held) in window.slots() {
            named.entry(held.value).or_default().push(slot);
        }
        // Each of a value's slots holds the same value, or is of one class with one that does. A
        // killed slot holds whatever it is said to.
        let one = |state: &State, names: &[usize], held: Option<Value>| -> Result<(), String> {
            let held = held.or_else(|| names.iter().map(|&slot| state.current(slot)).find(|&current| current != Value::Killed));
            for &slot in names {
                let current = state.current(slot);
                if current == Value::Killed {
                    continue;
                }
                let joined = class(slot).is_some_and(|c| names.iter().any(|&other| other != slot && class(other) == Some(c) && Some(state.current(other)) == held));
                if current == Value::Poison || Some(current) != held && !joined {
                    return Err(format!("{}: slot {slot} doesn't hold the value the window entered says it does", what()));
                }
            }
            Ok(())
        };
        for reg in 0..WINDOW {
            let Some((value, unboxed)) = window.regs[reg] else { continue };
            let held = *self.half(Loc { reg, unboxed });
            if held.is_none() {
                return Err(format!("{}: {} holds no value, though the window entered says it does", what(), Loc { reg, unboxed }));
            }
            one(self, named.get(&value).map_or(&[], Vec::as_slice), held).map_err(|error| format!("{error}, in {}", Loc { reg, unboxed }))?;
        }
        for names in named.values() {
            one(self, names, None)?;
        }
        for slot in slots.iter().filter(|&slot| !window.is_unflushed(slot) && !window.dead.contains(slot)) {
            self.stored(slot, what)?;
        }
        Ok(())
    }
}

/// Every slot `input` names.
fn named(input: &Input) -> Slots {
    let mut slots = Slots::default();
    let add = |slots: &mut Slots, window: &Contents| window.slots().for_each(|(slot, _)| slots.insert(slot));
    add(&mut slots, &input.entered);
    for block in &input.blocks {
        for inst in &block.insts {
            slots.union(&inst.kills);
            match &inst.kind {
                Kind::Window { operands, stack, .. } => {
                    operands.iter().for_each(|operand| slots.insert(operand.slot));
                    slots.union(&stack.reads);
                    slots.union(&stack.writes);
                }
                Kind::Emitted { operands } => operands.iter().for_each(|operand| slots.insert(operand.slot)),
                &Kind::Guard(slot) => slots.insert(slot),
                Kind::StackWrite(written) => slots.union(written),
                Kind::Jump(targets) => {
                    for target in targets {
                        if let Target::Compiled { window, .. } = target {
                            add(&mut slots, window);
                        }
                    }
                }
                Kind::Leave | Kind::Flush | Kind::Neutral => {}
            }
        }
    }
    slots
}

/// Check `allocation` against `input`: each block is checked on its own, from what its entry
/// window says it holds. Each op must find its inputs' current values where it reads them, in
/// their forms, at a `SKIP` it has a stencil at; each store must write its slot's current value;
/// whatever reads the stack, every bailout included, must find every slot current but those its
/// input kills, which hold nothing anything reads; each leave's
/// window must hold what it says; and each jump must leave the window its target is entered with,
/// as must the region's entry from the window it is entered with. A slot an entry window says is
/// dead holds a value nothing may read, so the claim fails at the first read reaching it. The
/// first failure, described.
pub fn check(input: &Input, allocation: &Allocation) -> Result<(), String> {
    let slots = named(input);
    if allocation.blocks.len() != input.blocks.len() {
        return Err(format!("{} blocks allocated, of {}", allocation.blocks.len(), input.blocks.len()));
    }
    let mut entering = State::entered(&input.entered, &[], 0);
    entering.run(&input.entered.transfer(&allocation.blocks[0].entry), &|| "the region's entry".into())?;
    entering.establishes(&allocation.blocks[0].entry, &input.blocks[0].classes, &slots, &|| "the region's entry".into())?;
    for (b, (block, out)) in input.blocks.iter().zip(&allocation.blocks).enumerate() {
        if out.insts.len() != block.insts.len() {
            return Err(format!("block {b}: {} instructions allocated, of {}", out.insts.len(), block.insts.len()));
        }
        let mut state = State::entered(&out.entry, &block.classes, 0);
        for (i, (inst, placed)) in block.insts.iter().zip(&out.insts).enumerate() {
            let what = || format!("block {b}, instruction {i}");
            for slot in inst.kills.iter() {
                state.current.insert(slot, Value::Killed);
            }
            // Emitted ops and stencils use `SCRATCH`, so it holds nothing from one instruction to
            // the next.
            state.halves[SCRATCH] = [None; 2];
            // A guard's pass edge goes past the jump or leave after it, so their code is on their
            // ways out alone.
            if matches!(inst.kind, Kind::Jump(_) | Kind::Leave) && !placed.before.is_empty() {
                return Err(format!("{}: code before a jump or a leave, not on its ways out", what()));
            }
            let bails = inst.bails();
            if bails.after && matches!(inst.kind, Kind::Jump(_)) {
                return Err(format!("{}: a jump bailing out after its edges", what()));
            }
            if i == 0 && inst.kills.iter().next().is_some() {
                return Err(format!("{}: a block's first instruction kills, though the block is entered with what its slots name", what()));
            }
            for (at, wanted) in [(before(i), bails.before), (after(i), bails.after)] {
                if wanted != allocation.snapshots.contains_key(&(b, at)) {
                    return Err(format!("{}: {} snapshot at {at}", what(), if wanted { "a bailout with no" } else { "no bailout but a" }));
                }
            }
            // Leaving for the interpreter, which reads every slot that isn't dead.
            let bail = |state: &State, at: usize, what: &dyn Fn() -> String| -> Result<(), String> {
                let mut leaving = state.clone();
                leaving.run(&allocation.snapshots[&(b, at)], what)?;
                leaving.all_stored(&slots, &|| format!("{}, bailing out at {at}", what()))
            };
            state.run(&placed.before, &what)?;
            if bails.before {
                bail(&state, before(i), &what)?;
            }
            match (&inst.kind, &placed.at) {
                (Kind::Window { operands, skips, copy, stack }, at) => {
                    for slot in stack.reads.iter() {
                        state.stored(slot, &what)?;
                    }
                    match at {
                        &At::Skip(skip) if skips.contains(&skip) => op(&mut state, operands, &run(operands, skip), *copy, &what)?,
                        At::Renamed if *copy => {
                            let value = state.current(operands[0].slot);
                            state.current.insert(operands[1].slot, value);
                        }
                        at => return Err(format!("{}: a window op placed {at:?}", what())),
                    }
                    for slot in stack.writes.iter() {
                        let value = state.fresh();
                        state.current.insert(slot, value);
                        state.memory.insert(slot, value);
                    }
                }
                (Kind::Emitted { operands }, At::Registers(regs)) if regs.len() == operands.len() => op(&mut state, operands, regs, false, &what)?,
                (&Kind::Guard(slot), At::Guard(loc)) => match *loc {
                    Some(loc) => state.holds(loc, slot, &what)?,
                    None => state.stored(slot, &what)?,
                },
                (Kind::StackWrite(written), At::Nowhere) => {
                    for slot in written.iter() {
                        let value = state.fresh();
                        state.current.insert(slot, value);
                        state.memory.insert(slot, value);
                    }
                }
                // Code linked into the exit relies on the window it says is here.
                (Kind::Leave, At::Leave(window)) => state.establishes(window, &block.classes, &slots, &|| format!("{}'s window", what()))?,
                (Kind::Flush, At::Nowhere) => {
                    state.all_stored(&slots, &what)?;
                    // Anything may have changed: every slot has a new value, on the stack alone.
                    state.halves = [[None; 2]; WINDOW + 1];
                    for slot in slots.iter() {
                        let value = state.fresh();
                        state.current.insert(slot, value);
                        state.memory.insert(slot, value);
                    }
                }
                (Kind::Jump(targets), At::Nowhere) if placed.out.len() == targets.len() => {
                    for (target, edge) in targets.iter().zip(&placed.out) {
                        let mut jumping = state.clone();
                        let what = || format!("block {b}, instruction {i}, the edge to {target:?}");
                        jumping.run(edge, &what)?;
                        match target {
                            &Target::Block(to) => jumping.establishes(&allocation.blocks[to].entry, &input.blocks[to].classes, &slots, &what)?,
                            Target::Compiled { window, classes } => jumping.establishes(window, classes, &slots, &what)?,
                            Target::Cold => jumping.all_stored(&slots, &what)?,
                        }
                    }
                }
                (Kind::Neutral, At::Nowhere) => {}
                (kind, at) => return Err(format!("{}: {kind:?} placed {at:?}", what())),
            }
            if bails.after {
                bail(&state, after(i), &what)?;
            }
        }
    }
    Ok(())
}

/// Run an op with its operands in `regs` on `state`: each input must hold its slot's current value
/// in its form, and each output gets a new one, or a copy's its input's.
fn op(state: &mut State, operands: &[Operand], regs: &[usize], copy: bool, what: &dyn Fn() -> String) -> Result<(), String> {
    let mut read = None;
    for (operand, &reg) in operands.iter().zip(regs).filter(|(operand, _)| operand.access.reads()) {
        state.holds(Loc { reg, unboxed: operand.unboxed }, operand.slot, what)?;
        read = Some(state.current(operand.slot));
    }
    for (operand, &reg) in operands.iter().zip(regs).filter(|(operand, _)| operand.access.writes()) {
        let value = match read {
            Some(value) if copy => value,
            _ => state.fresh(),
        };
        state.current.insert(operand.slot, value);
        *state.half(Loc { reg, unboxed: operand.unboxed }) = Some(value);
    }
    Ok(())
}

/// The region of an input, its traces, and what it does along them, as the allocator works them
/// out from it. See Notes [Trace register allocation] and [Value numbering].
pub struct Traced<'a> {
    pub input: &'a Input,
    pub region: Region,
    pub traces: Vec<Vec<usize>>,
    pub hot: HotPath,
}

/// `input`'s region, its traces, and what it does along them.
pub fn traced(input: &Input) -> Traced<'_> {
    let region = Region::new(input.blocks.iter().map(events).collect());
    let traces = region.traces(input.policy);
    let mut entering = Slots::default();
    input.entered.unflushed().for_each(|slot| entering.insert(slot));
    let hot = region.hot_path(&traces, &entering);
    Traced { input, region, traces, hot }
}

/// A block's events: what each of its instructions reads and writes, and where it goes, in the
/// halves before and after it runs. See Note [Instruction halves].
fn events(block: &BlockIn) -> Block {
    let mut events = Vec::new();
    let (mut copies, mut forms) = (Vec::new(), Vec::new());
    for (r, inst) in block.insts.iter().enumerate() {
        // Before it runs.
        events.extend(inst.kills.iter().map(Event::Kill));
        // A leave's and a flush's own events read every stack home.
        if inst.bails.before && !matches!(inst.kind, Kind::Leave | Kind::Flush) {
            events.push(Event::Leave);
        }
        let operands: &[Operand] = match &inst.kind {
            Kind::Window { operands, .. } | Kind::Emitted { operands } => operands,
            _ => &[],
        };
        let copy = matches!(inst.kind, Kind::Window { copy: true, .. });
        if let Kind::Window { stack, .. } = &inst.kind {
            events.extend(stack.reads.iter().map(Event::Read));
        }
        for operand in operands.iter().filter(|operand| operand.access.reads()) {
            // A copy takes its input in either form.
            if !copy {
                forms.push((before(r), operand.slot, operand.unboxed));
            }
            events.push(Event::Read(operand.slot));
        }
        match &inst.kind {
            &Kind::Guard(slot) => events.push(Event::Read(slot)),
            Kind::Leave => events.push(Event::Leave),
            Kind::Flush => events.push(Event::Flush),
            Kind::Jump(targets) => events.extend(targets.iter().map(|target| match target {
                &Target::Block(to) => Event::Edge(to),
                Target::Compiled { window, .. } => Event::Exit(window.held()),
                Target::Cold => Event::Exit(Slots::default()),
            })),
            Kind::Window { .. } | Kind::Emitted { .. } | Kind::StackWrite(_) | Kind::Neutral => {}
        }
        events.push(Event::Split);
        // After it runs.
        for operand in operands.iter().filter(|operand| operand.access.writes()) {
            if copy {
                copies.push((after(r), operands[0].slot, operand.slot));
            }
            events.push(Event::Write(operand.slot));
        }
        match &inst.kind {
            Kind::Window { stack, .. } => events.extend(stack.writes.iter().map(Event::Write)),
            Kind::StackWrite(written) => events.extend(written.iter().map(Event::Write)),
            _ => {}
        }
        if inst.bails.after && !matches!(inst.kind, Kind::Flush) {
            events.push(Event::Leave);
        }
        events.push(Event::Split);
    }
    Block {
        events,
        weight: block.weight,
        weights: block.weights.clone(),
        id: block.id,
        ran: block.ran,
        copies,
        classes: block.classes.clone(),
        forms,
    }
}

// Note [Window allocation]
// ~~~~~~~~~~~~~~~~~~~~~~~~
// A region is allocated by one forward pass along each of its traces, in the order they are
// built (Note [Trace register allocation]). The pass keeps the window as the code will have it:
// the value each register holds and its form, the slots whose stack homes are unflushed, and the
// slots whose values are dead. What it knows of the code ahead comes from the trace builder's
// dataflow: where each value is live, where it is worth its register, and where its stack home is
// read, the slots each block may be entered with written, and those it observes (Note [Window
// liveness]).
//
// A value keeps a register only while it is live. A live value is worth its register until the
// next place along its line it is worth it, one in the trace's own code before one only at an
// edge leaving it. Before an op, its inputs go into its operands' registers, and each value live
// after the op that the op would overwrite moves to a register the op leaves alone: one holding
// nothing live, else the one holding the value worth least, which is let go, or the moved value
// is let go if it is worth least itself. A window op runs at the `SKIP` whose code costs least.
// An unflushed value let go is stored if its stack home is read ahead, unless the op rewrites its
// slot. A value an instruction kills holds no register and is never stored.
//
// A block a trace goes on into is entered with the values the window holds at the jump into it
// that the block wants, in their registers and forms. A trace's first block is entered so from
// the window of the heaviest edge into it from a trace planned before it, the region's entry
// from the window it is entered with. Once a block's entry is planned, each jump into it makes the
// values its entry holds worth their registers at the jump: at a trace's own jumps, into its next
// block and its last, as its own code does, and at any other as an edge leaving the trace. A
// loop's back edges so carry round dirty what its header holds. A loop's header holds those of the values the loop reads
// that are worth most, loading on the way in those the window doesn't bring, and holds each in
// the form its next read wants. A block's entry has unflushed
// the slots it may be entered with written, a loop's header in those its back edges bring
// written. Every other jump moves its window into its target's.

// Note [Parallel moves]
// ~~~~~~~~~~~~~~~~~~~~~
// A parallel move fills destination register halves all at once, each with a value some halves
// hold or with a slot's stack home. A destination already holding its value is left alone. One is
// filled once that loses no value another still needs: it doesn't hold the last copy of a value a
// destination still waits for. When every destination left waits so, what is left is cycles,
// and one is broken by copying its value aside into `SCRATCH`. A slot's home is loaded once: a
// second destination of it is copied from the first.

/// Where a destination of a parallel move is filled from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum From<I> {
    Held(I),
    Memory(usize),
}

/// Fill each destination of `wants` from its source, `holding` saying what each register half
/// holds now. See Note [Parallel moves].
fn resolve<I: Copy + Eq>(holding: &[(Loc, I)], wants: &[(Loc, From<I>)], emits: &mut SmallVec<[Emit; 16]>) {
    let index = |loc: Loc| 2 * loc.reg + usize::from(loc.unboxed);
    let loc = |at: usize| Loc { reg: at / 2, unboxed: at % 2 == 1 };
    let mut contents: [Option<From<I>>; 2 * (SCRATCH + 1)] = [None; 2 * (SCRATCH + 1)];
    for &(at, id) in holding {
        contents[index(at)] = Some(From::Held(id));
    }
    let mut pending: SmallVec<[(Loc, From<I>); 2 * WINDOW]> = wants.iter().copied().filter(|&(dst, from)| contents[index(dst)] != Some(from)).collect();
    // Whether the half at `at` holds the last copy of what another pending destination waits for.
    let needed = |contents: &[Option<From<I>>], pending: &[(Loc, From<I>)], at: usize| {
        let Some(held) = contents[at] else { return false };
        contents.iter().filter(|&&other| other == Some(held)).count() == 1 && pending.iter().any(|&(dst, from)| index(dst) != at && from == held)
    };
    while !pending.is_empty() {
        match pending.iter().position(|&(dst, _)| !needed(&contents, &pending, index(dst))) {
            Some(i) => {
                let (dst, from) = pending.remove(i);
                let holders = || (0..contents.len()).filter(move |&at| contents[at] == Some(from));
                let src = holders().find(|&at| loc(at).unboxed == dst.unboxed).or_else(|| holders().next());
                emits.push(match (src, from) {
                    (Some(at), _) => Emit::Move { dst, src: loc(at) },
                    (None, From::Memory(slot)) => Emit::Load { reg: dst.reg, slot, unboxed: dst.unboxed },
                    (None, From::Held(_)) => unreachable!("a held value in some register"),
                });
                contents[index(dst)] = Some(from);
            }
            None => {
                let (dst, _) = pending[0];
                let scratch = Loc { reg: SCRATCH, unboxed: dst.unboxed };
                assert!(!needed(&contents, &pending, index(scratch)), "SCRATCH holds one value at a time");
                emits.push(Emit::Move { dst: scratch, src: dst });
                contents[index(scratch)] = contents[index(dst)];
            }
        }
    }
}

/// Where a value is next live, or next worth its register, after a point: in its line's own code,
/// else at an edge leaving the line, else nowhere, and the place; less is sooner.
type Next = (u8, (usize, usize));

/// Places along lines by value and line, as `HotPath::live` has them, which the planner adds to.
type Places = HashMap<(u32, usize), Vec<(usize, usize)>, FxBuildHasher>;

/// Where each value the window holds in a register or an instruction reads is next live, and
/// next worth its register, after the instruction, which its planning asks again and again.
struct Ahead(SmallVec<[(u32, Next, Next); 2 * WINDOW]>);

impl Ahead {
    fn of(&self, value: u32) -> (Next, Next) {
        let &(_, live, worth) = self.0.iter().find(|&&(held, ..)| held == value).expect("a value the window holds or the instruction reads");
        (live, worth)
    }

    fn liveness(&self, value: u32) -> Next {
        self.of(value).0
    }

    fn worth(&self, value: u32) -> Next {
        self.of(value).1
    }
}

/// The places of each value along a line that a trace's pass hasn't passed yet, where it is live
/// in the line's own code, live at an edge leaving it and worth its register, by the value and line
/// and the place last asked about: the pass drops the places it passes from their fronts.
#[derive(Default)]
struct Cursors<'a>(Vec<(u32, usize, (usize, usize), [&'a [(usize, usize)]; 3])>);

/// A jump to a block of the region, waiting for the block's entry to be known.
struct Jumped {
    at: usize,
    target: usize,
    to: usize,
    window: Contents,
}

/// What a code costs to run: a load or a store 4, a conversion between forms 2, a move 1.
fn cost(emits: &[Emit]) -> usize {
    emits
        .iter()
        .map(|emit| match emit {
            Emit::Load { .. } | Emit::Store { .. } => 4,
            Emit::Move { dst, src } if dst.unboxed != src.unboxed => 2,
            Emit::Move { .. } => 1,
        })
        .sum()
}

/// What an instruction writes: the slots it leaves unflushed, and the register each output's value
/// is in, with its slot and form.
#[derive(Default)]
struct Written {
    unflushed: Slots,
    outputs: SmallVec<[(usize, usize, bool); WINDOW]>,
}

/// What the allocator knows of a region as it plans it. The pass's window is a `Contents` whose
/// values are a block's value numbers. See Note [Window allocation].
struct Planner<'a> {
    input: &'a Input,
    traced: &'a Traced<'a>,
    /// Each block's trace and place in it.
    places: Vec<(usize, usize)>,
    /// How many of each block's instructions are on its trace's line: the rest are its cold path's.
    hots: Vec<usize>,
    /// The jumps into each block of the region, by their block and instruction.
    jumps_into: Vec<Vec<(usize, usize)>>,
    /// Where each value is worth its register at a jump into a block whose entry is planned: at its
    /// trace's own jumps, and at edges leaving its line. See Note [Window allocation].
    entered: [Places; 2],
}

impl<'a> Planner<'a> {
    fn new(input: &'a Input, traced: &'a Traced<'a>) -> Self {
        let n = input.blocks.len();
        let mut places = vec![(0, 0); n];
        for (t, trace) in traced.traces.iter().enumerate() {
            for (k, &b) in trace.iter().enumerate() {
                places[b] = (t, k);
            }
        }
        let hots = (0..n)
            .map(|b| {
                let (t, k) = places[b];
                match traced.hot.jumps[b] {
                    Some(jump) if traced.traces[t].get(k + 1).is_some() => jump + 1,
                    _ => input.blocks[b].insts.len(),
                }
            })
            .collect();
        let mut jumps_into = vec![Vec::new(); n];
        for (b, block) in input.blocks.iter().enumerate() {
            for (i, inst) in block.insts.iter().enumerate() {
                if let Kind::Jump(targets) = &inst.kind {
                    for target in targets {
                        if let &Target::Block(to) = target && !jumps_into[to].contains(&(b, i)) {
                            jumps_into[to].push((b, i));
                        }
                    }
                }
            }
        }
        Planner { input, traced, places, hots, jumps_into, entered: Default::default() }
    }

    /// Block `to`'s entry is planned as `entry`: each jump into it makes the values the slots
    /// `entry` holds name at the jump worth their registers there.
    fn planned(&mut self, to: usize, entry: &Contents) {
        let held = entry.held();
        for &(b, i) in &self.jumps_into[to] {
            let hot = &self.traced.hot;
            let own = (hot.next[b] == Some(to) && hot.jumps[b] == Some(i)) || hot.last_jumps[b] == Some((i, to));
            let line = self.line(b, i);
            let place = (self.places[b].1, before(i));
            for slot in held.iter() {
                let Some(number) = hot.numbers[b].iter().find(|number| number.slot == slot && number.start <= place.1 && place.1 <= number.last) else { continue };
                if number.dead {
                    continue;
                }
                let at = self.entered[usize::from(!own)].entry((number.value, line)).or_default();
                if let Err(index) = at.binary_search(&place) {
                    at.insert(index, place);
                }
            }
        }
    }

    /// The line instruction `i` of block `b` is on.
    fn line(&self, b: usize, i: usize) -> usize {
        if i < self.hots[b] { self.places[b].0 } else { self.traced.traces.len() + b }
    }

    /// Where a value is next, from its next place in its line's own code, else its next at an edge
    /// leaving the line.
    fn soonest(own: Option<(usize, usize)>, off: Option<(usize, usize)>) -> Next {
        match (own, off) {
            (Some(at), _) => (0, at),
            (None, Some(at)) => (1, at),
            (None, None) => (2, (usize::MAX, usize::MAX)),
        }
    }

    /// Where `value` on `line` is next live and next worth its register from `place` on: its next
    /// places from `cursors`, which it moves up to `place`, and its next at a jump into a block
    /// whose entry is planned. The worth ranks the values a register is given up by.
    fn looked(&self, cursors: &mut Cursors<'a>, value: u32, line: usize, place: (usize, usize)) -> (Next, Next) {
        let hot: &'a HotPath = &self.traced.hot;
        let cursor = match cursors.0.iter().position(|&(held, on, ..)| held == value && on == line) {
            Some(cursor) => cursor,
            None => {
                cursors.0.push((value, line, place, [hot.live.get(value, line), hot.live_off.get(value, line), hot.worth.get(value, line)]));
                cursors.0.len() - 1
            }
        };
        let (_, _, last, at) = &mut cursors.0[cursor];
        assert!(*last <= place, "the planner reads {value}'s places along line {line} out of order: {place:?} after {last:?}");
        *last = place;
        let [live, off, worth] = at.each_mut().map(|places| {
            while places.first().is_some_and(|&p| p < place) {
                *places = &places[1..];
            }
            places.first().copied()
        });
        let [own_entered, off_entered] = self.entered.each_ref().map(|at| at.get(&(value, line)).and_then(|at| at.get(at.partition_point(|&p| p < place)).copied()));
        (Self::soonest(live, off), Self::soonest(worth.into_iter().chain(own_entered).min(), off.into_iter().chain(off_entered).min()))
    }

    /// Where the values `window` holds in registers and those instruction `i` of block `b` reads
    /// from `operands` are next live and next worth their registers after it.
    fn ahead(&self, window: &Contents, operands: &[Operand], b: usize, i: usize, cursors: &mut Cursors<'a>) -> Ahead {
        let (line, place) = (self.line(b, i), (self.places[b].1, 2 * i + 1));
        let mut ahead = Ahead(SmallVec::new());
        let read = operands.iter().filter(|operand| operand.access.reads()).map(|operand| window.value(operand.slot).expect("an input's value"));
        for value in window.regs.iter().flatten().map(|&(value, _)| value).chain(read) {
            if !ahead.0.iter().any(|&(held, ..)| held == value) {
                let (live, worth) = self.looked(cursors, value, line, place);
                ahead.0.push((value, live, worth));
            }
        }
        ahead
    }

    /// Whether anything reads the stack home of `value` from instruction `i` of block `b` on,
    /// along its line. See Note [Window liveness].
    fn home_read(&self, value: u32, b: usize, i: usize) -> bool {
        self.traced.hot.home_reads.get(value, self.line(b, i)).last().is_some_and(|&last| last >= (self.places[b].1, 2 * i))
    }

    /// The form the next op reading `value` in one form along block `b`'s trace from its start
    /// takes it in, if one does.
    fn next_form(&self, value: u32, b: usize) -> Option<bool> {
        let (t, k) = self.places[b];
        let reads = self.traced.hot.forms.get(value, t);
        reads.get(reads.partition_point(|&(place, _)| place < (k, 0))).map(|&(_, unboxed)| unboxed)
    }

    /// Whether the loops block `b` heads read `value` along them. See Note [Loops].
    fn loop_reads(&self, value: u32, b: usize) -> bool {
        self.traced.hot.loop_reads[b].binary_search(&value).is_ok()
    }

    /// Block `b`'s entry window, from the window `from` that brings it: the values `from` holds
    /// that `b` wants, those live at its start or after along its trace; for a loop's header, the
    /// values the loop reads worth most holding, those `from` brings in their registers and the rest
    /// loaded. Each is in its form if `b` goes on along a trace and isn't a loop's header. See Note
    /// [Window allocation].
    fn entry(&self, from: &Contents, b: usize, continues: bool, cursors: &mut Cursors<'a>) -> Contents {
        let start: BTreeMap<usize, u32> = self.traced.hot.numbers[b].iter().filter(|number| number.start == 0).map(|number| (number.slot, number.value)).collect();
        let header = self.traced.hot.headers[b];
        let (t, k) = self.places[b];
        let mut looked: Vec<(u32, Next, Next)> = Vec::new();
        for &value in start.values() {
            if !looked.iter().any(|&(held, ..)| held == value) {
                let (live, worth) = self.looked(cursors, value, t, (k, 0));
                looked.push((value, live, worth));
            }
        }
        let of = |value: u32| looked.iter().find(|&&(held, ..)| held == value).map(|&(_, live, worth)| (live, worth)).expect("a value a slot holds at the block's start");
        let mut entry = Contents::default();
        let mut held: SmallVec<[u32; WINDOW]> = SmallVec::new();
        // A loop's header holds the values the loop reads that are read soonest along its trace,
        // then those of the lowest slots, as many as the window has registers.
        let mut reads: Vec<(Next, usize, u32)> = Vec::new();
        if header {
            reads = start.iter().filter(|&(_, &value)| self.loop_reads(value, b)).map(|(&slot, &value)| (of(value).1, slot, value)).collect();
            reads.sort_unstable();
            let mut seen: SmallVec<[u32; WINDOW]> = SmallVec::new();
            reads.retain(|&(_, _, value)| !seen.contains(&value) && { seen.push(value); true });
            reads.truncate(WINDOW);
        }
        let kept = |value: u32| if header { reads.iter().any(|&(_, _, read)| read == value) } else { of(value).0.0 < 2 };
        // A register whose value two of `b`'s slots start with values of their own for keeps the
        // first, and the others are split into registers of their own on the way in, as they are
        // in a register already.
        let mut split: SmallVec<[(u32, bool); WINDOW]> = SmallVec::new();
        for reg in 0..WINDOW {
            let Some((ours, unboxed)) = from.regs[reg] else { continue };
            for value in from.names(ours).filter_map(|slot| start.get(&slot).copied()) {
                if !kept(value) || held.contains(&value) {
                    continue;
                }
                held.push(value);
                let unboxed = if continues && !header { unboxed } else { self.next_form(value, b).unwrap_or(unboxed) };
                match entry.regs[reg] {
                    None => entry.regs[reg] = Some((value, unboxed)),
                    Some(_) => split.push((value, unboxed)),
                }
            }
        }
        let mut free: SmallVec<[usize; WINDOW]> = (0..WINDOW).filter(|&reg| entry.regs[reg].is_none()).collect();
        free.sort_by_key(|&reg| from.regs[reg].is_some());
        for (reg, value) in free.into_iter().zip(split) {
            entry.regs[reg] = Some(value);
        }
        held.retain(|value| entry.regs.iter().flatten().any(|&(held, _)| held == *value));
        // The values the header holds that the window doesn't bring are loaded on the way in.
        let loaded: SmallVec<[u32; WINDOW]> = reads.iter().map(|&(_, _, value)| value).filter(|value| !held.contains(value)).collect();
        let free: SmallVec<[usize; WINDOW]> = (0..WINDOW).filter(|&reg| entry.regs[reg].is_none()).collect();
        for (reg, value) in free.into_iter().zip(loaded) {
            entry.regs[reg] = Some((value, self.next_form(value, b).unwrap_or(false)));
            held.push(value);
        }
        let written = self.traced.hot.stale[b];
        let observed = self.traced.hot.observed[b];
        // A slot the block doesn't observe is dead at its entry, but one whose value it holds: an
        // edge into it may bring it dead.
        entry.dead = Slots::every().without(&observed);
        for (&slot, &value) in &start {
            let kept = held.contains(&value);
            if kept || observed.contains(slot) {
                entry.name(slot, value, !(kept && written.contains(slot)));
            }
        }
        entry
    }

    /// A register for a value worth `worth` after an instruction, in the register window `want`
    /// will be, of those not in `taken`, by what `ahead` says of the instruction: one holding nothing, else one holding a
    /// value no longer live, else the one whose value is worth least, of those the one with the
    /// fewest unflushed slots to store, if that is worth less than `worth`; with no `worth`,
    /// whatever value it holds.
    fn free(&self, want: &[Option<(u32, bool)>; WINDOW], window: &Contents, taken: &[usize], ahead: &Ahead, worth: Option<Next>) -> Option<usize> {
        let unused = |value: u32| ahead.liveness(value).0 == 2;
        let key = |reg: usize| match want[reg] {
            None => (2, (0, (0, 0)), std::cmp::Reverse(0)),
            Some((value, _)) => (u8::from(unused(value)), ahead.worth(value), std::cmp::Reverse(window.of(value).map_or(0, |named| named.unflushed))),
        };
        let reg = (0..WINDOW).filter(|reg| !taken.contains(reg)).max_by_key(|&reg| (key(reg), std::cmp::Reverse(reg)))?;
        match (want[reg], worth) {
            (None, _) | (_, None) => Some(reg),
            (Some((value, _)), Some(worth)) => (unused(value) || ahead.worth(value) > worth).then_some(reg),
        }
    }

    /// The code bringing `window`'s registers to `want` before instruction `i` of block `b` runs,
    /// its operands in `operands`, it overwriting `outputs` and rewriting `rewritten`: each value
    /// live after it kept outside `outputs`, where it fits, and the unflushed values let go stored.
    fn settle(&self, window: &mut Contents, mut want: [Option<(u32, bool)>; WINDOW], operands: &[usize], outputs: &[usize], rewritten: &Slots, ahead: &Ahead, b: usize, i: usize) -> SmallVec<[Emit; 16]> {
        let survives = |want: &[Option<(u32, bool)>; WINDOW], value: u32| (0..WINDOW).any(|reg| !outputs.contains(&reg) && want[reg].is_some_and(|(v, _)| v == value));
        // The values live after it, those worth most first, then by the lowest slot naming them.
        let lowest = |value: u32| window.names(value).min().unwrap_or(usize::MAX);
        let mut needed: SmallVec<[(Next, usize, bool, u32); 2 * WINDOW]> = window.regs.iter().chain(want.iter()).flatten()
            .filter(|&&(value, _)| ahead.liveness(value).0 < 2)
            .map(|&(value, unboxed)| (ahead.worth(value), lowest(value), unboxed, value))
            .collect();
        needed.sort_unstable();
        needed.dedup_by_key(|&mut (.., value)| value);
        for (worth, _, unboxed, value) in needed {
            if !survives(&want, value) && let Some(reg) = self.free(&want, window, operands, ahead, Some(worth)) {
                want[reg] = Some((value, unboxed));
            }
        }
        let mut emits = SmallVec::new();
        // An unflushed value let go is stored if anything reads its stack home once this code has
        // run: a bailout before the op, which runs the op from the stack; or, unless the op rewrites
        // its slot, its bailout after it runs, or anything after it.
        let bails = self.input.blocks[b].insts[i].bails();
        for slot in window.unflushed().collect::<SmallVec<[usize; WINDOW]>>() {
            let value = window.value(slot).expect("an unflushed slot's value");
            if survives(&want, value) {
                continue;
            }
            if !bails.before && (rewritten.contains(slot) || !bails.after && !self.home_read(value, b, i + 1)) {
                window.kill(slot);
                continue;
            }
            emits.push(window.store(slot));
            window.flush(slot);
        }
        let holding: SmallVec<[(Loc, u32); WINDOW]> = (0..WINDOW).filter_map(|reg| window.regs[reg].map(|(value, unboxed)| (Loc { reg, unboxed }, value))).collect();
        let wants: SmallVec<[(Loc, From<u32>); WINDOW]> = (0..WINDOW)
            .filter(|&reg| want[reg].is_some() && want[reg] != window.regs[reg])
            .map(|reg| {
                let (value, unboxed) = want[reg].expect("wanted");
                let from = match window.holding(value, unboxed) {
                    Some(_) => From::Held(value),
                    // No register holds it, so each of its slots holds it on its stack home.
                    None => From::Memory(window.of(value).expect("a value a slot holds").home),
                };
                (Loc { reg, unboxed }, from)
            })
            .collect();
        resolve(&holding, &wants, &mut emits);
        window.regs = want;
        emits
    }

    /// Instruction `i` of block `b`, a window op on `operands` at one of `skips`: the code before
    /// it, where it runs, and where it leaves its outputs.
    fn window_op(&self, window: &mut Contents, b: usize, i: usize, operands: &[Operand], skips: &[usize], copy: bool, stack: &Stack, cursors: &mut Cursors<'a>) -> (SmallVec<[Emit; 16]>, At, Written) {
        let mut emits = SmallVec::new();
        // Its stack homes current for it. See Note [Window memory].
        for slot in stack.reads.iter().filter(|&slot| window.is_unflushed(slot)).collect::<SmallVec<[usize; WINDOW]>>() {
            emits.push(window.store(slot));
            window.flush(slot);
        }
        let mut rewritten = Slots::default();
        operands.iter().filter(|operand| operand.access.writes()).for_each(|operand| rewritten.insert(operand.slot));
        let ahead = self.ahead(window, operands, b, i, cursors);
        if copy {
            // A copy renames: its output holds its input's value, which a register must hold.
            let input = operands[0];
            let value = window.value(input.slot).expect("a copy's input's value");
            if window.holding(value, input.unboxed).is_none() {
                let mut want = window.regs;
                let reg = self.free(&want, window, &[], &ahead, None).expect("a register");
                want[reg] = Some((value, input.unboxed));
                emits.extend(self.settle(window, want, &[reg], &[], &Slots::default(), &ahead, b, i));
            }
            return (emits, At::Renamed, Written { unflushed: Slots::of(operands[1].slot), outputs: SmallVec::new() });
        }
        let placed = |skip: usize| {
            let run = run(operands, skip);
            let mut want = window.regs;
            for (operand, &reg) in operands.iter().zip(&run).filter(|(operand, _)| operand.access.reads()) {
                want[reg] = Some((window.value(operand.slot).expect("an input's value"), operand.unboxed));
            }
            let outputs: SmallVec<[usize; WINDOW]> = operands.iter().zip(&run).filter(|(operand, _)| operand.access.writes()).map(|(_, &reg)| reg).collect();
            let mut tried = window.clone();
            let emits = self.settle(&mut tried, want, &run, &outputs, &rewritten, &ahead, b, i);
            (cost(&emits), skip, emits, tried, run)
        };
        let (_, skip, code, settled, run) = skips.iter().map(|&skip| placed(skip)).min_by_key(|&(cost, skip, ..)| (cost, skip)).expect("a window op with a SKIP");
        *window = settled;
        emits.extend(code);
        let outputs = operands.iter().zip(&run).filter(|(operand, _)| operand.access.writes()).map(|(operand, &reg)| (reg, operand.slot, operand.unboxed)).collect();
        (emits, At::Skip(skip), Written { unflushed: rewritten, outputs })
    }

    /// Instruction `i` of block `b`, an emitted op on `operands`: the code before it, its operands'
    /// registers, and where it leaves its outputs. Each input stays where a register holds it in
    /// its form, else takes a free one; each output takes the register of an input not live after
    /// it, else a free one.
    fn emitted_op(&self, window: &mut Contents, b: usize, i: usize, operands: &[Operand], cursors: &mut Cursors<'a>) -> (SmallVec<[Emit; 16]>, At, Written) {
        let ahead = self.ahead(window, operands, b, i, cursors);
        let mut want = window.regs;
        let mut regs: SmallVec<[usize; WINDOW]> = SmallVec::new();
        for operand in operands.iter() {
            let reg = if operand.access.reads() {
                let value = window.value(operand.slot).expect("an input's value");
                match (0..WINDOW).find(|&reg| want[reg] == Some((value, operand.unboxed))) {
                    Some(reg) => reg,
                    None => {
                        let reg = self.free(&want, window, &regs, &ahead, None).expect("a register for an input");
                        want[reg] = Some((value, operand.unboxed));
                        reg
                    }
                }
            } else {
                let spent = regs.iter().copied().zip(operands).find(|&(reg, input)| {
                    input.access.reads() && !operands.iter().zip(&regs).any(|(other, &r)| r == reg && other.access.writes()) && ahead.liveness(want[reg].expect("an input").0).0 == 2
                });
                match spent {
                    Some((reg, _)) => reg,
                    None => self.free(&want, window, &regs, &ahead, None).expect("a register for an output"),
                }
            };
            regs.push(reg);
        }
        let outputs: SmallVec<[usize; WINDOW]> = operands.iter().zip(&regs).filter(|(operand, _)| operand.access.writes()).map(|(_, &reg)| reg).collect();
        let mut rewritten = Slots::default();
        operands.iter().filter(|operand| operand.access.writes()).for_each(|operand| rewritten.insert(operand.slot));
        let emits = self.settle(window, want, &regs, &outputs, &rewritten, &ahead, b, i);
        let outputs = operands.iter().zip(&regs).filter(|(operand, _)| operand.access.writes()).map(|(operand, &reg)| (reg, operand.slot, operand.unboxed)).collect();
        (emits, At::Registers(regs), Written { unflushed: rewritten, outputs })
    }

    /// Block `b`'s allocation, entered with `entry`, its jumps to blocks of the region, and its
    /// bailing instructions' snapshots. The window's symbol table takes each value numbering run of
    /// the block as the instruction it starts in runs.
    fn block(&self, b: usize, entry: &Contents, cursors: &mut Cursors<'a>) -> (BlockOut, Vec<Jumped>, Vec<((usize, usize), SmallVec<[Emit; WINDOW]>)>) {
        let mut runs: Vec<&Number> = self.traced.hot.numbers[b].iter().filter(|number| number.start > 0).collect();
        runs.sort_unstable_by_key(|number| (number.start, number.slot));
        let mut runs = runs.into_iter().peekable();
        let mut window = entry.clone();
        let mut insts = Vec::new();
        let mut jumped = Vec::new();
        let mut snapshots = Vec::new();
        for (i, inst) in self.input.blocks[b].insts.iter().enumerate() {
            for slot in inst.kills.iter() {
                window.kill(slot);
            }
            let start = window.clone();
            let bails = inst.bails();
            let mut out = SmallVec::new();
            let mut stack = Slots::default();
            let (before, at, written) = match &inst.kind {
                Kind::Window { operands, skips, copy, stack: memory } => {
                    stack = memory.writes;
                    self.window_op(&mut window, b, i, operands, skips, *copy, memory, cursors)
                }
                Kind::Emitted { operands } => self.emitted_op(&mut window, b, i, operands, cursors),
                &Kind::Guard(slot) => {
                    let value = window.value(slot).expect("a guarded slot's value");
                    (SmallVec::new(), At::Guard(window.holding(value, false)), Written::default())
                }
                Kind::Leave => (SmallVec::new(), At::Leave(start.clone()), Written::default()),
                Kind::Flush => {
                    let stores = start.stores().into_iter().collect();
                    window.regs = [None; WINDOW];
                    window.flush_all();
                    (stores, At::Nowhere, Written::default())
                }
                Kind::Jump(targets) => {
                    for (j, target) in targets.iter().enumerate() {
                        out.push(match target {
                            &Target::Block(to) => {
                                jumped.push(Jumped { at: i, target: j, to, window: start.clone() });
                                SmallVec::new()
                            }
                            Target::Compiled { window: contents, .. } => start.transfer(contents),
                            Target::Cold => start.stores().into_iter().collect(),
                        });
                    }
                    (SmallVec::new(), At::Nowhere, Written::default())
                }
                Kind::StackWrite(_) | Kind::Neutral => (SmallVec::new(), At::Nowhere, Written::default()),
            };
            // The window its code before it leaves, which a flush's stores leave current.
            if bails.before {
                snapshots.push(((b, crate::trace::before(i)), window.stores()));
            }
            // The values the instruction's events start: its outputs unflushed, but those whose
            // stack homes it writes itself, and the slots it writes on the stack or flushes current
            // there; and those it kills, dead. A run going on with the value its slot holds, as a
            // cold path's first does, changes nothing.
            while let Some(number) = runs.next_if(|number| number.start <= after(i)) {
                if window.value(number.slot) == Some(number.value) {
                    continue;
                }
                match number.dead {
                    true => window.kill(number.slot),
                    false => window.name(number.slot, number.value, !written.unflushed.contains(number.slot) || stack.contains(number.slot)),
                }
            }
            for &(reg, slot, unboxed) in &written.outputs {
                window.regs[reg] = if stack.contains(slot) { None } else { Some((window.value(slot).expect("an output's value"), unboxed)) };
            }
            if bails.after {
                snapshots.push(((b, after(i)), window.stores()));
            }
            insts.push(InstOut { before, at, out });
        }
        (BlockOut { entry: entry.clone(), insts }, jumped, snapshots)
    }
}

/// Allocate the window of the region `traced` is of. See Note [Window allocation].
pub fn allocate(traced: &Traced) -> Allocation {
    let input = traced.input;
    let mut planner = Planner::new(input, traced);
    let n = input.blocks.len();
    let mut entries: Vec<Option<Contents>> = vec![None; n];
    // The window of the heaviest jump into each block from a trace planned already.
    let mut hints: Vec<Option<(u64, Contents)>> = vec![None; n];
    let mut blocks: Vec<Option<BlockOut>> = (0..n).map(|_| None).collect();
    let mut waiting = Vec::new();
    let mut snapshots = BTreeMap::new();
    for trace in &traced.traces {
        let mut cursors = Cursors::default();
        for (k, &b) in trace.iter().enumerate() {
            let entry = match k {
                0 => {
                    let hint = if b == 0 { input.entered.clone() } else { hints[b].take().map(|(_, window)| window).unwrap_or_default() };
                    let entry = planner.entry(&hint, b, false, &mut cursors);
                    planner.planned(b, &entry);
                    entry
                }
                _ => entries[b].clone().expect("a block entered by the jump of the one before it in its trace"),
            };
            entries[b] = Some(entry.clone());
            let (out, jumped, snapped) = planner.block(b, &entry, &mut cursors);
            snapshots.extend(snapped);
            for jump in jumped {
                let to = jump.to;
                // The trace goes on by the jump to its next block that ends its line.
                if trace.get(k + 1) == Some(&to) && jump.at + 1 == planner.hots[b] {
                    let entry = planner.entry(&jump.window, to, true, &mut cursors);
                    planner.planned(to, &entry);
                    entries[to] = Some(entry);
                } else if entries[to].is_none() {
                    let weight = input.blocks[b].weights.iter().find(|&&(target, _)| target == to).map_or(0, |&(_, weight)| weight);
                    if hints[to].as_ref().is_none_or(|&(heaviest, _)| weight > heaviest) {
                        hints[to] = Some((weight, jump.window.clone()));
                    }
                }
                waiting.push((b, jump));
            }
            blocks[b] = Some(out);
        }
    }
    let mut blocks: Vec<BlockOut> = blocks.into_iter().map(|block| block.expect("every block in a trace")).collect();
    for (b, jump) in waiting {
        let entry = entries[jump.to].as_ref().expect("every block's entry");
        blocks[b].insts[jump.at].out[jump.target] = jump.window.transfer(entry);
    }
    Allocation { blocks, snapshots }
}

#[cfg(test)]
mod tests {
    //! Regions are built as the allocator's input, allocated, and the allocation verified by
    //! [`check`]; costs are counted in the allocation's code along given paths.

    use super::*;
    use crate::trace::tests::Rng;

    fn operand(slot: usize, access: Access) -> Operand {
        Operand { slot, access, unboxed: false, accumulated: false }
    }

    /// The `SKIP`s a window op on `operands` fits at: a test op has a stencil at each.
    fn skips(operands: &[Operand]) -> SmallVec<[usize; WINDOW]> {
        let accumulated: SmallVec<[usize; WINDOW]> = (0..operands.len()).filter(|&i| operands[i].accumulated).collect();
        (0..WINDOW).filter(|&skip| crate::window::fits(&accumulated, operands.len(), skip)).collect()
    }

    fn window(operands: &[Operand]) -> Kind {
        Kind::Window { operands: operands.iter().copied().collect(), skips: skips(operands), copy: false, stack: Stack::default() }
    }

    fn bin(a: usize, b: usize, d: usize) -> Kind { window(&[operand(a, Access::Read), operand(b, Access::Read), operand(d, Access::Write)]) }
    fn out(d: usize) -> Kind { window(&[operand(d, Access::Write)]) }
    fn test(a: usize) -> Kind { window(&[operand(a, Access::Read)]) }
    fn copy(a: usize, d: usize) -> Kind {
        let operands = [operand(a, Access::Read), operand(d, Access::Write)];
        Kind::Window { operands: operands.into_iter().collect(), skips: skips(&operands), copy: true, stack: Stack::default() }
    }
    /// An op taking `k` in the accumulator, and leaving `d` there.
    fn index(t: usize, k: usize, d: usize) -> Kind {
        let acc = |slot: usize, access: Access| Operand { accumulated: true, ..operand(slot, access) };
        window(&[operand(t, Access::Read), acc(k, Access::Read), acc(d, Access::Write)])
    }
    /// A double op, on its operands unboxed.
    fn fadd(a: usize, b: usize, d: usize) -> Kind {
        let x = |slot: usize, access: Access| Operand { unboxed: true, ..operand(slot, access) };
        window(&[x(a, Access::Read), x(b, Access::Read), x(d, Access::Write)])
    }
    fn emitted(a: usize, b: usize, d: usize) -> Kind {
        Kind::Emitted { operands: [operand(a, Access::Read), operand(b, Access::Read), operand(d, Access::Write)].into_iter().collect() }
    }
    fn jump(targets: &[usize]) -> Kind {
        Kind::Jump(targets.iter().map(|&to| Target::Block(to)).collect())
    }

    fn slots(list: &[usize]) -> Slots {
        let mut slots = Slots::default();
        list.iter().for_each(|&slot| slots.insert(slot));
        slots
    }

    /// The region of `blocks`, entered empty, each edge weighing as `weights` says and else 1, a
    /// block weighing the edges into it.
    fn region(blocks: Vec<Vec<Kind>>, weights: &[((usize, usize), u64)]) -> Input {
        let weight = |from: usize, to: usize| weights.iter().find(|&&(edge, _)| edge == (from, to)).map_or(1, |&(_, w)| w);
        let mut blocks: Vec<BlockIn> = blocks
            .into_iter()
            .enumerate()
            .map(|(b, kinds)| {
                let mut edges: SmallVec<[(usize, u64); 2]> = SmallVec::new();
                for kind in &kinds {
                    if let Kind::Jump(targets) = kind {
                        for target in targets {
                            if let &Target::Block(to) = target && !edges.iter().any(|&(t, _)| t == to) {
                                edges.push((to, weight(b, to)));
                            }
                        }
                    }
                }
                BlockIn { id: b, weight: 0, ran: true, weights: edges, classes: Vec::new(), insts: kinds.into_iter().map(|kind| Inst { kills: Slots::default(), bails: Bails::default(), kind }).collect() }
            })
            .collect();
        let ins: Vec<u64> = (0..blocks.len()).map(|to| blocks.iter().flat_map(|block| block.weights.iter()).filter(|&&(t, _)| t == to).map(|&(_, w)| w).sum()).collect();
        for (b, block) in blocks.iter_mut().enumerate() {
            block.weight = ins[b].max(u64::from(b == 0));
        }
        Input { blocks, entered: Contents::default(), policy: Policy::Unidirectional }
    }

    /// `input`'s allocation, which must check.
    fn allocated(input: &Input) -> Allocation {
        let allocation = allocate(&traced(input));
        if let Err(error) = check(input, &allocation) {
            panic!("{error}\n{input:?}\n{allocation:?}");
        }
        allocation
    }

    /// The code a path through the blocks it lists runs from the region's entry: each block
    /// visited with its instructions' code up to the jump it leaves by, each jump's, and the
    /// snapshot of each leave it passes, which a path leaving there runs.
    #[derive(Debug, Default)]
    struct Ran {
        visits: Vec<(usize, Vec<Emit>)>,
        jumps: Vec<((usize, usize), Vec<Emit>)>,
        leaves: Vec<Vec<Emit>>,
    }

    /// The code the path through the blocks `path` runs. It takes each jump to the path's next
    /// block, and falls through every other it can.
    fn along(input: &Input, allocation: &Allocation, path: &[usize]) -> Ran {
        let mut ran = Ran::default();
        let mut at = 0;
        loop {
            let b = path[at];
            let mut visit = if at == 0 { input.entered.transfer(&allocation.blocks[0].entry).to_vec() } else { Vec::new() };
            let mut next = None;
            let insts = &input.blocks[b].insts;
            for (i, (inst, placed)) in insts.iter().zip(&allocation.blocks[b].insts).enumerate() {
                visit.extend(placed.before.iter().copied());
                match &inst.kind {
                    Kind::Leave => ran.leaves.push(allocation.snapshots[&(b, before(i))].to_vec()),
                    Kind::Jump(targets) => {
                        let taken = path.get(at + 1).and_then(|&to| targets.iter().position(|target| matches!(target, &Target::Block(t) if t == to)));
                        match taken {
                            Some(j) => {
                                ran.jumps.push(((b, path[at + 1]), placed.out[j].to_vec()));
                                next = Some(at + 1);
                            }
                            None if i + 1 == insts.len() => assert!(at + 1 == path.len(), "the path's next block is no target of block {b}'s last jump"),
                            None => {}
                        }
                    }
                    _ => {}
                }
                if next.is_some() {
                    break;
                }
            }
            ran.visits.push((b, visit));
            match next {
                Some(next) => at = next,
                None => return ran,
            }
        }
    }

    fn loads(emits: &[Emit]) -> usize {
        emits.iter().filter(|emit| matches!(emit, Emit::Load { .. })).count()
    }

    fn stores(emits: &[Emit]) -> usize {
        emits.iter().filter(|emit| matches!(emit, Emit::Store { .. })).count()
    }

    /// Moves between a register's halves: a box or an unbox.
    fn conversions(emits: &[Emit]) -> usize {
        emits.iter().filter(|emit| matches!(emit, Emit::Move { dst, src } if dst.unboxed != src.unboxed)).count()
    }

    fn loads_of(emits: &[Emit], slot: usize) -> usize {
        emits.iter().filter(|emit| matches!(emit, &&Emit::Load { slot: s, .. } if s == slot)).count()
    }

    fn stores_of(emits: &[Emit], slot: usize) -> usize {
        emits.iter().filter(|emit| matches!(emit, &&Emit::Store { slot: s, .. } if s == slot)).count()
    }

    /// The code a path ran in its blocks and on its jumps.
    fn everything(ran: &Ran) -> Vec<Emit> {
        ran.visits.iter().flat_map(|(_, emits)| emits.iter().copied()).chain(ran.jumps.iter().flat_map(|(_, emits)| emits.iter().copied())).collect()
    }

    /// The code each visit of block `b` after its first ran.
    fn rounds(ran: &Ran, b: usize) -> Vec<&Vec<Emit>> {
        ran.visits.iter().filter(|(visited, _)| *visited == b).map(|(_, emits)| emits).skip(1).collect()
    }

    /// Random contents of the window over the values `values` partitions slots into, each known by
    /// its index there: each register holding none, or a value, which all its slots or its first
    /// hold in the table, some of them unflushed. A value may be in two registers, in either form.
    fn random_contents(rng: &mut Rng, values: &[Slots]) -> Contents {
        let mut contents = Contents::default();
        for reg in 0..WINDOW {
            let unboxed = rng.below(3) == 0;
            // Another copy of a value a register holds already.
            if rng.below(6) == 0 && let Some((value, _)) = contents.regs[..reg].iter().flatten().next().copied() {
                contents.regs[reg] = Some((value, unboxed));
                continue;
            }
            let value = rng.below(values.len());
            if rng.below(2) == 0 || contents.regs.iter().flatten().any(|&(v, _)| v == value as u32) {
                continue;
            }
            contents.regs[reg] = Some((value as u32, unboxed));
            let names: Vec<usize> = if rng.below(2) == 0 { values[value].iter().collect() } else { values[value].iter().take(1).collect() };
            for slot in names {
                contents.name(slot, value as u32, rng.below(2) != 0);
            }
        }
        contents
    }

    /// A random partition of `count` slots into values: most slots alone, some pairs one value.
    fn random_values(rng: &mut Rng, count: usize) -> Vec<Slots> {
        let mut values: Vec<Slots> = (0..count).map(Slots::of).collect();
        if count > 1 && rng.below(2) == 0 {
            let (a, b) = (rng.below(count), rng.below(count));
            if a != b {
                let mut both = values[a];
                both.union(&values[b]);
                values = values.into_iter().enumerate().filter(|&(slot, _)| slot != a && slot != b).map(|(_, value)| value).collect();
                values.push(both);
            }
        }
        values
    }

    /// A random region of up to 7 blocks over 6 slots, of every kind of instruction, every block
    /// reachable from the first, entered with random contents half the time. A block may jump to
    /// one of its targets from inside it alone, leaving code after a trace's jump into it. No block's context
    /// claims slots equal, as a random region's paths needn't make them so. An instruction kills a
    /// slot only where its block writes the slot after it with no code reading it, and no jump,
    /// before, as a correct program's return does: bailouts, leaves and flushes may come between.
    fn random_input(rng: &mut Rng) -> Input {
        const SLOTS: usize = 6;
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
        let mut weights = Vec::new();
        let blocks = (0..n)
            .map(|b| {
                let mut kinds = Vec::new();
                for _ in 0..rng.below(8) {
                    let (x, y, z) = (rng.below(SLOTS), rng.below(SLOTS), rng.below(SLOTS));
                    kinds.push(match rng.below(15) {
                        0 => bin(x, y, z),
                        1 => copy(x, y),
                        2 => out(x),
                        3 => test(x),
                        4 => emitted(x, y, z),
                        5 => index(x, y, z),
                        6 => fadd(x, y, z),
                        7 => Kind::Emitted { operands: [x, y, z].iter().enumerate().map(|(i, &slot)| Operand { unboxed: true, ..operand(slot, if i < 2 { Access::Read } else { Access::Write }) }).collect() },
                        8 => {
                            let operands = [operand(x, Access::Read), operand(y, Access::Write)];
                            let stack = Stack { reads: slots(&[z]), writes: if rng.below(2) == 0 { slots(&[z]) } else { Slots::default() } };
                            Kind::Window { operands: operands.into_iter().collect(), skips: skips(&operands), copy: false, stack }
                        }
                        9 => Kind::StackWrite(slots(&[x])),
                        10 => Kind::Leave,
                        11 if rng.below(3) == 0 => Kind::Flush,
                        12 => Kind::Neutral,
                        13 if !targets[b].is_empty() => jump(&[targets[b][rng.below(targets[b].len())]]),
                        _ => Kind::Guard(x),
                    });
                }
                // One target jumped to from inside the block alone, so that a trace going on into it
                // leaves a cold path after its jump.
                let mut rest = targets[b].clone();
                if !rest.is_empty() && rng.below(3) == 0 {
                    let early = rest.remove(rng.below(rest.len()));
                    kinds.insert(rng.below(kinds.len() + 1), jump(&[early]));
                }
                if rest.is_empty() {
                    kinds.push(Kind::Leave);
                } else {
                    let mut last: SmallVec<[Target; 2]> = rest.iter().map(|&to| Target::Block(to)).collect();
                    match rng.below(6) {
                        0 => last.push(Target::Cold),
                        1 => last.push(Target::Compiled { window: random_contents(rng, &(0..SLOTS).map(Slots::of).collect::<Vec<_>>()), classes: Vec::new() }),
                        _ => {}
                    }
                    kinds.push(Kind::Jump(last));
                }
                for &to in &targets[b] {
                    weights.push(((b, to), 1 + rng.below(100) as u64));
                }
                kinds
            })
            .collect();
        let mut input = region(blocks, &weights);
        for inst in input.blocks.iter_mut().flat_map(|block| block.insts.iter_mut()) {
            inst.bails = Bails { before: rng.below(8) == 0, after: !matches!(inst.kind, Kind::Jump(_)) && rng.below(8) == 0 };
        }
        for block in &mut input.blocks {
            for i in 1..block.insts.len() {
                let slot = rng.below(SLOTS);
                if rng.below(3) != 0 {
                    continue;
                }
                // The first instruction from here that reads it, leaves the block, or writes it.
                let next = block.insts[i..].iter().map(|inst| (code_accesses(&inst.kind), matches!(inst.kind, Kind::Jump(_)))).find(|((reads, writes), jumps)| reads.contains(slot) || *jumps || writes.contains(slot));
                if let Some(((reads, writes), false)) = next && !reads.contains(slot) && writes.contains(slot) {
                    block.insts[i].kills.insert(slot);
                }
            }
        }
        if rng.below(2) == 0 {
            let values = random_values(rng, SLOTS);
            input.entered = random_contents(rng, &values);
        }
        input
    }

    /// The slots `kind`'s code reads, and those it writes: the operands an op reads and writes, the
    /// slot a guard tests, and the stack homes a window op or a stack write writes.
    fn code_accesses(kind: &Kind) -> (Slots, Slots) {
        let (mut reads, mut writes) = (Slots::default(), Slots::default());
        let mut operands = |operands: &[Operand]| {
            for operand in operands {
                if operand.access.reads() {
                    reads.insert(operand.slot);
                }
                if operand.access.writes() {
                    writes.insert(operand.slot);
                }
            }
        };
        match kind {
            Kind::Window { operands: ops, stack, .. } => {
                operands(ops);
                reads.union(&stack.reads);
                writes.union(&stack.writes);
            }
            Kind::Emitted { operands: ops } => operands(ops),
            &Kind::Guard(slot) => reads.insert(slot),
            Kind::StackWrite(written) => writes.union(written),
            Kind::Leave | Kind::Flush | Kind::Jump(_) | Kind::Neutral => {}
        }
        (reads, writes)
    }

    /// Random regions are allocated, and every allocation checks.
    #[test]
    fn random_regions_allocate_correctly() {
        let mut rng = Rng(0x2545f4914f6cdd1d);
        for _ in 0..2000 {
            allocated(&random_input(&mut rng));
        }
    }

    /// The code moving from any contents of the window to any others makes the code entered with
    /// the others correct, and moves contents to themselves with none; filling contents from the
    /// stack does from an empty window, and storing them leaves the stack current.
    #[test]
    fn contents_move_into_any_others() {
        const SLOTS: usize = 6;
        let all = slots(&(0..SLOTS).collect::<Vec<_>>());
        let mut rng = Rng(0x5851f42d4c957f2d);
        for _ in 0..5000 {
            let values = random_values(&mut rng, SLOTS);
            let (from, to) = (random_contents(&mut rng, &values), random_contents(&mut rng, &values));
            // The slots of a value are one value wherever the code runs.
            let mut classes = vec![None; SLOTS];
            for (class, value) in values.iter().enumerate() {
                value.iter().for_each(|slot| classes[slot] = Some(class as u32));
            }
            let what = || format!("{from} to {to}: {:?}", from.transfer(&to));
            let mut state = State::entered(&from, &classes, 0);
            state.run(&from.transfer(&to), &what).unwrap();
            state.establishes(&to, &classes, &all, &what).unwrap();
            assert!(from.transfer(&from).is_empty(), "{from} to itself: {:?}", from.transfer(&from));
            let mut empty = State::entered(&Contents::default(), &classes, 0);
            empty.run(&to.loads(), &what).unwrap();
            empty.establishes(&to, &classes, &all, &what).unwrap();
            let mut stored = State::entered(&from, &classes, 0);
            stored.run(&from.stores(), &what).unwrap();
            for slot in all.iter() {
                stored.stored(slot, &what).unwrap();
            }
        }
    }

    /// The checker accepts an allocation that is right, and rejects each of the ways it can be
    /// wrong.
    #[test]
    fn the_checker_rejects_wrong_allocations() {
        // 0 makes slot 0, reads slot 1, and goes to 1, which reads slot 0 and leaves.
        let input = region(vec![vec![out(0), test(1), jump(&[1])], vec![test(0), Kind::Leave]], &[]);
        let w = |reg: usize| Loc { reg, unboxed: false };
        // Slot 0 unflushed in w0.
        let mut entry = Contents::default();
        entry.regs[0] = Some((0, false));
        entry.name(0, 0, false);
        let place = |before: &[Emit], at: At, out: Vec<Vec<Emit>>| InstOut {
            before: before.iter().copied().collect(),
            at,
            out: out.into_iter().map(|emits| emits.into_iter().collect()).collect(),
        };
        let right = || Allocation {
            blocks: vec![
                BlockOut {
                    entry: Contents::default(),
                    insts: vec![
                        place(&[], At::Skip(0), vec![]),
                        place(&[Emit::Load { reg: 1, slot: 1, unboxed: false }], At::Skip(1), vec![]),
                        place(&[], At::Nowhere, vec![vec![]]),
                    ],
                },
                BlockOut { entry: entry.clone(), insts: vec![place(&[], At::Skip(0), vec![]), place(&[], At::Leave(entry.clone()), vec![])] },
            ],
            snapshots: [((1, before(1)), [Emit::Store { slot: 0, reg: 0, unboxed: false }].into_iter().collect())].into_iter().collect(),
        };
        assert_eq!(check(&input, &right()), Ok(()));
        let scratch = Loc { reg: SCRATCH, unboxed: false };
        let wrongs: [(&str, Box<dyn Fn(&mut Allocation)>); 10] = [
            ("the input isn't loaded", Box::new(|a: &mut Allocation| a.blocks[0].insts[1].before.clear())),
            ("the op reads another register", Box::new(|a: &mut Allocation| a.blocks[0].insts[1].at = At::Skip(2))),
            ("the op runs where it has no stencil", Box::new(|a: &mut Allocation| a.blocks[0].insts[0].at = At::Skip(WINDOW))),
            ("the leave doesn't store slot 0", Box::new(|a: &mut Allocation| a.snapshots.get_mut(&(1, before(1))).expect("the leave's").clear())),
            ("the leave has no snapshot", Box::new(|a: &mut Allocation| {
                a.snapshots.clear();
            })),
            ("the jump leaves slot 0 in another register", Box::new(move |a: &mut Allocation| a.blocks[0].insts[2].out[0].push(Emit::Move { dst: w(0), src: w(1) }))),
            ("block 1 claims slot 0 flushed", Box::new(|a: &mut Allocation| a.blocks[1].entry.flush(0))),
            ("the leave's window claims slot 0 flushed", Box::new(|a: &mut Allocation| {
                let At::Leave(window) = &mut a.blocks[1].insts[1].at else { unreachable!("the leave") };
                window.flush(0);
            })),
            ("slot 1 is kept in SCRATCH across the op before it", Box::new(move |a: &mut Allocation| {
                a.blocks[0].insts[0].before.push(Emit::Load { reg: SCRATCH, slot: 1, unboxed: false });
                a.blocks[0].insts[1].before = [Emit::Move { dst: w(1), src: scratch }].into_iter().collect();
            })),
            ("the jump's code is before it", Box::new(move |a: &mut Allocation| a.blocks[0].insts[2].before.push(Emit::Move { dst: w(2), src: w(0) }))),
        ];
        for (what, wrong) in wrongs {
            let mut allocation = right();
            wrong(&mut allocation);
            assert!(check(&input, &allocation).is_err(), "{what}: {allocation:?}");
        }
    }

    /// The jump a trace goes on into its next block by moves no value from one register to
    /// another: the block is entered with the values the window holds at the jump, where they are.
    /// It may store values the block isn't entered with unflushed, and copy a register whose value
    /// two of the block's slots start with values of their own for into another. Into a loop's
    /// header, it may also fill registers with what the loop reads, from the stack or from other
    /// registers, and convert a value in its register into the form the loop takes it in.
    #[test]
    fn a_trace_goes_on_with_no_moves() {
        let mut rng = Rng(0x9e3779b97f4a7c15);
        let mut checked = 0;
        for _ in 0..1000 {
            let input = random_input(&mut rng);
            let allocation = allocated(&input);
            let Traced { traces, hot, .. } = traced(&input);
            for pair in traces.iter().flat_map(|trace| trace.windows(2)) {
                let (b, to) = (pair[0], pair[1]);
                let i = hot.jumps[b].expect("a block its trace goes on from jumps on");
                let Kind::Jump(targets) = &input.blocks[b].insts[i].kind else { panic!("block {b}'s instruction {i} is its trace's jump") };
                let j = targets.iter().position(|target| matches!(target, &Target::Block(t) if t == to)).expect("the jump to the trace's next block");
                let edge = &allocation.blocks[b].insts[i].out[j];
                // A copy leaves its destination with what a register no move fills holds, in the
                // form the entry keeps that register in, whether it reads that register or another
                // copy of it.
                let mut copied: Vec<(Loc, Loc)> = Vec::new();
                for emit in edge {
                    if let Emit::Move { dst, src } = *emit {
                        let from = copied.iter().find(|&&(copy, _)| copy == src).map_or(src, |&(_, from)| from);
                        copied.retain(|&(copy, _)| copy != dst);
                        copied.push((dst, from));
                    }
                }
                let entry = &allocation.blocks[to].entry;
                let filled = |loc: Loc| copied.iter().any(|&(copy, _)| copy == loc);
                let copies = |dst: Loc| copied.iter().find(|&&(copy, _)| copy == dst).is_some_and(|&(_, from)| {
                    !filled(from) && entry.regs[from.reg].is_some_and(|(_, unboxed)| unboxed == from.unboxed) && dst.unboxed == from.unboxed
                });
                let allowed = |emit: &Emit| match *emit {
                    Emit::Store { .. } => true,
                    Emit::Load { .. } => hot.headers[to],
                    Emit::Move { dst, .. } => hot.headers[to] || copies(dst),
                };
                assert!(edge.iter().all(allowed), "{b} -> {to} goes on along its trace and moves: {edge:?}");
                checked += 1;
            }
        }
        assert!(checked > 500, "only {checked} jumps went on along a trace");
    }

    /// A loop whose values fit in the window loads, stores and converts nothing as it goes round,
    /// its back edge included. A double it keeps unboxed stays unboxed round it, and a value it
    /// reads but doesn't write, unflushed on the way in, is stored on the way in or out, not in the
    /// loop.
    #[test]
    fn a_loop_that_fits_runs_without_memory_traffic() {
        // 0 sets 0 and 1; 1 heads the loop, which adds 0 into 3 as doubles and 1 into 2 boxed, and
        // goes back round to 1, else out to 2, which reads both sums.
        let input = region(
            vec![vec![out(0), out(1), jump(&[1])], vec![fadd(3, 0, 3), bin(1, 2, 2), jump(&[1, 2])], vec![test(2), test(3), Kind::Leave]],
            &[((1, 1), 100), ((1, 2), 1)],
        );
        let ran = along(&input, &allocated(&input), &[0, 1, 1, 1, 1, 2]);
        for (round, emits) in rounds(&ran, 1).iter().enumerate() {
            assert_eq!((loads(emits), stores(emits), conversions(emits)), (0, 0, 0), "round {}: {emits:?}", round + 1);
        }
        for ((from, to), emits) in &ran.jumps {
            if (*from, *to) == (1, 1) {
                assert_eq!((loads(emits), stores(emits), conversions(emits)), (0, 0, 0), "the back edge: {emits:?}");
            }
        }
    }

    /// A value rewritten before anything reads it or its stack home is never stored, and an
    /// unflushed value is stored only where something reads the stack.
    #[test]
    fn dead_values_are_not_stored() {
        // 0 writes slot 0 twice, reads others between, and goes on to 1, which leaves.
        let input = region(vec![vec![out(0), test(1), out(0), test(2), jump(&[1])], vec![Kind::Leave]], &[]);
        let ran = along(&input, &allocated(&input), &[0, 1]);
        assert_eq!(stores(&everything(&ran)), 0, "no store on the way to the leave: {ran:?}");
        assert_eq!(stores_of(&ran.leaves[0], 0), 1, "the leave stores slot 0's last value once: {ran:?}");
    }

    /// A bailout reads every slot, so the checker rejects an allocation leaving one stale there:
    /// one rewritten after the bailout, which the allocator stores for it, and one an entry window
    /// says is dead though the block bails out before it writes the slot.
    #[test]
    fn the_checker_rejects_stale_slots_at_bailouts() {
        fn unstored<C: FromIterator<Emit>>(emits: &[Emit]) -> C {
            emits.iter().copied().filter(|emit| !matches!(emit, Emit::Store { slot: 0, .. })).collect()
        }
        // Nothing but the bailout at 2 reads slot 0's value before 3 rewrites it.
        let mut input = region(vec![vec![out(0), test(1), test(2), out(0), Kind::Leave]], &[]);
        input.blocks[0].insts[2].bails.before = true;
        let mut allocation = allocated(&input);
        let bailing = (0, before(2));
        let stored = stores_of(&allocation.snapshots[&bailing], 0) + (0..=2).map(|i| stores_of(&allocation.blocks[0].insts[i].before, 0)).sum::<usize>();
        assert_eq!(stored, 1, "slot 0 is stored once for the bailout: {allocation:?}");
        let snapshot = unstored(&allocation.snapshots[&bailing]);
        allocation.snapshots.insert(bailing, snapshot);
        for i in 0..=2 {
            allocation.blocks[0].insts[i].before = unstored(&allocation.blocks[0].insts[i].before);
        }
        assert!(check(&input, &allocation).is_err(), "slot 0 is stale at the bailout: {allocation:?}");
        // Block 1 bails out before it rewrites slot 0, which block 0 made.
        let mut input = region(vec![vec![out(0), jump(&[1])], vec![test(1), out(0), Kind::Leave]], &[]);
        input.blocks[1].insts[0].bails.before = true;
        let mut allocation = allocated(&input);
        allocation.blocks[1].entry.kill(0);
        allocation.blocks[0].insts[1].out[0] = unstored(&allocation.blocks[0].insts[1].out[0]);
        let bailing = (1, before(0));
        let snapshot = unstored(&allocation.snapshots[&bailing]);
        allocation.snapshots.insert(bailing, snapshot);
        assert!(check(&input, &allocation).is_err(), "block 1's entry claims slot 0 dead: {allocation:?}");
    }

    /// A value a return kills is never stored, though bailouts come after it.
    #[test]
    fn killed_values_are_never_stored() {
        let mut input = region(vec![vec![out(3), test(0), test(1), Kind::Leave]], &[]);
        input.blocks[0].insts[1].kills = slots(&[3]);
        input.blocks[0].insts[2].bails.before = true;
        let allocation = allocated(&input);
        let ran = along(&input, &allocation, &[0]);
        let snapshots: Vec<&SmallVec<[Emit; WINDOW]>> = allocation.snapshots.values().collect();
        assert_eq!(stores_of(&everything(&ran), 3) + snapshots.iter().map(|snapshot| stores_of(snapshot, 3)).sum::<usize>(), 0, "{allocation:?}");
    }

    /// A value no longer in a register is stored only if something reads its stack home later: one
    /// whose slot the next block rewrites before it observes it isn't, though nothing in its own
    /// block rewrites it.
    #[test]
    fn values_nothing_uses_on_the_stack_are_not_stored() {
        // 0 makes slot 0's value, then eight more that it reads, pushing 0's out of the window.
        let mut first: Vec<Kind> = (0..=WINDOW).map(out).collect();
        first.extend((1..=WINDOW).map(test));
        first.push(jump(&[1]));
        let input = region(vec![first, vec![out(0), Kind::Leave]], &[]);
        let ran = along(&input, &allocated(&input), &[0, 1]);
        assert_eq!(stores_of(&everything(&ran), 0), 0, "{ran:?}");
    }

    /// A copy of a value a register holds emits no code: the copy's slot names the same value.
    #[test]
    fn a_copy_of_a_held_value_emits_nothing() {
        let input = region(vec![vec![out(0), copy(0, 1), test(1), test(0), Kind::Leave]], &[]);
        let allocation = allocated(&input);
        let copied = &allocation.blocks[0].insts[1];
        assert!(copied.before.is_empty() && copied.at == At::Renamed, "the copy: {copied:?}");
        assert_eq!(loads(&everything(&along(&input, &allocation, &[0]))), 0);
    }

    /// Slots a loop header's context knows hold one value share one register. The loop reads nine
    /// slots, two of them one value, so only sharing that value's register keeps all it reads in
    /// the window: it loads nothing as it goes round.
    #[test]
    fn slots_of_one_class_share_a_register() {
        // 0 copies 0 to 1; 1 heads the loop, which reads 0 to 8 and writes none, so every jump into
        // it brings 0 and 1 equal.
        let mut body: Vec<Kind> = (0..=WINDOW).map(test).collect();
        body.push(jump(&[1, 2]));
        let mut input = region(vec![vec![copy(0, 1), jump(&[1])], body, vec![Kind::Leave]], &[((1, 1), 100), ((1, 2), 1)]);
        input.blocks[1].classes = vec![Some(0), Some(0)];
        let ran = along(&input, &allocated(&input), &[0, 1, 1, 1, 2]);
        for (round, emits) in rounds(&ran, 1).iter().enumerate() {
            assert_eq!(loads(emits), 0, "round {}: {emits:?}", round + 1);
        }
        for ((from, to), emits) in &ran.jumps {
            if (*from, *to) == (1, 1) {
                assert_eq!(loads(emits), 0, "the back edge: {emits:?}");
            }
        }
    }

    /// An op whose inputs are already where it can take them has no code before it: an emitted op,
    /// which runs on any registers, and an op taking its input in the accumulator, where the op
    /// before it left it.
    #[test]
    fn ops_run_where_their_inputs_are() {
        // The value it takes there is rewritten before anything reads it, as an expression's
        // temporary may be.
        let input = region(vec![vec![out(0), out(1), emitted(0, 1, 2), index(0, 2, 3), index(0, 3, 4), test(4), out(3), Kind::Leave]], &[]);
        let allocation = allocated(&input);
        for i in [2, 4] {
            assert!(allocation.blocks[0].insts[i].before.is_empty(), "instruction {i}: {:?}", allocation.blocks[0].insts[i]);
        }
    }

    /// A block entered from several places holds at its entry only values live along its trace:
    /// no edge into it loads one that isn't.
    #[test]
    fn entry_windows_hold_only_wanted_values() {
        // 0 reads 0 and 1 and goes to 1 or 2; 1 flushes, emptying the window, and goes to 2; 2
        // reads only 3.
        let input = region(vec![vec![test(0), test(1), jump(&[1, 2])], vec![Kind::Flush, jump(&[2])], vec![test(3), Kind::Leave]], &[]);
        let allocation = allocated(&input);
        for path in [&[0, 2][..], &[0, 1, 2][..]] {
            for ((from, to), emits) in &along(&input, &allocation, path).jumps {
                if *to == 2 {
                    assert_eq!((loads_of(emits, 0), loads_of(emits, 1)), (0, 0), "{from} -> 2: {emits:?}");
                }
            }
        }
    }

    /// When the window is full, a value worth its register further along the trace keeps it before
    /// one worth it only on an edge leaving it, even if that edge comes sooner.
    #[test]
    fn the_trace_comes_before_edges_leaving_it() {
        // 0 reads 0 to 7, filling the window, then makes 8, which needs a register; an edge to 2,
        // which reads only 7, leaves the trace; the trace goes on to read 0 to 6 and 8.
        let mut first: Vec<Kind> = (0..WINDOW).map(test).collect();
        first.push(out(WINDOW));
        first.push(jump(&[2]));
        first.extend((0..=WINDOW).filter(|&slot| slot != WINDOW - 1).map(test));
        first.push(jump(&[1]));
        let input = region(vec![first, vec![Kind::Leave], vec![test(WINDOW - 1), Kind::Leave]], &[((0, 1), 100), ((0, 2), 1)]);
        let ran = along(&input, &allocated(&input), &[0, 1]);
        assert_eq!(loads(&everything(&ran)), WINDOW, "each value read on the trace is loaded once: {ran:?}");
    }

    /// A jump into a block whose entry is planned keeps what that entry holds over values nothing
    /// ahead reads: a loop's back edge brings its header's values in their registers.
    #[test]
    fn a_jump_into_a_planned_block_keeps_what_it_holds() {
        // 0 enters the loop 1 -> 2 -> 1: 1 reads 0, and 2 reads 1 to 6, which the header holds with
        // 0, then makes 7 and 8, which nothing reads, before going back.
        let mut back: Vec<Kind> = (1..WINDOW - 1).map(test).collect();
        back.push(out(WINDOW - 1));
        back.push(out(WINDOW));
        back.push(jump(&[1]));
        let input = region(vec![vec![jump(&[1])], vec![test(0), jump(&[2, 3])], back, vec![Kind::Leave]], &[((1, 2), 100), ((1, 3), 1), ((2, 1), 100)]);
        let ran = along(&input, &allocated(&input), &[0, 1, 2, 1]);
        assert_eq!(loads_of(&everything(&ran), 0), 1, "slot 0 is loaded once, not on the back edge: {ran:?}");
    }

    /// Slots an op writes on the stack itself, and a stack write's, are read from the stack after
    /// it, not from registers holding their old values; an unflushed value whose slot the stack
    /// write replaces is never stored.
    #[test]
    fn values_changed_on_the_stack_are_reloaded() {
        let sets = Kind::Window { operands: SmallVec::new(), skips: (0..WINDOW).collect(), copy: false, stack: Stack { reads: slots(&[0]), writes: slots(&[0]) } };
        let input = region(vec![vec![out(0), out(1), sets, Kind::StackWrite(slots(&[1])), test(0), test(1), Kind::Leave]], &[]);
        let emits = everything(&along(&input, &allocated(&input), &[0]));
        assert_eq!((loads_of(&emits, 0), loads_of(&emits, 1)), (1, 1), "{emits:?}");
        assert_eq!(stores_of(&emits, 1), 0, "slot 1's old value is replaced on the stack: {emits:?}");
    }

    /// A region entered with a window holding the values it uses is entered with them where they
    /// are: the code entering it from that window moves and loads nothing.
    #[test]
    fn a_region_entered_from_a_window_keeps_it() {
        let mut input = region(vec![vec![test(0), test(1), bin(0, 1, 2), test(2), Kind::Leave]], &[]);
        input.entered.regs[3] = Some((0, false));
        input.entered.regs[5] = Some((1, false));
        input.entered.name(0, 0, false);
        input.entered.name(1, 1, true);
        let allocation = allocated(&input);
        let entering = input.entered.transfer(&allocation.blocks[0].entry);
        assert!(entering.is_empty(), "entering the region: {entering:?}");
    }

    /// A block a side exit alone enters starts from the window the exit leaves: the jump into it
    /// moves and loads nothing for the values it goes on to use.
    #[test]
    fn a_side_exit_enters_with_its_window() {
        // 0 makes 0 and 1, may leave its trace for 2, which adds them, and goes on to 1.
        let input = region(
            vec![vec![out(0), out(1), jump(&[2]), test(3), jump(&[1])], vec![Kind::Leave], vec![bin(0, 1, 4), test(4), Kind::Leave]],
            &[((0, 1), 100), ((0, 2), 1)],
        );
        let ran = along(&input, &allocated(&input), &[0, 2]);
        let ((_, _), edge) = ran.jumps.iter().find(|((from, to), _)| (*from, *to) == (0, 2)).expect("the side exit");
        assert!(edge.iter().all(|emit| matches!(emit, Emit::Store { .. })), "0 -> 2: {edge:?}");
    }

    /// A block's cold path goes on with the values its slots name at its trace's jump, unflushed
    /// ones still unflushed: its exit to the interpreter stores them.
    #[test]
    fn a_cold_path_keeps_values_unflushed() {
        // 0 makes slot 0's value and goes on to 1, its trace's next block, or else exits.
        let input = region(vec![vec![out(0), jump(&[1]), Kind::Jump([Target::Cold].into_iter().collect())], vec![test(0), Kind::Leave]], &[]);
        let allocation = allocated(&input);
        let exit = &allocation.blocks[0].insts[2].out[0];
        assert_eq!(stores_of(exit, 0), 1, "the cold path's exit: {exit:?}");
    }

    /// A flush gives every slot a value of its own: slots a copy made one value before it aren't
    /// after it.
    #[test]
    fn a_flush_ends_a_copy() {
        allocated(&region(vec![vec![Kind::Flush, copy(4, 27), Kind::Flush, test(5), Kind::Leave]], &[]));
    }

    /// A guard of a value a register holds tests that register, with no store or load.
    #[test]
    fn a_guard_tests_the_register_holding_its_value() {
        let input = region(vec![vec![out(0), Kind::Guard(0), test(0), Kind::Leave]], &[]);
        let allocation = allocated(&input);
        let guard = &allocation.blocks[0].insts[1];
        assert!(guard.before.is_empty() && matches!(guard.at, At::Guard(Some(_))), "the guard: {guard:?}");
    }

    /// The checker rejects a jump into code entered with a register holding a value whose slots
    /// the jump has killed, which no edge can fill.
    #[test]
    fn the_checker_rejects_a_register_holding_a_killed_value() {
        let mut from = Contents::default();
        from.name(0, 0, true);
        let mut state = State::entered(&from, &[], 0);
        from.kill(0);
        state.current.insert(0, Value::Killed);
        let mut to = Contents::default();
        to.regs[0] = Some((1, false));
        to.name(0, 1, false);
        let what = || format!("{from} to {to}: {:?}", from.transfer(&to));
        state.run(&from.transfer(&to), &what).unwrap();
        assert!(state.establishes(&to, &[], &Slots::of(0), &what).is_err(), "{}", what());
    }

    /// A value a trace carries into a block another jump also enters is kept in its register on
    /// the way there, for the block using it: neither stored nor loaded again.
    #[test]
    fn a_trace_carries_a_value_into_a_join() {
        // 0 makes slot 0's value and goes on to 1, which goes on to 2, which 3 also jumps to.
        let input = region(vec![vec![out(0), jump(&[1, 3])], vec![jump(&[2])], vec![test(0), Kind::Leave], vec![jump(&[2])]], &[((0, 3), 0), ((3, 2), 0)]);
        let allocation = allocated(&input);
        let code: Vec<Emit> = allocation.blocks[..3].iter().flat_map(|block| block.insts.iter()).flat_map(|inst| inst.before.iter().chain(inst.out.first().into_iter().flatten())).copied().collect();
        assert_eq!((stores_of(&code, 0), loads(&code)), (0, 0), "{code:?}");
        // As when 0 reads slot 0, loading it, and 2 needs it only at its jump to a block compiled
        // already, entered with it in a register.
        let mut compiled = Contents::default();
        compiled.regs[0] = Some((0, false));
        compiled.name(0, 0, true);
        let leave = Kind::Jump([Target::Compiled { window: compiled, classes: Vec::new() }].into_iter().collect());
        let input = region(vec![vec![test(0), jump(&[1, 3])], vec![jump(&[2])], vec![leave], vec![jump(&[2])]], &[((0, 3), 0), ((3, 2), 0)]);
        let allocation = allocated(&input);
        let code: Vec<Emit> = allocation.blocks[..3].iter().flat_map(|block| block.insts.iter()).flat_map(|inst| inst.before.iter().chain(inst.out.first().into_iter().flatten())).copied().collect();
        assert_eq!(loads(&code), 1, "{code:?}");
    }

    /// A register holding one value for two slots that a block another jump also enters starts
    /// with values of their own is split into two on the way in, rather than one value dropped
    /// and loaded again.
    #[test]
    fn a_join_splits_a_register_two_slots_share() {
        // 0 copies slot 0 into slot 1 and goes on to 1, which 2 also jumps to, and which reads both.
        let input = region(vec![vec![copy(0, 1), jump(&[1, 2])], vec![test(0), test(1), Kind::Leave], vec![jump(&[1])]], &[((0, 2), 0), ((2, 1), 0)]);
        let allocation = allocated(&input);
        let code: Vec<Emit> = allocation.blocks[..2].iter().flat_map(|block| block.insts.iter()).flat_map(|inst| inst.before.iter().chain(inst.out.first().into_iter().flatten())).copied().collect();
        assert_eq!(loads(&code), 1, "{code:?}");
    }

    /// Filling a window from the stack loads each value once, however many of its registers hold
    /// it: the others are copied from the first.
    #[test]
    fn a_value_is_loaded_once() {
        let mut contents = Contents::default();
        contents.regs[0] = Some((0, false));
        contents.regs[1] = Some((0, true));
        contents.regs[2] = Some((1, false));
        contents.name(0, 0, true);
        contents.name(2, 1, true);
        contents.name(3, 1, true);
        let fills = contents.loads();
        assert_eq!(loads(&fills), 2, "{fills:?}");
    }

    /// A bailout reads every slot: a value its slot rewrites after it is still stored where it
    /// bails, though nothing in the region reads it.
    #[test]
    fn bailouts_store_values_rewritten_after_them() {
        let mut input = region(vec![vec![out(0), test(1), out(0), Kind::Leave]], &[]);
        input.blocks[0].insts[1].bails.before = true;
        let allocation = allocated(&input);
        let snapshot = &allocation.snapshots[&(0, before(1))];
        assert_eq!(stores_of(snapshot, 0), 1, "the bailout's snapshot: {snapshot:?}");
    }

    /// A bailout after an op stores what the op wrote, which one before it can't have.
    #[test]
    fn bailouts_after_an_op_store_its_outputs() {
        let mut input = region(vec![vec![out(0), out(1), out(0), Kind::Leave]], &[]);
        input.blocks[0].insts[1].bails = Bails { before: true, after: true };
        let allocation = allocated(&input);
        let (before, after) = (&allocation.snapshots[&(0, before(1))], &allocation.snapshots[&(0, after(1))]);
        assert_eq!((stores_of(before, 1), stores_of(after, 1)), (0, 1), "before {before:?}, after {after:?}");
    }
}
