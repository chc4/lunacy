//! The window allocator: which values the window's registers hold through a region, and the code
//! that keeps them there. See Note [Register window].
//!
//! The allocator takes a region as data, [`Input`], and gives its allocation as data,
//! [`Allocation`], code and all: the JIT lowers its residuals into the input in one place, and
//! lays out the allocation's code as it finds it. [`check`] verifies an allocation against its
//! input, in tests and in real compiles.

use smallvec::SmallVec;

use std::collections::HashMap;

use rustc_hash::FxBuildHasher;

use crate::trace::{At as Naming, Block, Event, HotPath, Policy, Region, Slots};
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
    /// The slots whose values die at its start: nothing reads them again before they are written.
    pub dying: Slots,
    pub kind: Kind,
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
    /// An exit to the interpreter, which reads every slot's stack home.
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
    Compiled(Contents),
    /// A block with no code: the jump exits to the interpreter, which reads every slot's stack
    /// home.
    Cold,
}

/// What the window holds at a point of the code: the slots each register holds the current value
/// of, in its form, the slots whose stack homes are stale, the slots the code from there on
/// rewrites before anything reads them, and the slots no register holds that hold one value.
/// Every other slot's stack home is current.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Contents {
    pub regs: [Option<Held>; WINDOW],
    /// Each of them held by a register.
    pub dirty: Slots,
    /// Their values and stack homes may be anything.
    pub dead: Slots,
    /// Each a value's slots, which no register holds.
    pub equal: Vec<Slots>,
}

/// What a register holds: the current value of `slots`, in its form.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Held {
    pub slots: Slots,
    pub unboxed: bool,
}

impl Contents {
    /// The code that fills this window from the stack.
    pub fn loads(&self) -> SmallVec<[Emit; 16]> {
        Contents::default().transfer(self)
    }

    /// The stores that make every slot's stack home current. The window keeps its values.
    pub fn stores(&self) -> SmallVec<[Emit; WINDOW]> {
        self.dirty.iter().map(|slot| self.store(slot)).collect()
    }

    /// The store of dirty `slot` from the register holding its value.
    fn store(&self, slot: usize) -> Emit {
        let loc = self.loc(slot).expect("a dirty slot's value in a register");
        Emit::Store { slot, reg: loc.reg, unboxed: loc.unboxed }
    }

    /// The code that leaves this window for code entered with `to`: the stores of the dirty values
    /// `to` neither has dirty nor dead, then one parallel move filling its registers. See Note
    /// [Parallel moves].
    pub fn transfer(&self, to: &Contents) -> SmallVec<[Emit; 16]> {
        let mut emits: SmallVec<[Emit; 16]> = self.dirty.iter().filter(|&slot| !to.dirty.contains(slot) && !to.dead.contains(slot)).map(|slot| self.store(slot)).collect();
        let values = self.values();
        let holding: SmallVec<[(Loc, usize); WINDOW]> = (0..WINDOW).filter_map(|reg| self.regs[reg].map(|held| (Loc { reg, unboxed: held.unboxed }, values[reg]))).collect();
        let wants: SmallVec<[(Loc, From<usize>); WINDOW]> = (0..WINDOW)
            .filter_map(|reg| {
                let held = to.regs[reg]?;
                let from = match held.slots.iter().find_map(|slot| self.loc(slot)) {
                    Some(loc) => From::Held(values[loc.reg]),
                    // Its stack home is current: a dirty value is in a register.
                    None => From::Memory(held.slots.iter().find(|&slot| !self.dead.contains(slot)).expect("a held slot that isn't dead")),
                };
                Some((Loc { reg, unboxed: held.unboxed }, from))
            })
            .collect();
        resolve(&holding, &wants, &mut emits);
        emits
    }

    /// The slots its registers hold values of.
    pub fn slots(&self) -> Slots {
        let mut slots = Slots::default();
        for held in self.regs.iter().flatten() {
            slots.union(&held.slots);
        }
        slots
    }
}

impl std::fmt::Display for Contents {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut first = true;
        for (reg, held) in self.regs.iter().enumerate() {
            let Some(held) = held else { continue };
            let names: Vec<String> = held.slots.iter().map(|slot| format!("{slot}{}", if self.dirty.contains(slot) { "*" } else { "" })).collect();
            write!(f, "{}{}={}", if first { "" } else { " " }, Loc { reg, unboxed: held.unboxed }, names.join(","))?;
            first = false;
        }
        for slots in &self.equal {
            write!(f, "{}{}", if first { "" } else { " " }, slots.iter().map(|slot| slot.to_string()).collect::<Vec<_>>().join("="))?;
            first = false;
        }
        Ok(())
    }
}

/// A region's allocation.
#[derive(Debug, Clone, Default)]
pub struct Allocation {
    /// The code entering the region from the window it is entered with.
    pub entered: SmallVec<[Emit; 16]>,
    pub blocks: Vec<BlockOut>,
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
    /// The window at its start.
    pub window: Contents,
    /// The code before it. A jump's and a leave's code is on their ways out alone, in `out`: the
    /// path going on past one comes from a guard's pass edge, which skips it.
    pub before: SmallVec<[Emit; 16]>,
    /// Where it runs.
    pub at: At,
    /// A jump's code on each target's edge, in its targets' order; a leave's stores on its way out,
    /// alone.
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
    /// Anything else.
    Nowhere,
}


/// The window registers of a window op's operands at `skip`. See Note [Accumulator].
pub fn run(operands: &[Operand], skip: usize) -> SmallVec<[usize; WINDOW]> {
    let accumulated: SmallVec<[usize; WINDOW]> = (0..operands.len()).filter(|&i| operands[i].accumulated).collect();
    (0..operands.len()).map(|i| crate::window::register(&accumulated, skip, i)).collect()
}

/// A value in the checker's model of the window and the stack: an id, or one that nothing may read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Value {
    Is(u64),
    /// A dead slot's: its value is never read.
    Poison,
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
    /// `classes` hold one value. Its slots' values are new, but for those of a class.
    fn entered(window: &Contents, classes: &[Option<u32>], next: u64) -> State {
        let mut state = State { current: Default::default(), memory: Default::default(), halves: [[None; 2]; WINDOW + 1], next };
        // Slots one register holds, slots the window says are equal, and slots of one class, hold
        // one value.
        let mut groups: Vec<Slots> = window.regs.iter().flatten().map(|held| held.slots).chain(window.equal.iter().copied()).collect();
        for class in classes.iter().flatten() {
            let mut group = Slots::default();
            classes.iter().enumerate().filter(|(_, c)| **c == Some(*class)).for_each(|(slot, _)| group.insert(slot));
            groups.push(group);
        }
        let mut slots = window.slots();
        slots.union(&window.dirty);
        slots.union(&window.dead);
        groups.iter().for_each(|group| slots.union(group));
        for slot in slots.iter() {
            if state.current.contains_key(&slot) {
                continue;
            }
            // The slots of every group joined to this one, through groups sharing a slot.
            let mut joined = Slots::of(slot);
            loop {
                let before = joined;
                for group in &groups {
                    if group.iter().any(|s| before.contains(s)) {
                        joined.union(group);
                    }
                }
                if joined == before {
                    break;
                }
            }
            let value = state.fresh();
            for slot in joined.iter() {
                state.current.insert(slot, value);
                state.memory.insert(slot, value);
            }
        }
        for (reg, held) in window.regs.iter().enumerate() {
            let Some(held) = held else { continue };
            let value = held.slots.iter().next().map(|slot| state.current(slot));
            *state.half(Loc { reg, unboxed: held.unboxed }) = value;
        }
        for slot in window.dirty.iter() {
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
        if current == Value::Poison || *self.half(loc) != Some(current) {
            return Err(format!("{}: {loc} doesn't hold slot {slot}'s current value", what()));
        }
        Ok(())
    }

    /// Check that every one of `slots` whose value isn't dead is current on the stack, for code
    /// that may read any of them: nothing reads a dead value.
    fn all_stored(&self, slots: &Slots, what: &dyn Fn() -> String) -> Result<(), String> {
        for slot in slots.iter().filter(|&slot| self.current(slot) != Value::Poison) {
            self.stored(slot, what)?;
        }
        Ok(())
    }

    /// Check that `slot`'s stack home is current.
    fn stored(&self, slot: usize, what: &dyn Fn() -> String) -> Result<(), String> {
        let current = self.current(slot);
        if current == Value::Poison || self.memory(slot) != current {
            return Err(format!("{}: slot {slot}'s stack home isn't current", what()));
        }
        Ok(())
    }

    /// Check that the code entered with `window`, whose slots of one class of `classes` hold one
    /// value, can rely on this state: every register it names holds its slots' current value in its
    /// form, and every slot it neither has dirty nor dead is current on the stack, of `slots`.
    fn establishes(&mut self, window: &Contents, classes: &[Option<u32>], slots: &Slots, what: &dyn Fn() -> String) -> Result<(), String> {
        let class = |slot: usize| classes.get(slot).copied().flatten();
        for (reg, held) in window.regs.iter().enumerate() {
            let Some(held) = held else { continue };
            let loc = Loc { reg, unboxed: held.unboxed };
            let value = *self.half(loc);
            for slot in held.slots.iter() {
                let current = self.current(slot);
                // A slot whose class has another slot of this register is that slot's value there.
                let joined = class(slot).is_some_and(|c| held.slots.iter().any(|other| other != slot && class(other) == Some(c) && Some(self.current(other)) == value));
                if current == Value::Poison || value != Some(current) && !joined {
                    return Err(format!("{}: {loc} doesn't hold slot {slot}'s current value, which the window entered has there", what()));
                }
            }
        }
        for group in &window.equal {
            let first = group.iter().next().map(|slot| self.current(slot));
            for slot in group.iter() {
                let current = self.current(slot);
                let joined = class(slot).is_some_and(|c| group.iter().any(|other| other != slot && class(other) == Some(c) && Some(self.current(other)) == first));
                if current == Value::Poison || Some(current) != first && !joined {
                    return Err(format!("{}: slot {slot} doesn't hold the value of the others of {group:?}, which the window entered says it does", what()));
                }
            }
        }
        for slot in slots.iter().filter(|&slot| !window.dirty.contains(slot) && !window.dead.contains(slot)) {
            self.stored(slot, what)?;
        }
        Ok(())
    }
}

/// Every slot `input` names.
fn named(input: &Input) -> Slots {
    let mut slots = input.entered.slots();
    let add = |slots: &mut Slots, window: &Contents| {
        slots.union(&window.slots());
        slots.union(&window.dirty);
    };
    for block in &input.blocks {
        for inst in &block.insts {
            slots.union(&inst.dying);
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
                        if let Target::Compiled(window) = target {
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
/// window says it holds. Each instruction's window must hold what it says; each op must find its
/// inputs' current values where it reads them, in their forms, at a `SKIP` it has a stencil at;
/// each store must write its slot's current value; whatever reads the stack must find it current;
/// and each jump, and the region's entry, must leave the window its target is entered with. The
/// first failure, described.
pub fn check(input: &Input, allocation: &Allocation) -> Result<(), String> {
    let slots = named(input);
    if allocation.blocks.len() != input.blocks.len() {
        return Err(format!("{} blocks allocated, of {}", allocation.blocks.len(), input.blocks.len()));
    }
    let mut entering = State::entered(&input.entered, &[], 0);
    entering.run(&allocation.entered, &|| "the region's entry".into())?;
    entering.establishes(&allocation.blocks[0].entry, &input.blocks[0].classes, &slots, &|| "the region's entry".into())?;
    for (b, (block, out)) in input.blocks.iter().zip(&allocation.blocks).enumerate() {
        if out.insts.len() != block.insts.len() {
            return Err(format!("block {b}: {} instructions allocated, of {}", out.insts.len(), block.insts.len()));
        }
        let mut state = State::entered(&out.entry, &block.classes, 0);
        for (i, (inst, placed)) in block.insts.iter().zip(&out.insts).enumerate() {
            let what = || format!("block {b}, instruction {i}");
            for slot in inst.dying.iter() {
                state.current.insert(slot, Value::Poison);
            }
            // Emitted ops and stencils use `SCRATCH`, so it holds nothing from one instruction to
            // the next.
            state.halves[SCRATCH] = [None; 2];
            // Code laid out here relies on the window it says is here.
            state.establishes(&placed.window, &block.classes, &slots, &|| format!("{}'s window", what()))?;
            // A guard's pass edge goes past the jump or leave after it, so their code is on their
            // ways out alone.
            if matches!(inst.kind, Kind::Jump(_) | Kind::Leave) && !placed.before.is_empty() {
                return Err(format!("{}: code before a jump or a leave, not on its ways out", what()));
            }
            state.run(&placed.before, &what)?;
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
                (Kind::Leave, At::Nowhere) => {
                    let [stores] = placed.out.as_slice() else { return Err(format!("{}: a leave without its stores", what())) };
                    let mut leaving = state.clone();
                    leaving.run(stores, &what)?;
                    leaving.all_stored(&slots, &|| format!("{}, leaving", what()))?;
                }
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
                            Target::Compiled(window) => jumping.establishes(window, &[], &slots, &what)?,
                            Target::Cold => jumping.all_stored(&slots, &what)?,
                        }
                    }
                }
                (Kind::Neutral, At::Nowhere) => {}
                (kind, at) => return Err(format!("{}: {kind:?} placed {at:?}", what())),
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

/// The region, its traces, and what it does along them, as the allocator works them out from its
/// input. See Notes [Trace register allocation] and [Value numbering].
pub struct Traced {
    pub region: Region,
    pub traces: Vec<Vec<usize>>,
    pub hot: HotPath,
}

/// `input`'s region, its traces, and what it does along them.
pub fn traced(input: &Input) -> Traced {
    let region = Region::new(input.blocks.iter().map(events).collect());
    let traces = region.traces(input.policy);
    let hot = region.hot_path(&traces, &input.entered.dirty);
    Traced { region, traces, hot }
}

/// A block's events: what each of its instructions reads and writes, and where it goes.
fn events(block: &BlockIn) -> Block {
    let mut events = Vec::new();
    let (mut copies, mut firsts) = (Vec::new(), Vec::new());
    for inst in &block.insts {
        firsts.push(events.len());
        events.extend(inst.dying.iter().map(Event::Write));
        let operands = |operands: &[Operand], events: &mut Vec<Event>, copies: &mut Vec<(usize, usize, usize)>, copy: bool| {
            events.extend(operands.iter().filter(|operand| operand.access.reads()).map(|operand| Event::Read(operand.slot)));
            for operand in operands.iter().filter(|operand| operand.access.writes()) {
                if copy {
                    copies.push((events.len(), operands[0].slot, operand.slot));
                }
                events.push(Event::Write(operand.slot));
            }
        };
        match &inst.kind {
            Kind::Window { operands: ops, copy, stack, .. } => {
                events.extend(stack.reads.iter().map(Event::Read));
                operands(ops, &mut events, &mut copies, *copy);
                events.extend(stack.writes.iter().map(Event::Write));
            }
            Kind::Emitted { operands: ops } => operands(ops, &mut events, &mut copies, false),
            &Kind::Guard(slot) => events.push(Event::Read(slot)),
            Kind::StackWrite(written) => events.extend(written.iter().map(Event::Write)),
            Kind::Leave => events.push(Event::Leave),
            Kind::Flush => events.push(Event::Flush),
            Kind::Jump(targets) => events.extend(targets.iter().map(|target| match target {
                &Target::Block(to) => Event::Edge(to),
                Target::Compiled(window) => Event::Exit(window.slots()),
                Target::Cold => Event::Exit(Slots::default()),
            })),
            Kind::Neutral => {}
        }
    }
    firsts.push(events.len());
    Block {
        events,
        weight: block.weight,
        weights: block.weights.clone(),
        id: block.id,
        ran: block.ran,
        copies,
        clobbers: Vec::new(),
        classes: block.classes.clone(),
        firsts,
    }
}

// Note [Window allocation]
// ~~~~~~~~~~~~~~~~~~~~~~~~
// A region is allocated by one forward pass along each of its traces, in the order they are
// built (Note [Trace register allocation]). The pass keeps the window as the code will have it:
// the value each register holds and its form, the slots whose stack homes are stale, and the
// slots whose values are dead. What it knows of the code ahead comes from the trace builder's
// dataflow: where each value is next used, the slots each block may be entered with dirty, and
// the values dead at each instruction (Note [Window liveness]).
//
// A value is worth its register until its next use along its line, a use in the trace's own code
// before one only at an edge leaving it. Before an op, its inputs go into its operands'
// registers, and each value used after the op that the op would overwrite moves to a register
// the op leaves alone: one holding nothing used again, else the one holding the value used
// latest, which is let go, or the moved value is let go if it is used latest itself. A window op
// runs at the `SKIP` whose code costs least. A dirty value let go is stored, unless it is dead or
// the op rewrites its slot.
//
// A block a trace goes on into is entered with the values the window holds at the jump into it
// that the block wants, in their registers and forms. A trace's first block is entered so from
// the window of the heaviest edge into it from a trace planned before it, the region's entry
// from the window it is entered with. A loop's header also loads on the way in the values the
// loop reads, and holds each in the form its next read wants. A block is dirty at its entry in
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

impl Contents {
    /// The register half holding `slot`'s current value, if any.
    fn loc(&self, slot: usize) -> Option<Loc> {
        (0..WINDOW).find_map(|reg| self.regs[reg].filter(|held| held.slots.contains(slot)).map(|held| Loc { reg, unboxed: held.unboxed }))
    }

    /// The value each register holds, by the lowest slot of those any register holding it names:
    /// registers naming a slot in common hold one value.
    fn values(&self) -> [usize; WINDOW] {
        let mut names: [Slots; WINDOW] = std::array::from_fn(|reg| self.regs[reg].map_or_else(Slots::default, |held| held.slots));
        loop {
            let mut changed = false;
            for a in 0..WINDOW {
                for b in 0..WINDOW {
                    let (x, y) = (names[a], names[b]);
                    if a != b && x.iter().any(|slot| y.contains(slot)) && x != y {
                        let mut both = x;
                        both.union(&y);
                        names[a] = both;
                        names[b] = both;
                        changed = true;
                    }
                }
            }
            if !changed {
                return names.map(|slots| slots.iter().next().unwrap_or(usize::MAX));
            }
        }
    }
}

/// What the pass knows of the window at a point of a block: each register's value, by its number
/// in the block's value numbering, and its form; the slots whose stack homes are stale, each of
/// them naming a value a register holds; and the slots whose values are dead.
#[derive(Debug, Clone, Default)]
struct Regs {
    regs: [Option<(u32, bool)>; WINDOW],
    dirty: Slots,
    dead: Slots,
}

impl Regs {
    /// The register holding `value`, if any, preferring one in form `unboxed`.
    fn holding(&self, value: u32, unboxed: bool) -> Option<usize> {
        let held = |reg: &usize| self.regs[*reg].is_some_and(|(v, _)| v == value);
        (0..WINDOW).filter(held).find(|&reg| self.regs[reg].is_some_and(|(_, u)| u == unboxed)).or_else(|| (0..WINDOW).find(held))
    }
}

/// How much a value's register is worth after a point: its next use in its line's own code, else
/// its next use at an edge leaving the line, else none; less is worth more.
type Worth = (u8, (usize, usize));

/// A jump to a block of the region, waiting for the block's entry to be known.
struct Jumped {
    at: usize,
    target: usize,
    to: usize,
    /// Its event, among its block's.
    event: usize,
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

/// What the allocator knows of a region as it plans it.
struct Planner<'a> {
    input: &'a Input,
    traced: &'a Traced,
    headers: Vec<bool>,
    /// Each block's trace and place in it.
    places: Vec<(usize, usize)>,
    /// How many of each block's instructions are on its trace's line: the rest are its cold path's.
    hots: Vec<usize>,
}

impl<'a> Planner<'a> {
    fn new(input: &'a Input, traced: &'a Traced) -> Self {
        let n = input.blocks.len();
        let mut places = vec![(0, 0); n];
        for (t, trace) in traced.traces.iter().enumerate() {
            for (k, &b) in trace.iter().enumerate() {
                places[b] = (t, k);
            }
        }
        let mut headers = vec![false; n];
        traced.region.loop_headers().for_each(|header| headers[header] = true);
        let hots = (0..n)
            .map(|b| {
                let (t, k) = places[b];
                let firsts = &traced.region.blocks[b].firsts;
                match traced.hot.ends[b] {
                    Some(end) if traced.traces[t].get(k + 1).is_some() => firsts[..firsts.len() - 1].partition_point(|&first| first <= end),
                    _ => input.blocks[b].insts.len(),
                }
            })
            .collect();
        Planner { input, traced, headers, places, hots }
    }

    /// What block `b`'s slots name at its event `event`.
    fn at(&self, b: usize, event: usize) -> Naming<'a> {
        Naming { numbers: &self.traced.hot.numbers[b], event }
    }

    /// The line instruction `i` of block `b` is on.
    fn line(&self, b: usize, i: usize) -> usize {
        if i < self.hots[b] { self.places[b].0 } else { self.traced.traces.len() + b }
    }

    /// The worth of `value` on `line` from `place` on.
    fn worth_from(&self, value: u32, line: usize, place: (usize, usize)) -> Worth {
        let next = |uses: &HashMap<(u32, usize), Vec<(usize, usize)>, FxBuildHasher>| {
            let at = uses.get(&(value, line))?;
            at.get(at.partition_point(|&p| p < place)).copied()
        };
        match (next(&self.traced.hot.uses), next(&self.traced.hot.leaving)) {
            (Some(at), _) => (0, at),
            (None, Some(at)) => (1, at),
            (None, None) => (2, (usize::MAX, usize::MAX)),
        }
    }

    /// The worth of `value` after instruction `i` of block `b`.
    fn worth(&self, value: u32, b: usize, i: usize) -> Worth {
        self.worth_from(value, self.line(b, i), (self.places[b].1, 2 * i + 1))
    }

    /// The form the next op reading `value` along block `b`'s trace from its start takes it in, if
    /// an op is its next use.
    fn next_form(&self, value: u32, b: usize) -> Option<bool> {
        let (t, k) = self.places[b];
        let uses = self.traced.hot.uses.get(&(value, t))?;
        let &(place, half) = uses.get(uses.partition_point(|&p| p < (k, 0)))?;
        let user = self.traced.traces[t][place];
        let i = half / 2;
        let inst = &self.input.blocks[user].insts[i];
        let reads = self.at(user, self.traced.region.blocks[user].firsts[i] + inst.dying.iter().count());
        let operands = match &inst.kind {
            Kind::Window { operands, .. } | Kind::Emitted { operands } => operands,
            _ => return None,
        };
        operands.iter().find(|operand| operand.access.reads() && reads.value(operand.slot) == Some(value)).map(|operand| operand.unboxed)
    }

    /// Whether block `b` wants `value`, which a slot names at its start. See Note [Window
    /// liveness].
    fn wants(&self, value: u32, b: usize) -> bool {
        let (t, k) = self.places[b];
        self.worth_from(value, t, (k, 0)).0 < 2
    }

    /// Block `b`'s entry window, from the window `from` that brings it: the values `from` holds
    /// that `b` wants, in their registers, in their forms if `b` goes on along a trace and isn't a
    /// loop's header. See Note [Window allocation].
    fn entry(&self, from: &Contents, b: usize, continues: bool) -> Contents {
        let at = self.at(b, 0);
        let header = self.headers[b];
        let names = |value: u32| {
            let mut slots = Slots::default();
            at.named(value).for_each(|slot| slots.insert(slot));
            slots
        };
        let mut entry = Contents::default();
        let mut placed: SmallVec<[u32; WINDOW]> = SmallVec::new();
        for reg in 0..WINDOW {
            let Some(held) = from.regs[reg] else { continue };
            let Some(value) = held.slots.iter().filter_map(|slot| at.value(slot)).find(|&value| self.wants(value, b) && !placed.contains(&value)) else { continue };
            placed.push(value);
            let unboxed = if continues && !header { held.unboxed } else { self.next_form(value, b).unwrap_or(held.unboxed) };
            entry.regs[reg] = Some(Held { slots: names(value), unboxed });
        }
        if header {
            // The values the loop reads that the window doesn't bring, loaded on the way in, those
            // read soonest first.
            let (t, k) = self.places[b];
            let mut loaded: Vec<(Worth, u32)> = self.traced.hot.numbers[b]
                .iter()
                .filter(|number| number.start == 0 && !placed.contains(&number.value))
                .map(|number| (self.worth_from(number.value, t, (k, 0)), number.value))
                .filter(|&((tier, _), _)| tier == 0)
                .collect();
            loaded.sort_unstable();
            loaded.dedup();
            let free = (0..WINDOW).filter(|&reg| entry.regs[reg].is_none()).collect::<SmallVec<[usize; WINDOW]>>();
            for (reg, (_, value)) in free.into_iter().zip(loaded) {
                entry.regs[reg] = Some(Held { slots: names(value), unboxed: self.next_form(value, b).unwrap_or(false) });
            }
        }
        let held = entry.slots();
        let mut dirty = if header { self.traced.hot.brought[b] } else { self.traced.hot.stale[b] };
        dirty.intersect(&held);
        entry.dirty = dirty;
        entry.dead = Slots::every().without(&self.traced.hot.observed[b]).without(&held);
        entry.equal = self.equal(at, &placed, &entry.dead);
        entry
    }

    /// The window `contents` describes, in block `b`'s values at its start.
    fn regs(&self, contents: &Contents, b: usize) -> Regs {
        let at = self.at(b, 0);
        let regs = std::array::from_fn(|reg| {
            let held = contents.regs[reg]?;
            Some((held.slots.iter().find_map(|slot| at.value(slot))?, held.unboxed))
        });
        Regs { regs, dirty: contents.dirty, dead: contents.dead }
    }

    /// The slots naming each value `at` names with more than one, but those of `held` and `dead`.
    fn equal(&self, at: Naming, held: &[u32], dead: &Slots) -> Vec<Slots> {
        let mut values: Vec<u32> = at.values().map(|(_, value)| value).filter(|value| !held.contains(value)).collect();
        values.sort_unstable();
        values.dedup();
        values
            .into_iter()
            .filter_map(|value| {
                let mut slots = Slots::default();
                at.named(value).filter(|&slot| !dead.contains(slot)).for_each(|slot| slots.insert(slot));
                (slots.iter().nth(1).is_some()).then_some(slots)
            })
            .collect()
    }

    /// The window `regs` describes, at event `event` of block `b`.
    fn contents(&self, regs: &Regs, b: usize, event: usize) -> Contents {
        let at = self.at(b, event);
        let held: SmallVec<[u32; WINDOW]> = regs.regs.iter().flatten().map(|&(value, _)| value).collect();
        let mut contents = Contents { regs: [None; WINDOW], dirty: regs.dirty, dead: regs.dead, equal: self.equal(at, &held, &regs.dead) };
        for reg in 0..WINDOW {
            let Some((value, unboxed)) = regs.regs[reg] else { continue };
            let mut slots = Slots::default();
            at.named(value).filter(|&slot| !regs.dead.contains(slot)).for_each(|slot| slots.insert(slot));
            if slots != Slots::default() {
                contents.regs[reg] = Some(Held { slots, unboxed });
            }
        }
        contents
    }

    /// A register for a value worth `worth` after instruction `i` of block `b`, in the window
    /// `want` will be, of those not in `taken`: one holding nothing worth keeping, else the one
    /// whose value is worth least, a clean one before a dirty one, if that is worth less than
    /// `worth`; with no `worth`, whatever value it holds.
    fn free(&self, want: &[Option<(u32, bool)>; WINDOW], regs: &Regs, taken: &[usize], b: usize, i: usize, at: Naming, worth: Option<Worth>) -> Option<usize> {
        let dirty = |value: u32| at.named(value).any(|slot| regs.dirty.contains(slot));
        let key = |reg: usize| match want[reg] {
            None => (3, (0, 0), false),
            Some((value, _)) => {
                let worth = self.worth(value, b, i);
                (worth.0, worth.1, !dirty(value))
            }
        };
        let reg = (0..WINDOW).filter(|reg| !taken.contains(reg)).max_by_key(|&reg| (key(reg), std::cmp::Reverse(reg)))?;
        match (want[reg], worth) {
            (None, _) | (_, None) => Some(reg),
            (Some((value, _)), Some(worth)) => (self.worth(value, b, i) > worth || self.worth(value, b, i).0 == 2).then_some(reg),
        }
    }

    /// The code bringing the window `regs` to `want` before instruction `i` of block `b` runs, its
    /// operands in `operands`, it overwriting `outputs` and rewriting `rewritten`: each value used
    /// after it kept outside `outputs`, where it fits, and the dirty values let go stored. What
    /// `want` becomes.
    fn settle(&self, regs: &mut Regs, mut want: [Option<(u32, bool)>; WINDOW], operands: &[usize], outputs: &[usize], rewritten: &Slots, b: usize, i: usize, at: Naming) -> SmallVec<[Emit; 16]> {
        let survives = |want: &[Option<(u32, bool)>; WINDOW], value: u32| (0..WINDOW).any(|reg| !outputs.contains(&reg) && want[reg].is_some_and(|(v, _)| v == value));
        let mut needed: SmallVec<[(Worth, u32, bool); 2 * WINDOW]> = regs.regs.iter().chain(want.iter()).flatten().map(|&(value, unboxed)| (self.worth(value, b, i), value, unboxed)).filter(|&(worth, _, _)| worth.0 < 2).collect();
        needed.sort_unstable_by_key(|&(worth, value, _)| (worth, value));
        needed.dedup_by_key(|&mut (_, value, _)| value);
        for (worth, value, unboxed) in needed {
            if survives(&want, value) {
                continue;
            }
            if let Some(reg) = self.free(&want, regs, operands, b, i, at, Some(worth)) {
                want[reg] = Some((value, unboxed));
            }
        }
        let mut emits = SmallVec::new();
        let dies = self.traced.hot.kills[b].get(i + 1).copied().unwrap_or_default();
        for slot in regs.dirty.iter().collect::<SmallVec<[usize; WINDOW]>>() {
            let Some(value) = at.value(slot) else { continue };
            if survives(&want, value) || rewritten.contains(slot) || regs.dead.contains(slot) || dies.contains(slot) {
                continue;
            }
            let reg = regs.holding(value, false).expect("a dirty slot's value in a register");
            emits.push(Emit::Store { slot, reg, unboxed: regs.regs[reg].expect("held").1 });
            regs.dirty.remove(slot);
        }
        let holding: SmallVec<[(Loc, u32); WINDOW]> = (0..WINDOW).filter_map(|reg| regs.regs[reg].map(|(value, unboxed)| (Loc { reg, unboxed }, value))).collect();
        let wants: SmallVec<[(Loc, From<u32>); WINDOW]> = (0..WINDOW)
            .filter(|&reg| want[reg].is_some() && want[reg] != regs.regs[reg])
            .map(|reg| {
                let (value, unboxed) = want[reg].expect("wanted");
                let from = match regs.holding(value, unboxed) {
                    Some(_) => From::Held(value),
                    None => From::Memory(at.named(value).find(|&slot| !regs.dead.contains(slot)).expect("a value's slot with a current stack home")),
                };
                (Loc { reg, unboxed }, from)
            })
            .collect();
        resolve(&holding, &wants, &mut emits);
        regs.regs = want;
        emits
    }

    /// Instruction `i` of block `b`, a window op on `operands` at one of `skips`: the code before
    /// it and where it runs.
    fn window_op(&self, regs: &mut Regs, b: usize, i: usize, operands: &[Operand], skips: &[usize], copy: bool, stack: &Stack) -> (SmallVec<[Emit; 16]>, At) {
        let block = &self.traced.region.blocks[b];
        let reads = self.at(b, block.firsts[i] + self.input.blocks[b].insts[i].dying.iter().count());
        let after = self.at(b, block.firsts[i + 1]);
        let mut emits = SmallVec::new();
        // Its stack homes current for it. See Note [Window memory].
        for slot in stack.reads.iter().filter(|&slot| regs.dirty.contains(slot)).collect::<SmallVec<[usize; WINDOW]>>() {
            let value = reads.value(slot).expect("a dirty slot's value");
            let reg = regs.holding(value, false).expect("a dirty slot's value in a register");
            emits.push(Emit::Store { slot, reg, unboxed: regs.regs[reg].expect("held").1 });
            regs.dirty.remove(slot);
        }
        let at = if copy {
            // A copy renames: its output names its input's value, which a register must hold.
            let (input, output) = (operands[0], operands[1]);
            let value = reads.value(input.slot).expect("a copy's input's value");
            if regs.holding(value, input.unboxed).is_none() {
                let mut want = regs.regs;
                let reg = self.free(&want, regs, &[], b, i, reads, None).expect("a register");
                want[reg] = Some((value, input.unboxed));
                emits.extend(self.settle(regs, want, &[reg], &[], &Slots::default(), b, i, reads));
            }
            regs.dirty.insert(output.slot);
            regs.dead.remove(output.slot);
            At::Renamed
        } else {
            let mut rewritten = Slots::default();
            operands.iter().filter(|operand| operand.access.writes()).for_each(|operand| rewritten.insert(operand.slot));
            let placed = |skip: usize| {
                let run = run(operands, skip);
                let mut want = regs.regs;
                for (operand, &reg) in operands.iter().zip(&run).filter(|(operand, _)| operand.access.reads()) {
                    want[reg] = Some((reads.value(operand.slot).expect("an input's value"), operand.unboxed));
                }
                let outputs: SmallVec<[usize; WINDOW]> = operands.iter().zip(&run).filter(|(operand, _)| operand.access.writes()).map(|(_, &reg)| reg).collect();
                let mut tried = regs.clone();
                let emits = self.settle(&mut tried, want, &run, &outputs, &rewritten, b, i, reads);
                (cost(&emits), skip, emits, tried, run)
            };
            let (_, skip, code, settled, run) = skips.iter().map(|&skip| placed(skip)).min_by_key(|&(cost, skip, ..)| (cost, skip)).expect("a window op with a SKIP");
            *regs = settled;
            emits.extend(code);
            // An output whose slot's stack home the op then writes itself holds nothing it names.
            for (operand, &reg) in operands.iter().zip(&run).filter(|(operand, _)| operand.access.writes()) {
                if stack.writes.contains(operand.slot) {
                    regs.regs[reg] = None;
                    continue;
                }
                regs.regs[reg] = Some((after.value(operand.slot).expect("an output's value"), operand.unboxed));
                regs.dirty.insert(operand.slot);
                regs.dead.remove(operand.slot);
            }
            At::Skip(skip)
        };
        for slot in stack.writes.iter() {
            regs.dirty.remove(slot);
            regs.dead.remove(slot);
        }
        (emits, at)
    }

    /// Instruction `i` of block `b`, an emitted op on `operands`: the code before it, and its
    /// operands' registers. Each input stays where a register holds it in its form, else takes a
    /// free one; each output takes the register of an input not used after it, else a free one.
    fn emitted_op(&self, regs: &mut Regs, b: usize, i: usize, operands: &[Operand]) -> (SmallVec<[Emit; 16]>, At) {
        let block = &self.traced.region.blocks[b];
        let reads = self.at(b, block.firsts[i] + self.input.blocks[b].insts[i].dying.iter().count());
        let after = self.at(b, block.firsts[i + 1]);
        let mut want = regs.regs;
        let mut placed: SmallVec<[usize; WINDOW]> = SmallVec::new();
        for operand in operands.iter() {
            let reg = if operand.access.reads() {
                let value = reads.value(operand.slot).expect("an input's value");
                match (0..WINDOW).find(|&reg| want[reg] == Some((value, operand.unboxed))) {
                    Some(reg) => reg,
                    None => {
                        let reg = self.free(&want, regs, &placed, b, i, reads, None).expect("a register for an input");
                        want[reg] = Some((value, operand.unboxed));
                        reg
                    }
                }
            } else {
                let spent = placed.iter().copied().zip(operands).find(|&(reg, input)| {
                    input.access.reads() && !operands.iter().zip(&placed).any(|(other, &r)| r == reg && other.access.writes()) && self.worth(want[reg].expect("an input").0, b, i).0 == 2
                });
                match spent {
                    Some((reg, _)) => reg,
                    None => self.free(&want, regs, &placed, b, i, reads, None).expect("a register for an output"),
                }
            };
            placed.push(reg);
        }
        let outputs: SmallVec<[usize; WINDOW]> = operands.iter().zip(&placed).filter(|(operand, _)| operand.access.writes()).map(|(_, &reg)| reg).collect();
        let mut rewritten = Slots::default();
        operands.iter().filter(|operand| operand.access.writes()).for_each(|operand| rewritten.insert(operand.slot));
        let emits = self.settle(regs, want, &placed, &outputs, &rewritten, b, i, reads);
        for (operand, &reg) in operands.iter().zip(&placed).filter(|(operand, _)| operand.access.writes()) {
            regs.regs[reg] = Some((after.value(operand.slot).expect("an output's value"), operand.unboxed));
            regs.dirty.insert(operand.slot);
            regs.dead.remove(operand.slot);
        }
        (emits, At::Registers(placed))
    }

    /// Block `b`'s allocation, entered with `entry`, and its jumps to blocks of the region.
    fn block(&self, b: usize, entry: &Contents) -> (BlockOut, Vec<Jumped>) {
        let firsts = &self.traced.region.blocks[b].firsts;
        let mut regs = self.regs(entry, b);
        let mut insts = Vec::new();
        let mut jumped = Vec::new();
        for (i, inst) in self.input.blocks[b].insts.iter().enumerate() {
            for slot in inst.dying.iter().chain(self.traced.hot.kills[b][i].iter()) {
                regs.dirty.remove(slot);
                regs.dead.insert(slot);
            }
            let window = self.contents(&regs, b, firsts[i]);
            let mut out = SmallVec::new();
            let (before, at) = match &inst.kind {
                Kind::Window { operands, skips, copy, stack } => self.window_op(&mut regs, b, i, operands, skips, *copy, stack),
                Kind::Emitted { operands } => self.emitted_op(&mut regs, b, i, operands),
                &Kind::Guard(slot) => {
                    let value = self.at(b, firsts[i] + inst.dying.iter().count()).value(slot).expect("a guarded slot's value");
                    let held = regs.holding(value, false).map(|reg| Loc { reg, unboxed: regs.regs[reg].expect("held").1 });
                    (SmallVec::new(), At::Guard(held))
                }
                Kind::StackWrite(written) => {
                    for slot in written.iter() {
                        regs.dirty.remove(slot);
                        regs.dead.remove(slot);
                    }
                    (SmallVec::new(), At::Nowhere)
                }
                Kind::Leave => {
                    out.push(window.stores().into_iter().collect());
                    (SmallVec::new(), At::Nowhere)
                }
                Kind::Flush => {
                    let stores = window.stores().into_iter().collect();
                    regs = Regs::default();
                    (stores, At::Nowhere)
                }
                Kind::Jump(targets) => {
                    for (j, target) in targets.iter().enumerate() {
                        out.push(match target {
                            &Target::Block(to) => {
                                jumped.push(Jumped { at: i, target: j, to, event: firsts[i] + inst.dying.iter().count() + j, window: window.clone() });
                                SmallVec::new()
                            }
                            Target::Compiled(contents) => window.transfer(contents),
                            Target::Cold => window.stores().into_iter().collect(),
                        });
                    }
                    (SmallVec::new(), At::Nowhere)
                }
                Kind::Neutral => (SmallVec::new(), At::Nowhere),
            };
            insts.push(InstOut { window, before, at, out });
        }
        (BlockOut { entry: entry.clone(), insts }, jumped)
    }
}

/// Allocate the window of `input`'s region. See Note [Window allocation].
pub fn allocate(input: &Input) -> Allocation {
    let traced = traced(input);
    let planner = Planner::new(input, &traced);
    let n = input.blocks.len();
    let mut entries: Vec<Option<Contents>> = vec![None; n];
    // The window of the heaviest jump into each block from a trace planned already.
    let mut hints: Vec<Option<(u64, Contents)>> = vec![None; n];
    let mut blocks: Vec<Option<BlockOut>> = (0..n).map(|_| None).collect();
    let mut waiting = Vec::new();
    for trace in &traced.traces {
        for (k, &b) in trace.iter().enumerate() {
            let entry = match k {
                0 => {
                    let hint = if b == 0 { input.entered.clone() } else { hints[b].take().map(|(_, window)| window).unwrap_or_default() };
                    planner.entry(&hint, b, false)
                }
                _ => entries[b].clone().expect("a block entered by the jump of the one before it in its trace"),
            };
            entries[b] = Some(entry.clone());
            let (out, jumped) = planner.block(b, &entry);
            for jump in jumped {
                let to = jump.to;
                if trace.get(k + 1) == Some(&to) && traced.hot.ends[b] == Some(jump.event) {
                    entries[to] = Some(planner.entry(&jump.window, to, true));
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
    Allocation { entered: input.entered.transfer(&blocks[0].entry), blocks }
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
                BlockIn { id: b, weight: 0, ran: true, weights: edges, classes: Vec::new(), insts: kinds.into_iter().map(|kind| Inst { dying: Slots::default(), kind }).collect() }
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
        let allocation = allocate(input);
        if let Err(error) = check(input, &allocation) {
            panic!("{error}\n{input:?}\n{allocation:?}");
        }
        allocation
    }

    /// The code a path through the blocks it lists runs from the region's entry: each block
    /// visited with its instructions' code up to the jump it leaves by, each jump's, and the stores
    /// of each leave it passes, which a path leaving there runs.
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
            let mut visit = if at == 0 { allocation.entered.to_vec() } else { Vec::new() };
            let mut next = None;
            let insts = &input.blocks[b].insts;
            for (i, (inst, placed)) in insts.iter().zip(&allocation.blocks[b].insts).enumerate() {
                visit.extend(placed.before.iter().copied());
                match &inst.kind {
                    Kind::Leave => ran.leaves.push(placed.out[0].to_vec()),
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

    /// Random contents of the window over the values `values` partitions slots into: each register
    /// holding none, or a value, named by all its slots or by some, in a random form, some of them
    /// dirty. A value may be in two registers, in either form.
    fn random_contents(rng: &mut Rng, values: &[Slots]) -> Contents {
        let mut contents = Contents::default();
        let mut held = Slots::default();
        for reg in 0..WINDOW {
            let unboxed = rng.below(3) == 0;
            // Another copy of a value a register holds already.
            if rng.below(6) == 0 && let Some(other) = contents.regs[..reg].iter().flatten().next().copied() {
                contents.regs[reg] = Some(Held { unboxed, ..other });
                continue;
            }
            let value = values[rng.below(values.len())];
            let names = if rng.below(2) == 0 { value } else { Slots::of(value.iter().next().expect("a value of some slot")) };
            if rng.below(2) == 0 || value.iter().any(|slot| held.contains(slot)) {
                continue;
            }
            held.union(&value);
            contents.regs[reg] = Some(Held { slots: names, unboxed });
            if rng.below(2) == 0 {
                contents.dirty.union(&names);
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
    /// reachable from the first, entered with random contents half the time. No block's context
    /// claims slots equal and no instruction claims values die, as a random region's paths needn't
    /// make either so.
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
                if targets[b].is_empty() {
                    kinds.push(Kind::Leave);
                } else {
                    let mut last: SmallVec<[Target; 2]> = targets[b].iter().map(|&to| Target::Block(to)).collect();
                    match rng.below(6) {
                        0 => last.push(Target::Cold),
                        1 => last.push(Target::Compiled(random_contents(rng, &(0..SLOTS).map(Slots::of).collect::<Vec<_>>()))),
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
        if rng.below(2) == 0 {
            let values = random_values(rng, SLOTS);
            input.entered = random_contents(rng, &values);
        }
        input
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
        let held = |slot: usize| Some(Held { slots: slots(&[slot]), unboxed: false });
        // Slot 0 dirty in w0, and also slot 1, clean, in w1.
        let mut made = Contents::default();
        made.regs[0] = held(0);
        made.dirty = slots(&[0]);
        let mut read = made.clone();
        read.regs[1] = held(1);
        let entry = made.clone();
        let place = |window: &Contents, before: &[Emit], at: At, out: Vec<Vec<Emit>>| InstOut {
            window: window.clone(),
            before: before.iter().copied().collect(),
            at,
            out: out.into_iter().map(|emits| emits.into_iter().collect()).collect(),
        };
        let right = || Allocation {
            entered: SmallVec::new(),
            blocks: vec![
                BlockOut {
                    entry: Contents::default(),
                    insts: vec![
                        place(&Contents::default(), &[], At::Skip(0), vec![]),
                        place(&made, &[Emit::Load { reg: 1, slot: 1, unboxed: false }], At::Skip(1), vec![]),
                        place(&read, &[], At::Nowhere, vec![vec![]]),
                    ],
                },
                BlockOut {
                    entry: entry.clone(),
                    insts: vec![place(&entry, &[], At::Skip(0), vec![]), place(&entry, &[], At::Nowhere, vec![vec![Emit::Store { slot: 0, reg: 0, unboxed: false }]])],
                },
            ],
        };
        assert_eq!(check(&input, &right()), Ok(()));
        let scratch = Loc { reg: SCRATCH, unboxed: false };
        let wrongs: [(&str, Box<dyn Fn(&mut Allocation)>); 9] = [
            ("the input isn't loaded", Box::new(|a: &mut Allocation| a.blocks[0].insts[1].before.clear())),
            ("the op reads another register", Box::new(|a: &mut Allocation| a.blocks[0].insts[1].at = At::Skip(2))),
            ("the op runs where it has no stencil", Box::new(|a: &mut Allocation| a.blocks[0].insts[0].at = At::Skip(WINDOW))),
            ("the leave doesn't store slot 0", Box::new(|a: &mut Allocation| a.blocks[1].insts[1].out[0].clear())),
            ("the jump leaves slot 0 in another register", Box::new(move |a: &mut Allocation| a.blocks[0].insts[2].out[0].push(Emit::Move { dst: w(0), src: w(1) }))),
            ("block 1 claims slot 0 clean", Box::new(|a: &mut Allocation| a.blocks[1].entry.dirty = Slots::default())),
            ("an instruction's window claims slot 0 clean", Box::new(|a: &mut Allocation| a.blocks[0].insts[2].window.dirty = Slots::default())),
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
    /// It may store values the block isn't entered with dirty. Into a loop's header, it may also
    /// load what the loop reads, and convert a value in its register into the form the loop takes
    /// it in.
    #[test]
    fn a_trace_goes_on_with_no_moves() {
        let mut rng = Rng(0x9e3779b97f4a7c15);
        let mut checked = 0;
        for _ in 0..1000 {
            let input = random_input(&mut rng);
            let allocation = allocated(&input);
            let Traced { region, traces, hot } = traced(&input);
            let headers: Vec<usize> = region.loop_headers().collect();
            for pair in traces.iter().flat_map(|trace| trace.windows(2)) {
                let (b, to) = (pair[0], pair[1]);
                let end = hot.ends[b].expect("a block its trace goes on from jumps on");
                let firsts = &region.blocks[b].firsts;
                let i = firsts[..firsts.len() - 1].partition_point(|&first| first <= end) - 1;
                let Kind::Jump(targets) = &input.blocks[b].insts[i].kind else { panic!("block {b}'s instruction {i} is its trace's jump") };
                let j = targets.iter().position(|target| matches!(target, &Target::Block(t) if t == to)).expect("the jump to the trace's next block");
                let edge = &allocation.blocks[b].insts[i].out[j];
                let allowed = |emit: &Emit| match emit {
                    Emit::Store { .. } => true,
                    Emit::Load { .. } => headers.contains(&to),
                    Emit::Move { dst, src } => headers.contains(&to) && dst.reg == src.reg,
                };
                assert!(edge.iter().all(allowed), "{b} -> {to} goes on along its trace and moves: {edge:?}");
                checked += 1;
            }
        }
        assert!(checked > 500, "only {checked} jumps went on along a trace");
    }

    /// A loop whose values fit in the window loads, stores and converts nothing as it goes round,
    /// its back edge included. A double it keeps unboxed stays unboxed round it, and a value it
    /// reads but doesn't write, dirty on the way in, is stored on the way in or out, not in the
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

    /// A value rewritten before anything reads it or its stack home is never stored, and a dirty
    /// value is stored only where something reads the stack.
    #[test]
    fn dead_values_are_not_stored() {
        // 0 writes slot 0 twice, reads others between, and goes on to 1, which leaves.
        let input = region(vec![vec![out(0), test(1), out(0), test(2), jump(&[1])], vec![Kind::Leave]], &[]);
        let ran = along(&input, &allocated(&input), &[0, 1]);
        assert_eq!(stores(&everything(&ran)), 0, "no store on the way to the leave: {ran:?}");
        assert_eq!(stores_of(&ran.leaves[0], 0), 1, "the leave stores slot 0's last value once: {ran:?}");
    }

    /// Values an instruction says die at its start are never stored, though dirty and then
    /// flushed.
    #[test]
    fn dying_values_are_not_stored() {
        let mut input = region(vec![vec![out(0), out(1), test(2), Kind::Flush, Kind::Leave]], &[]);
        input.blocks[0].insts[2].dying = slots(&[0, 1]);
        let ran = along(&input, &allocated(&input), &[0]);
        let emits = everything(&ran);
        assert_eq!((stores_of(&emits, 0), stores_of(&emits, 1)), (0, 0), "{ran:?}");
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
        let mut input = region(vec![vec![out(0), out(1), emitted(0, 1, 2), index(0, 2, 3), index(0, 3, 4), test(4), Kind::Leave]], &[]);
        // The value it takes there dies with it, as an expression's temporary does.
        input.blocks[0].insts[5].dying = slots(&[3]);
        let allocation = allocated(&input);
        for i in [2, 4] {
            assert!(allocation.blocks[0].insts[i].before.is_empty(), "instruction {i}: {:?}", allocation.blocks[0].insts[i]);
        }
    }

    /// A block entered from several places holds at its entry only values used along its trace:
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

    /// When the window is full, a value used further along the trace keeps its register before
    /// one used only on an edge leaving it, even if that edge comes sooner.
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

    /// Slots an op writes on the stack itself, and a stack write's, are read from the stack after
    /// it, not from registers holding their old values; a dirty value whose slot the stack write
    /// replaces is never stored.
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
        input.entered.regs[3] = Some(Held { slots: slots(&[0]), unboxed: false });
        input.entered.regs[5] = Some(Held { slots: slots(&[1]), unboxed: false });
        input.entered.dirty = slots(&[0]);
        let allocation = allocated(&input);
        assert!(allocation.entered.is_empty(), "entering the region: {:?}", allocation.entered);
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

    /// A guard of a value a register holds tests that register, with no store or load.
    #[test]
    fn a_guard_tests_the_register_holding_its_value() {
        let input = region(vec![vec![out(0), Kind::Guard(0), test(0), Kind::Leave]], &[]);
        let allocation = allocated(&input);
        let guard = &allocation.blocks[0].insts[1];
        assert!(guard.before.is_empty() && matches!(guard.at, At::Guard(Some(_))), "the guard: {guard:?}");
    }

    /// Filling a window from the stack loads each value once, however many of its registers hold
    /// it: the others are copied from the first.
    #[test]
    fn a_value_is_loaded_once() {
        let mut contents = Contents::default();
        contents.regs[0] = Some(Held { slots: slots(&[0]), unboxed: false });
        contents.regs[1] = Some(Held { slots: slots(&[0]), unboxed: true });
        contents.regs[2] = Some(Held { slots: slots(&[2, 3]), unboxed: false });
        let fills = contents.loads();
        assert_eq!(loads(&fills), 2, "{fills:?}");
    }
}
