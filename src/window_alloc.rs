//! Register allocation for window ops in the JIT: which window register caches
//! which stack slot. Placements are planned over a compiled region, trace by
//! trace, then code is generated doing what they say. See Note [Register window] and Note [Window
//! allocation].

use smallvec::SmallVec;

use crate::bitset::BitSet;
use crate::emitted::Emitted;
use crate::trace::Slots;
pub use crate::trace::{Keys, SLOT_KEYS};
use crate::window::{Access, Window, WINDOW};

// Note [Window allocation]
// ~~~~~~~~~~~~~~~~~~~~~~~~
// A register holds at most one value, and any number of slots may name it. A
// `Move` emits no code: its destination names its source's value. A named slot
// is dirty while its stack home is stale, and is stored from whichever register
// holds its value. Every edge into a block must deliver its entry window, so the
// window names only what every edge agrees on: one slot per register, and the
// slots the block's context knows hold that slot's value. A version's context
// knows two slots equal only if every jump it accepts does. Allocation has two
// passes over a
// compiled region, trace by trace (see Note [Trace register allocation]):
//
// * Planning placements, one trace at a time ([`plan_trace`], Note [Trace
//   allocation]). A `Placement` says which slot's current value the code
//   wants in each register before a window op, and at a block's start (its
//   entry window); each op gets its `SKIP`.
//
// * Generating code, doing exactly what planning decided.
//   Before each window op, the window is reconciled with the placement planned
//   before it ([`WindowAlloc::reconcile`]): the dirty values it overwrites that
//   survive nowhere else and that the op doesn't rewrite are stored, then its
//   wanted registers are filled as one parallel move (see Note [Parallel
//   moves]). The op then runs at its planned `SKIP` ([`WindowAlloc::op`]).
//   Registers a placement doesn't care about keep their values. Each op's
//   `SKIP` and placement, and each block's entry window, are kept from
//   planning, packed ([`Packed`]).
//
// Any other residual ends a run of window ops and flushes every dirty
// register, except an inline type guard: it tests the register caching its
// slot, and both its edges carry the window on, the failure edge falling
// through to the residual after it (a thunk, which stores the dirty registers
// before it exits, or a jump). A gas exit stores them too, without ending the
// run ([`WindowAlloc::stores`]).
//
// Jumps carry the window across block edges. Each block is entered with a
// window planned for it (see Note [Trace allocation]), and any jump to it
// transfers the window to that one ([`WindowAlloc::transfer`]): dirty values
// the target doesn't carry dirty are stored, then its registers are filled as
// one parallel move. A block's entry window has dirty the slots planned dirty
// and those the first jump to it that is compiled brings dirty, except a loop
// header's, which has dirty exactly the slots the loop writes, as its back edge
// brings them: the back edge doesn't store them every iteration, and the jump
// into the loop stores the rest once, rather than the body whenever it drops
// them.
// The entry stub, for a block entered from the interpreter, loads its window
// from the stack.
//
// A key past a frame's slots names an SSA value, which has no stack home and is
// never dirty: a load of a slot into one, or a store of one into a slot, is a
// `Move`, a rename. A value no register holds is read, for each of its SSA
// names, from its home there: the stack home of a slot that named it clean,
// until that slot is stored, or else a spill slot of the frame, the lowest free
// one, stored to when the value lost its register. A block's entry window
// homes its SSA values only in spill slots. A trace's block whose jump into the
// next has code after it, a guard's other edge, carries its SSA values into the
// next from the window at that jump.

// Note [Parallel moves]
// ~~~~~~~~~~~~~~~~~~~~~
// A parallel move fills distinct destination registers all at once, from
// registers or stack homes. Destinations being distinct, each component of its
// location transfer graph is a "windmill": at most one cycle (the axle), with
// trees (the blades) hanging off it (Rideau, Serpette & Leroy, "Tilting at
// windmills with Coq"; https://compiler.club/parallel-moves/). It is
// sequentialized by peeling blades: a move whose destination no remaining move
// reads is emitted and removed, which may free another. When every remaining
// destination is still read only axles are left: one register of a cycle is
// saved to `SCRATCH` and its readers redirected there, turning the cycle into a
// blade. Loads read no register, so they are never on an axle. `SCRATCH` holds
// one value at a time: peeling doesn't stall again until a cycle broken through
// it has peeled completely.

// Note [Unboxed doubles]
// ~~~~~~~~~~~~~~~~~~~~~~
// Each window register is a pair: its general register, which holds a value
// boxed, and the XMM register of the same index, which holds a double unboxed.
// A cached value is in one of the two, its register's form. A window op takes
// and gives each operand in one form (`Window::doubles`): allocation brings a
// value into the form its op wants as it moves it into the op's run, unboxing
// or boxing it on the way. Nothing outside the JIT knows a value is unboxed: on
// the stack, and to every residual, values are boxed, so every edge leaving
// the window (a store, a flush, a snapshot's stores) boxes what it stores.
//
// A block's entry window has each value in the form its next read in the
// trace wants: the edge into the block converts it once, rather than the code
// it enters each time that runs. So a loop's header has the doubles the loop
// computes unboxed, as its back edge brings them.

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

/// Window registers the JIT allocates: the first `ALLOCATED` of the `WINDOW` a
/// stencil passes on. The rest are passed through every op untouched.
pub const ALLOCATED: usize = WINDOW;
const _: () = assert!(ALLOCATED <= WINDOW);

const MEMORY_COST: u32 = 4;
const MOVE_COST: u32 = 1;
/// A move between a register's halves, boxing or unboxing on the way.
const CONVERT_COST: u32 = 2;

/// Code the JIT emits for window ops, over [`SCRATCH`] and the window registers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Emit {
    /// Load `slot`'s stack home into `reg`, unboxing it into its XMM half if
    /// `unboxed`.
    Load { reg: usize, slot: usize, unboxed: bool },
    /// Store `reg` to `slot`'s stack home, boxing it from its XMM half if
    /// `unboxed`.
    Store { slot: usize, reg: usize, unboxed: bool },
    /// Load spill slot `spill` into `reg`, unboxing it into its XMM half if `unboxed`.
    Reload { reg: usize, spill: u16, unboxed: bool },
    /// Store `reg` to spill slot `spill`, boxing it from its XMM half if `unboxed`.
    Spill { spill: u16, reg: usize, unboxed: bool },
    /// Copy `src` to `dst`, boxing or unboxing it if their halves differ.
    Move { dst: Loc, src: Loc },
    /// Run the op with its operands at `w[skip..]`.
    Op { skip: usize },
    /// Run the emitted op on the registers placed for its operands. See Note [Emitted ops].
    Emitted,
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
            Emit::Reload { reg, spill, unboxed } => write!(f, "{} <- s{spill}", Loc { reg, unboxed }),
            Emit::Spill { spill, reg, unboxed } => write!(f, "s{spill} <- {}", Loc { reg, unboxed }),
            Emit::Move { dst, src } => write!(f, "{dst} <- {src}"),
            Emit::Op { skip } => write!(f, "op at w{skip}"),
            Emit::Emitted => write!(f, "emitted op"),
        }
    }
}

impl Emit {
    fn cost(self) -> u32 {
        match self {
            Emit::Load { .. } | Emit::Store { .. } | Emit::Reload { .. } | Emit::Spill { .. } => MEMORY_COST,
            Emit::Move { dst, src } if dst.unboxed != src.unboxed => CONVERT_COST,
            Emit::Move { .. } => MOVE_COST,
            Emit::Op { .. } | Emit::Emitted => 0,
        }
    }
}

/// For each window register, the slot whose value it should hold, if any. See Note [Window
/// allocation].
pub type Placement = [Option<usize>; WINDOW];

/// The class of each window slot's value in a block's context, if the context knows one. Slots of
/// one class hold one value whenever the block is entered. See Note [Window allocation].
pub type Equal = std::rc::Rc<[Option<u32>]>;

/// Whether `equal` says slots `a` and `b` hold one value.
fn same(equal: &[Option<u32>], a: usize, b: usize) -> bool {
    a == b || equal.get(a).copied().flatten().is_some_and(|class| equal.get(b).copied().flatten() == Some(class))
}

/// A `Placement` in two bytes per register, to keep per block, with `u16::MAX` for none.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Packed([u16; WINDOW]);

impl Packed {
    pub fn pack(placement: &Placement) -> Packed {
        Packed(placement.map(|key| match key {
            None => u16::MAX,
            Some(key) => u16::try_from(key).ok().filter(|&key| key != u16::MAX).expect("a key below 65535"),
        }))
    }

    pub fn unpack(self) -> Placement {
        self.0.map(|key| (key != u16::MAX).then_some(key as usize))
    }
}

/// A set of keys, as the window asks it.
pub trait KeySet {
    fn has(&self, key: usize) -> bool;
}

impl KeySet for Keys {
    fn has(&self, key: usize) -> bool {
        self.contains(key)
    }
}

impl KeySet for Slots {
    fn has(&self, key: usize) -> bool {
        key < SLOT_KEYS && self.contains(key)
    }
}

/// Every key past a frame's slots: the SSA values.
pub struct Values;

impl KeySet for Values {
    fn has(&self, key: usize) -> bool {
        key >= SLOT_KEYS
    }
}

/// Where an SSA value no register holds is read from: a slot's stack home, or a spill slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Home {
    Slot(usize),
    Spill(u16),
}

/// What the window registers hold at a point in the code. The allocator keeps it to emit only the
/// loads, stores and moves that change it, and a block is entered with the one its jumps bring
/// about. See Note [Window allocation].
#[derive(Debug, Clone, Default)]
pub struct Cache {
    /// The value each register holds, by an id local to this window.
    regs: [Option<u32>; WINDOW],
    /// The registers holding theirs unboxed, bit `reg` for register `reg`: only
    /// registers holding a value. See Note [Unboxed doubles].
    unboxed: BitSet,
    /// The value each named slot has. Several slots may name one value.
    names: std::collections::BTreeMap<usize, u32>,
    /// Named slots whose stack home is stale.
    dirty: SmallVec<[usize; WINDOW]>,
    /// The home of each SSA value no register holds. See Note [Window allocation].
    away: std::collections::BTreeMap<usize, Home>,
    /// The id of the next value.
    next: u32,
}

/// Two windows are equal when each register's value has the same names, form and dirty slots.
/// Value ids don't matter.
impl PartialEq for Cache {
    fn eq(&self, other: &Cache) -> bool {
        let shape = |cache: &Cache| {
            let regs: Vec<Vec<usize>> = (0..WINDOW).map(|reg| {
                let mut names: Vec<usize> = cache.regs[reg].map_or_else(Vec::new, |value| cache.named(value).collect());
                names.sort_unstable();
                names
            }).collect();
            let mut dirty = cache.dirty.to_vec();
            dirty.sort_unstable();
            (regs, cache.unboxed.clone(), dirty, cache.away.clone())
        };
        shape(self) == shape(other)
    }
}

impl Eq for Cache {}

/// Each register holding a value, as `w1=[5,7]`, or `x1=[5]` when unboxed. A dirty slot is marked
/// `*`.
impl std::fmt::Display for Cache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut sep = "";
        write!(f, "{{")?;
        for reg in 0..WINDOW {
            let Some(value) = self.regs[reg] else { continue };
            let names: Vec<String> = self.named(value).map(|slot| format!("{slot}{}", if self.dirty.contains(&slot) { "*" } else { "" })).collect();
            write!(f, "{sep}{}=[{}]", self.loc(reg), names.join(","))?;
            sep = " ";
        }
        for (key, home) in &self.away {
            match home {
                Home::Slot(slot) => write!(f, "{sep}[{key}]@[{slot}]")?,
                Home::Spill(spill) => write!(f, "{sep}[{key}]@s{spill}")?,
            }
            sep = " ";
        }
        write!(f, "}}")
    }
}

impl Cache {
    /// A block's entry window: `regs`, those of `unboxed` unboxed, each register also naming the
    /// slots `equal` says hold its slot's value. A slot is dirty if it is dirty in `from`, the
    /// window of the first jump to the block, or planned dirty in `dirty`. A clean value marked
    /// dirty is only stored again, so any slot can be.
    ///
    /// Each SSA value of `live` that `values`, the window of the jump, has and `regs` has no
    /// register for is homed in a spill slot: its own, if `values` spilled it.
    pub fn entry(regs: Placement, unboxed: &BitSet, from: &Cache, dirty: &impl KeySet, equal: &[Option<u32>], values: &Cache, live: &impl KeySet) -> Cache {
        let mut entry = Cache::default();
        entry.hold(&regs, |reg, _| unboxed.contains(reg));
        for reg in 0..WINDOW {
            let (Some(slot), Some(value)) = (regs[reg], entry.regs[reg]) else { continue };
            for other in 0..equal.len() {
                if same(equal, slot, other) && entry.value(other).is_none() {
                    entry.names.insert(other, value);
                }
            }
        }
        entry.dirty = entry.names.keys().copied().filter(|&slot| slot < SLOT_KEYS && (from.dirty.contains(&slot) || dirty.has(slot))).collect();
        entry.carry(values, |key| live.has(key));
        entry
    }

    /// Home in a spill slot each SSA value `live` that `from` has and no register here holds: its
    /// own, if `from` spilled it, else the lowest free one.
    fn carry(&mut self, from: &Cache, live: impl Fn(usize) -> bool) {
        let values: SmallVec<[usize; WINDOW]> = from.names.keys().chain(from.away.keys()).copied().filter(|&key| key >= SLOT_KEYS && live(key)).collect();
        let away: SmallVec<[usize; WINDOW]> = values.into_iter().filter(|&key| self.value(key).is_none() && !self.away.contains_key(&key)).collect();
        for &key in &away {
            if let Some(Home::Spill(spill)) = from.away.get(&key) {
                self.away.insert(key, Home::Spill(*spill));
            }
        }
        for key in away {
            if !self.away.contains_key(&key) {
                let spill = self.free_spill();
                self.away.insert(key, Home::Spill(spill));
            }
        }
    }

    /// Whether the window has `key`'s value: a register holds it, or an SSA value's home.
    pub fn has_value(&self, key: usize) -> bool {
        self.value(key).is_some() || self.away.contains_key(&key)
    }

    /// Whether an SSA value is homed in spill slot `spill`.
    pub fn spill_taken(&self, spill: u16) -> bool {
        self.away.values().any(|&home| home == Home::Spill(spill))
    }

    /// The lowest spill slot no SSA value is homed in.
    fn free_spill(&self) -> u16 {
        (0..).find(|&spill| !self.away.values().any(|&home| home == Home::Spill(spill))).expect("a free spill slot")
    }

    /// Where `key`'s value is read from when no register holds it: a slot's stack home, an SSA
    /// value's home.
    pub fn home(&self, key: usize) -> Home {
        if key < SLOT_KEYS {
            return Home::Slot(key);
        }
        *self.away.get(&key).unwrap_or_else(|| panic!("SSA value {key} with no register and no home"))
    }

    fn memory(&self, key: usize) -> Source {
        match self.home(key) {
            Home::Slot(slot) => Source::Memory(slot),
            Home::Spill(spill) => Source::Spill(spill),
        }
    }

    /// Before `slot`'s stack home is stored: each SSA value homed there moved to a spill slot.
    fn preserve(&mut self, slot: usize, emits: &mut SmallVec<[Emit; 16]>) {
        let homed: SmallVec<[usize; WINDOW]> = self.away.iter().filter(|&(_, &home)| home == Home::Slot(slot)).map(|(&key, _)| key).collect();
        for key in homed {
            let spill = self.free_spill();
            emits.push(Emit::Load { reg: SCRATCH, slot, unboxed: false });
            emits.push(Emit::Spill { spill, reg: SCRATCH, unboxed: false });
            self.away.insert(key, Home::Spill(spill));
        }
    }

    /// Home each SSA value `now` names whose value no register holds in `self`, the window after:
    /// a slot naming it clean, or stored (`stored`), else a spill slot, stored from its register.
    fn home_lost(&mut self, now: &Cache, stored: &[usize], dying: &Keys, emits: &mut SmallVec<[Emit; 16]>) {
        for (reg, names) in now.values() {
            let Some(value) = now.regs[reg] else { continue };
            if self.regs.contains(&Some(value)) {
                continue;
            }
            let at = names.iter().copied().find(|&slot| slot < SLOT_KEYS && (!now.dirty.contains(&slot) || stored.contains(&slot)));
            let keys: SmallVec<[usize; WINDOW]> = names.iter().copied().filter(|&key| key >= SLOT_KEYS && self.value(key).is_none() && !dying.contains(key)).collect();
            for key in keys {
                let home = match at {
                    Some(slot) => Home::Slot(slot),
                    None => {
                        let spill = self.free_spill();
                        emits.push(Emit::Spill { spill, reg, unboxed: now.unboxed.contains(reg) });
                        Home::Spill(spill)
                    }
                };
                self.away.insert(key, home);
            }
        }
    }

    /// For each register, a slot naming the value it holds.
    pub fn regs(&self) -> Placement {
        self.regs.map(|value| value.and_then(|value| self.named(value).next()))
    }

    /// The registers holding theirs unboxed.
    pub fn unboxed(&self) -> &BitSet {
        &self.unboxed
    }

    /// The half of `reg` holding its value.
    pub fn loc(&self, reg: usize) -> Loc {
        Loc { reg, unboxed: self.unboxed.contains(reg) }
    }

    /// The value `slot` names, if a register holds it.
    fn value(&self, slot: usize) -> Option<u32> {
        self.names.get(&slot).copied()
    }

    /// The slots naming `value`.
    fn named(&self, value: u32) -> impl Iterator<Item = usize> + '_ {
        self.names.iter().filter(move |&(_, &v)| v == value).map(|(&slot, _)| slot)
    }

    /// Whether `reg` holds the value `slot` names.
    fn has(&self, reg: usize, slot: usize) -> bool {
        self.value(slot).is_some_and(|value| self.regs[reg] == Some(value))
    }

    /// A new value's id.
    fn fresh(&mut self) -> u32 {
        self.next += 1;
        self.next - 1
    }

    fn position(&self, slot: usize) -> Option<usize> {
        let value = self.value(slot)?;
        self.regs.iter().position(|&v| v == Some(value))
    }

    /// A register holding `slot`'s value, preferring one in the form `unboxed` asks for.
    fn source(&self, slot: usize, unboxed: bool) -> Option<Loc> {
        let value = self.value(slot)?;
        let regs = || (0..WINDOW).filter(move |&reg| self.regs[reg] == Some(value));
        regs().find(|&reg| self.unboxed.contains(reg) == unboxed).or_else(|| regs().next()).map(|reg| self.loc(reg))
    }

    /// Whether `reg` holds `slot`'s value in the form `unboxed` asks for.
    fn holds(&self, reg: usize, slot: usize, unboxed: bool) -> bool {
        self.has(reg, slot) && self.unboxed.contains(reg) == unboxed
    }

    /// The store bringing dirty `slot`'s stack home up to date.
    fn store(&self, slot: usize) -> Emit {
        let reg = self.position(slot).expect("dirty slot in a register");
        Emit::Store { slot, reg, unboxed: self.unboxed.contains(reg) }
    }

    /// Make `reg` hold `slot`'s value in the form `unboxed` asks for, or nothing if `slot` is
    /// `None`.
    fn set(&mut self, reg: usize, slot: Option<usize>, unboxed: bool) {
        let mut want = [None; WINDOW];
        want[reg] = slot;
        if slot.is_none() {
            self.regs[reg] = None;
            self.unboxed.remove(reg);
            self.prune();
            return;
        }
        self.hold(&want, |_, _| unboxed);
    }

    /// Make each register `want` names a slot for hold that slot's value, all at once, in the form
    /// `form` gives.
    fn hold(&mut self, want: &Placement, form: impl Fn(usize, usize) -> bool) {
        let values: [Option<u32>; WINDOW] = want.map(|slot| slot.map(|slot| match self.value(slot) {
            Some(value) => value,
            None => {
                let value = self.fresh();
                self.names.insert(slot, value);
                value
            },
        }));
        for reg in 0..WINDOW {
            if let (Some(value), Some(slot)) = (values[reg], want[reg]) {
                self.regs[reg] = Some(value);
                self.unboxed.set(reg, form(reg, slot));
            }
        }
        self.prune();
    }

    /// `reg` holds a new value for `slot`, which becomes dirty. The old value keeps its other names.
    fn write(&mut self, reg: usize, slot: usize, unboxed: bool) {
        let value = self.fresh();
        self.names.insert(slot, value);
        self.away.remove(&slot);
        self.regs[reg] = Some(value);
        self.unboxed.set(reg, unboxed);
        if slot < SLOT_KEYS && !self.dirty.contains(&slot) {
            self.dirty.push(slot);
        }
        self.prune();
    }

    /// Drop the names of values no register holds, and empty registers whose value has no name.
    fn prune(&mut self) {
        let regs = self.regs;
        self.names.retain(|_, value| regs.contains(&Some(*value)));
        for reg in 0..WINDOW {
            if self.regs[reg].is_some_and(|value| !self.names.values().any(|&v| v == value)) {
                self.regs[reg] = None;
                self.unboxed.remove(reg);
            }
        }
    }

    /// Each named slot, with the first register holding its value.
    fn slots(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.names.iter().filter_map(|(&slot, &value)| self.regs.iter().position(|&v| v == Some(value)).map(|reg| (reg, slot)))
    }

    /// Each value held, with the first register holding it and the slots naming it.
    fn values(&self) -> impl Iterator<Item = (usize, SmallVec<[usize; WINDOW]>)> + '_ {
        (0..WINDOW).filter_map(|reg| {
            let value = self.regs[reg]?;
            (self.regs.iter().position(|&v| v == Some(value)) == Some(reg)).then(|| (reg, self.named(value).collect()))
        })
    }
}

/// An op placed on its operands' registers: what it emits and the cache it leaves.
struct Plan {
    cost: u32,
    /// Cached values its run overwrites.
    overwritten: usize,
    skip: usize,
    emits: SmallVec<[Emit; 16]>,
    after: Cache,
}

/// Allocates the window registers of a run of window residuals. See Note
/// [Window allocation].
#[derive(Debug)]
pub struct WindowAlloc {
    /// Window registers in use: `ALLOCATED`, or fewer to test register pressure.
    width: usize,
    cache: Cache,
    /// The SSA values the op being placed reads last, which need no home once it overwrites them.
    dying: Keys,
}

impl Default for WindowAlloc {
    fn default() -> Self {
        Self::with_width(ALLOCATED)
    }
}

impl WindowAlloc {
    fn with_width(width: usize) -> Self {
        assert!(width <= WINDOW);
        WindowAlloc { width, cache: Cache::default(), dying: Keys::default() }
    }

    /// Start a block entered with its window holding `cache`.
    pub fn entering(cache: Cache) -> Self {
        WindowAlloc { cache, ..Self::default() }
    }

    /// The SSA values the next op reads last.
    pub fn set_dying(&mut self, keys: Keys) {
        self.dying = keys;
    }

    /// What the window holds now.
    pub fn cache(&self) -> &Cache {
        &self.cache
    }

    /// Leave the window's current contents for a block expecting `to`: store
    /// the dirty values `to` doesn't carry dirty, then fill its registers (see
    /// Note [Window allocation]). The window itself is unchanged, for the paths
    /// that don't take this edge.
    pub fn transfer(&self, to: &Cache) -> SmallVec<[Emit; 16]> {
        let now = &self.cache;
        let mut emits: SmallVec<[Emit; 16]> = SmallVec::new();
        // Every read of memory before any write: an SSA value the target wants in a register whose
        // home this transfer overwrites is first copied to a spill slot neither window uses, then
        // values move between spill slots, then into them from registers, then slots are stored.
        let stored: SmallVec<[usize; WINDOW]> = now.dirty.iter().copied().filter(|slot| !to.dirty.contains(slot)).collect();
        let mut moving: SmallVec<[(Source, u16); 4]> = SmallVec::new();
        let mut spilling: SmallVec<[Emit; 4]> = SmallVec::new();
        for (&key, &home) in &to.away {
            let Home::Spill(spill) = home else { unreachable!("an entry window homes SSA values in spill slots") };
            match now.source(key, false) {
                Some(src) => spilling.push(Emit::Spill { spill, reg: src.reg, unboxed: src.unboxed }),
                None if now.home(key) == home => {}
                None => moving.push((now.memory(key), spill)),
            }
        }
        let written = |home: Home| match home {
            Home::Slot(slot) => stored.contains(&slot),
            Home::Spill(spill) => to.away.values().any(|&h| h == Home::Spill(spill)),
        };
        let mut moved: SmallVec<[(usize, u16); 4]> = SmallVec::new();
        for key in to.regs().iter().flatten().copied().filter(|&key| key >= SLOT_KEYS && now.value(key).is_none()) {
            let home = now.home(key);
            if !written(home) || moved.iter().any(|&(k, _)| k == key) {
                continue;
            }
            let taken = |spill: u16| now.away.values().chain(to.away.values()).any(|&home| home == Home::Spill(spill)) || moved.iter().any(|&(_, s)| s == spill);
            let spill = (0..).find(|&spill| !taken(spill)).expect("a free spill slot");
            emits.push(match home {
                Home::Slot(slot) => Emit::Load { reg: SCRATCH, slot, unboxed: false },
                Home::Spill(from) => Emit::Reload { reg: SCRATCH, spill: from, unboxed: false },
            });
            emits.push(Emit::Spill { spill, reg: SCRATCH, unboxed: false });
            moved.push((key, spill));
        }
        while !moving.is_empty() {
            let at = moving.iter().position(|&(_, to)| moving.iter().all(|&(from, _)| from != Source::Spill(to))).expect("no cycle of spill slots");
            let (from, spill) = moving.remove(at);
            emits.push(match from {
                Source::Memory(slot) => Emit::Load { reg: SCRATCH, slot, unboxed: false },
                Source::Spill(from) => Emit::Reload { reg: SCRATCH, spill: from, unboxed: false },
                Source::Reg(_) => unreachable!(),
            });
            emits.push(Emit::Spill { spill, reg: SCRATCH, unboxed: false });
        }
        emits.extend(spilling);
        emits.extend(stored.iter().map(|&slot| now.store(slot)));
        let mut moves: SmallVec<[(Loc, Source); 8]> = SmallVec::new();
        let mut copies: SmallVec<[(Loc, Loc); WINDOW]> = SmallVec::new();
        for (reg, slot) in to.regs().iter().enumerate() {
            let Some(slot) = *slot else { continue };
            let dst = to.loc(reg);
            let src = if now.has(reg, slot) { Some(now.loc(reg)) } else { now.source(slot, dst.unboxed) };
            let memory = || moved.iter().find(|&&(key, _)| key == slot).map_or_else(|| now.memory(slot), |&(_, spill)| Source::Spill(spill));
            fill(&mut moves, &mut copies, dst, src, memory);
        }
        parallel_move(&mut moves, &mut emits);
        emits.extend(copies.into_iter().map(|(dst, src)| Emit::Move { dst, src }));
        emits
    }

    /// Whether no register holds a value.
    pub fn is_empty(&self) -> bool {
        self.cache.regs.iter().all(Option::is_none)
    }

    /// The next op of the run: resculpt the window for it at the cheapest of the
    /// `skips` it can run at, and run it. `None` if there are none.
    pub fn op(&mut self, op: &Framed, skips: impl IntoIterator<Item = usize>) -> Option<SmallVec<[Emit; 16]>> {
        let accesses = op.op.accesses();
        let slots = op.slots();
        let plan = skips
            .into_iter()
            .filter(|&skip| skip + slots.len() <= self.width)
            .map(|skip| self.plan(slots, accesses, &op.op.doubles(), &op.run(skip), Some(skip)))
            .min_by_key(|plan| (plan.cost, plan.overwritten, plan.skip))?;
        self.cache = plan.after;
        Some(plan.emits)
    }

    /// Registers for an emitted op's operands from the window as it is, with nothing planned:
    /// each input where it is, or in a free register, its output in an input's register it
    /// overwrites, else a free one, else one no input is in. See Note [Emitted ops].
    pub fn free_regs(&self, op: &Framed) -> SmallVec<[usize; WINDOW]> {
        let (slots, accesses) = (op.slots(), op.op.accesses());
        let now = &self.cache;
        let mut regs: SmallVec<[usize; WINDOW]> = SmallVec::new();
        let mut taken: SmallVec<[usize; WINDOW]> = SmallVec::new();
        let free = |taken: &[usize]| {
            (0..self.width)
                .filter(|reg| !taken.contains(reg))
                .min_by_key(|&reg| match now.regs[reg] {
                    None => 0,
                    Some(value) if now.named(value).all(|slot| !now.dirty.contains(&slot)) => 1,
                    Some(_) => 2,
                })
                .expect("a register for an emitted op's operand")
        };
        for (i, (&slot, access)) in slots.iter().zip(accesses).enumerate() {
            let reg = match access {
                Access::Write => match (0..i).find(|&j| accesses[j].reads() && slots[j] == slot) {
                    Some(j) => regs[j],
                    None => free(&taken),
                },
                _ => match (0..i).find(|&j| accesses[j].reads() && slots[j] == slot) {
                    Some(j) => regs[j],
                    None => now.position(slot).filter(|reg| !taken.contains(reg)).unwrap_or_else(|| free(&taken)),
                },
            };
            regs.push(reg);
            taken.push(reg);
        }
        regs
    }

    /// The next op of the run, an emitted op, its operands in `regs`: bring its inputs there and
    /// run it. See Note [Emitted ops].
    pub fn emitted(&mut self, op: &Framed, regs: &[usize]) -> SmallVec<[Emit; 16]> {
        debug_assert!(
            op.slots().iter().enumerate().all(|(i, &slot)| (0..i).all(|j| op.slots()[j] != slot || op.op.doubles().contains(i) == op.op.doubles().contains(j))),
            "an emitted op taking a slot in two forms"
        );
        let plan = self.plan(op.slots(), op.op.accesses(), &op.op.doubles(), regs, None);
        self.cache = plan.after;
        plan.emits
    }

    /// Before `op` runs with its operands in `regs`, make each register `want` names a slot for hold
    /// that slot's value. Other registers keep theirs. A dirty value about to be lost is stored
    /// first, unless `op` rewrites its slot. See Note [Window allocation].
    pub fn reconcile(&mut self, want: &Placement, framed: &Framed, regs: &[usize]) -> SmallVec<[Emit; 16]> {
        let op = framed.op;
        let rewritten = |slot: usize| framed.slots().iter().zip(op.accesses()).any(|(&s, &a)| s == slot && a.writes());
        let now = &self.cache;
        // Each wanted value in the form its op reads it in, if in one of its operands' registers,
        // else in the one it has.
        let form = |reg: usize, slot: usize| match regs.iter().zip(op.accesses()).position(|(&r, a)| r == reg && a.reads()) {
            Some(i) => op.doubles().contains(i),
            None if now.has(reg, slot) => now.unboxed.contains(reg),
            None => now.source(slot, false).is_some_and(|src| src.unboxed),
        };
        let mut after = now.clone();
        after.hold(want, form);
        let lost: SmallVec<[usize; WINDOW]> = now
            .dirty
            .iter()
            .copied()
            .filter(|&slot| now.value(slot).is_some_and(|value| !after.regs.contains(&Some(value))) && !rewritten(slot))
            .collect();
        // The stores first, each preserving what is homed where it stores, then the lost SSA values
        // homed, at a slot just stored if one names theirs.
        let mut emits: SmallVec<[Emit; 16]> = SmallVec::new();
        for &slot in &lost {
            after.preserve(slot, &mut emits);
            emits.push(now.store(slot));
        }
        after.home_lost(now, &lost, &self.dying, &mut emits);
        let mut moves: SmallVec<[(Loc, Source); 8]> = SmallVec::new();
        let mut copies: SmallVec<[(Loc, Loc); WINDOW]> = SmallVec::new();
        for (reg, &slot) in want.iter().enumerate() {
            let Some(slot) = slot else { continue };
            let dst = after.loc(reg);
            if now.holds(reg, slot, dst.unboxed) {
                continue;
            }
            fill(&mut moves, &mut copies, dst, now.source(slot, dst.unboxed), || after.memory(slot));
        }
        parallel_move(&mut moves, &mut emits);
        emits.extend(copies.into_iter().map(|(dst, src)| Emit::Move { dst, src }));
        let named: SmallVec<[usize; WINDOW]> = after.names.keys().copied().collect();
        after.dirty.retain(|slot| named.contains(slot));
        self.cache = after;
        emits
    }

    /// A register holding `slot`'s current value, if any.
    pub fn register_of(&self, slot: usize) -> Option<usize> {
        self.cache.position(slot)
    }

    /// The stores that bring every dirty slot's stack home up to date, for a
    /// path leaving the window (the cache itself is kept for the other paths).
    pub fn stores(&self) -> SmallVec<[Emit; WINDOW]> {
        self.cache.dirty.iter().map(|&slot| self.cache.store(slot)).collect()
    }

    /// A `Move` from `src` to `dst` done as a rename: `dst` names the value of `src`'s register and
    /// is dirty. The only code is a store of `src`, when `store` asks for one.
    /// A load into an SSA value of a value no register holds names its home: the slot's stack home
    /// until it is stored.
    pub fn rename(&mut self, src: usize, dst: usize, store: bool) -> SmallVec<[Emit; 16]> {
        let mut emits = SmallVec::new();
        let Some(value) = self.cache.value(src) else {
            assert!(dst >= SLOT_KEYS, "a renamed value in a register");
            let home = self.cache.home(src);
            self.cache.away.insert(dst, home);
            return emits;
        };
        if store && self.cache.dirty.contains(&src) {
            self.cache.preserve(src, &mut emits);
            emits.push(self.cache.store(src));
            self.cache.dirty.retain(|slot| *slot != src);
        }
        if src != dst {
            self.cache.names.insert(dst, value);
            self.cache.away.remove(&dst);
            if dst < SLOT_KEYS && !self.cache.dirty.contains(&dst) {
                self.cache.dirty.push(dst);
            }
            self.cache.prune();
        }
        emits
    }

    /// Store the dirty values of `slots`, which their registers keep, clean.
    pub fn clean(&mut self, slots: &impl KeySet) -> SmallVec<[Emit; WINDOW]> {
        let mut emits: SmallVec<[Emit; 16]> = SmallVec::new();
        let cleaned: SmallVec<[usize; WINDOW]> = self.cache.dirty.iter().copied().filter(|&slot| slots.has(slot)).collect();
        for slot in cleaned {
            self.cache.preserve(slot, &mut emits);
            emits.push(self.cache.store(slot));
        }
        self.cache.dirty.retain(|slot| !slots.has(*slot));
        emits.into_iter().collect()
    }

    /// Drop `slots` from the window without storing them: their values are dead.
    pub fn forget(&mut self, slots: &impl KeySet) {
        self.cache.names.retain(|&slot, _| !slots.has(slot));
        self.cache.dirty.retain(|slot| !slots.has(*slot));
        self.cache.away.retain(|&key, _| !slots.has(key));
        self.cache.prune();
    }

    /// End the run: flush every dirty register and empty the window.
    pub fn flush(&mut self) -> SmallVec<[Emit; WINDOW]> {
        let stores = self.stores();
        self.cache = Cache::default();
        stores
    }

    /// Place the op with operand slots `slots` on registers `regs`, one for each operand: a
    /// window op's run at `skip`, or an emitted op's registers with none.
    fn plan(&self, slots: &[usize], accesses: &[Access], doubles: &BitSet, regs: &[usize], skip: Option<usize>) -> Plan {
        let now = &self.cache;
        let rewritten = |slot: usize| slots.iter().zip(accesses).any(|(&s, a)| s == slot && a.writes());

        // Its inputs stay in their registers, in the forms it reads them. Each output is a new value.
        let mut after = now.clone();
        let mut inputs = [None; WINDOW];
        for (i, (&slot, &access)) in slots.iter().zip(accesses).enumerate() {
            if access.reads() {
                inputs[regs[i]] = Some(slot);
            }
        }
        after.hold(&inputs, |reg, _| regs.iter().position(|&r| r == reg).is_some_and(|i| doubles.contains(i)));
        for (i, (&slot, &access)) in slots.iter().zip(accesses).enumerate() {
            if access.writes() {
                after.write(regs[i], slot, doubles.contains(i));
            }
        }

        // A displaced value no other register keeps has its dirty names stored, unless the op
        // rewrites them, and its SSA values homed.
        let mut emits = SmallVec::new();
        let mut overwritten = 0;
        for reg in regs.iter().copied().filter(|&reg| now.regs[reg].is_some()) {
            let value = now.regs[reg].unwrap();
            if after.regs[reg] != Some(value) {
                overwritten += 1;
            }
            if after.regs.contains(&Some(value)) || now.regs.iter().position(|&v| v == Some(value)) != Some(reg) {
                continue;
            }
            for slot in now.named(value).filter(|slot| now.dirty.contains(slot) && !rewritten(*slot)) {
                if !emits.iter().any(|e| matches!(e, Emit::Store { slot: s, .. } if *s == slot)) {
                    after.preserve(slot, &mut emits);
                    emits.push(Emit::Store { slot, reg, unboxed: now.unboxed.contains(reg) });
                }
            }
        }
        let stored: SmallVec<[usize; WINDOW]> = emits.iter().filter_map(|e| match e {
            Emit::Store { slot, .. } => Some(*slot),
            _ => None,
        }).collect();
        after.home_lost(now, &stored, &self.dying, &mut emits);

        // Inputs into their registers in the forms the op takes them, as one parallel move; a
        // repeated input in another register copies its first use afterwards.
        let mut moves: SmallVec<[(Loc, Source); 8]> = SmallVec::new();
        let mut copies: SmallVec<[(Loc, Loc); WINDOW]> = SmallVec::new();
        for (i, (&slot, &access)) in slots.iter().zip(accesses).enumerate() {
            let dst = Loc { reg: regs[i], unboxed: doubles.contains(i) };
            if access == Access::Write || now.holds(dst.reg, slot, dst.unboxed) {
                continue;
            }
            match (0..i).find(|&j| accesses[j].reads() && slots[j] == slot) {
                Some(first) if regs[first] == regs[i] => {}
                Some(first) => copies.push((dst, Loc { reg: regs[first], unboxed: doubles.contains(first) })),
                None => moves.push((dst, now.source(slot, dst.unboxed).map_or_else(|| after.memory(slot), Source::Reg))),
            }
        }
        parallel_move(&mut moves, &mut emits);
        emits.extend(copies.into_iter().map(|(dst, src)| Emit::Move { dst, src }));
        emits.push(skip.map_or(Emit::Emitted, |skip| Emit::Op { skip }));

        for emit in &emits {
            if let Emit::Store { slot, .. } = emit {
                after.dirty.retain(|s| s != slot);
            }
        }
        for (key, _) in slots.iter().zip(accesses).filter(|(_, a)| a.writes()) {
            after.away.remove(key);
        }
        let named: SmallVec<[usize; WINDOW]> = after.names.keys().copied().collect();
        for slot in &after.dirty {
            assert!(named.contains(slot), "dirty slot {slot} dropped without a store");
        }
        let cost = emits.iter().map(|&emit| emit.cost()).sum();
        Plan { cost, overwritten, skip: skip.unwrap_or(0), emits, after }
    }
}

// Note [Trace allocation]
// ~~~~~~~~~~~~~~~~~~~~~~~
// A trace is planned by one forward pass over its steps, running a
// `WindowAlloc` exactly as code generation will, so the window the plan
// expects at each step is the one the code has. What it minimizes is the
// loads and stores on the trace; moves between registers are close to free
// (docs/trace-register-allocation.md).
//
// A value is worth its register until its next beneficial event: a read,
// which keeping it saves a load, or, while it is dirty, an overwrite, which
// keeping it saves a store. A flush ends every value's worth. An edge leaving
// the trace reads what its target does first (the thesis's pseudo-uses): the
// trace's own continuation, and a jump back to a block of the trace, read
// their target's entry window as the trace's ops read their operands. A value
// with no such event is still worth a register, after every value that has
// one, while it is live along a side exit into a block that has run: the
// exit's own trace starts from the window it leaves. At each window op the
// window keeps the op's operands in its run and as many other values as fit
// outside the run, those with the nearest next events first (Belady); the op
// runs at the `SKIP` needing the fewest moves. A value not kept stays where
// it is, unnamed, until something needs its register.
//
// A block's entry window is the window the trace reaches it with, less the
// values of no further worth. The trace's head starts from a hint, as the
// thesis's inter-trace hints: the window an edge from a trace planned earlier
// leaves into it, or the window of a thunk linked into the region's entry.
//
// A trace none of whose steps touches the window, a block of only a thunk or
// only jumps, is the thesis's trivial trace: its blocks are entered with the
// hint as it is, dirty slots and all, and its exits leave it. So a thunk keeps
// the window of the edge into it, for the code compiled once it is forced to
// start from. (The thesis forwards only the values live into the block; what a
// forced thunk's code reads isn't known, so the whole window is forwarded.)
//
// Loads and stores belong where they run least (the thesis's spill and split
// positions, in the least frequent block), and every edge into a block pays
// for its entry window. So where the edge into a block enters more frequent
// code, the block's entry window holds only values live into it that the
// code it enters reads: those the trace brings, and those with events that
// pay, loaded on that edge rather than in the code it enters. It has dirty
// only the slots that code writes, which its own edges into the block bring
// dirty: any other value dirty on the way in is stored on that edge once,
// rather than by the more frequent code whenever it drops it.

/// The `SKIP` a plan places a `Move` renamed at (see `WindowAlloc::rename`): its source's value
/// stored first, or not.
pub const RENAME_STORE: usize = 255;
pub const RENAME: usize = 254;

/// Whether `op` is a `Move`, `R(to) := R(from)`, which the window can do as a rename.
fn is_move(op: Op) -> bool {
    matches!(op, Op::Window(_)) && op.name() == "Move" && op.accesses() == [Access::Read, Access::Write]
}

/// An op on the window: a window op, which runs at a run of it, or an emitted op, whose operands'
/// registers the allocator picks. See Note [Emitted ops].
#[derive(Debug, Clone, Copy)]
pub enum Op<'a> {
    Window(&'a dyn Window),
    Emitted(&'a dyn Emitted),
}

impl<'a> Op<'a> {
    pub fn name(self) -> &'static str {
        match self {
            Op::Window(w) => w.name(),
            Op::Emitted(e) => e.name(),
        }
    }

    pub fn operands(self) -> &'a [usize] {
        match self {
            Op::Window(w) => w.operands(),
            Op::Emitted(e) => e.operands(),
        }
    }

    pub fn accesses(self) -> &'static [Access] {
        match self {
            Op::Window(w) => w.accesses(),
            Op::Emitted(e) => e.accesses(),
        }
    }

    pub fn doubles(self) -> BitSet {
        match self {
            Op::Window(w) => w.doubles(),
            Op::Emitted(e) => e.doubles(),
        }
    }

    /// Whether it may leave the trace to code reading any slot from the stack: an op that selects,
    /// takes its exit 1, or has a cold path.
    fn blind(self) -> bool {
        match self {
            Op::Window(w) => w.selects() || w.exit1().is_some() || (0..WINDOW).any(|skip| w.cold(skip).is_some()),
            Op::Emitted(e) => e.selects(),
        }
    }
}

/// An op as the window sees it: its operands' slots counted from the base of the frame of the
/// code the window is of, which the op's own frame is `offset` slots past when the op is code
/// inlined into it. See Note [Inlined calls].
#[derive(Debug)]
pub struct Framed<'a> {
    pub op: Op<'a>,
    slots: SmallVec<[usize; WINDOW]>,
}

impl<'a> Framed<'a> {
    pub fn new(op: &'a dyn Window, offset: usize) -> Self {
        Framed { op: Op::Window(op), slots: op.operands().iter().map(|&slot| slot.wrapping_add(offset)).collect() }
    }

    pub fn emitted(op: &'a dyn Emitted, offset: usize) -> Self {
        Framed { op: Op::Emitted(op), slots: op.operands().iter().map(|&slot| slot.wrapping_add(offset)).collect() }
    }

    /// The operands' slots, as the window names them.
    pub fn slots(&self) -> &[usize] {
        &self.slots
    }

    /// Its operands' registers at a run of the window at `skip`.
    pub fn run(&self, skip: usize) -> SmallVec<[usize; WINDOW]> {
        (skip..skip + self.slots.len()).collect()
    }

    /// An emitted op's operands' registers, as `place_free` placed them in `want`, its output in
    /// `out`.
    pub fn placed(&self, want: &Placement, out: usize) -> SmallVec<[usize; WINDOW]> {
        self.slots.iter().zip(self.op.accesses())
            .map(|(&slot, access)| match access {
                Access::Write => out,
                _ => want.iter().position(|&s| s == Some(slot)).expect("an emitted op's input placed"),
            })
            .collect()
    }
}

/// A step of a trace, for [`plan_trace`]: its blocks' residuals, as planning
/// sees them.
pub enum Step<'a> {
    /// A block's start, continuing the trace from the step before it: its `Rise` if the edge into
    /// it enters more frequent code, the classes of its slots' values, what is live into it, and
    /// the step the block before leaves into it at if code after its jump comes first.
    Start { rise: Option<Rise>, equal: Equal, live: Keys, entered: Option<usize> },
    /// A window op, and the `SKIP`s it can run at.
    Op(Framed<'a>, SmallVec<[usize; WINDOW]>),
    /// An inline guard testing `slot` in its register, if the window has one.
    Read(usize),
    /// A residual that flushes the window.
    Flush,
    /// Slots whose dirty values are stored, kept in their registers: an op's memory may be their
    /// stack homes. See Note [Window memory].
    Store(Keys),
    /// Slots whose values die, which the window drops without storing them: an inlined callee's
    /// frame past its arguments, its caller's dead temporaries, which it nils. See Note [Inlined
    /// calls].
    Kill(Keys),
    /// SSA values that die on the block's path after the jump its trace goes on through: the
    /// window drops them, but they aren't dead on the trace, which reads on into the next block.
    Forget(Keys),
    /// A jump to the block starting at step `start`, earlier in the trace:
    /// an edge into it, reading its entry window.
    Back(usize),
    /// An edge leaving the trace into a block `reads` are live into, or that
    /// is entered with them: the trace's own continuation if `hot`, else a
    /// side exit (with none, into a block that never ran).
    Exit { hot: bool, reads: Keys },
    /// A thunk the trace may leave through, storing the window: the code it lays out may read
    /// any slot.
    Leave,
}

/// An edge into more frequent code than it leaves: the slots live into the
/// block it enters that the more frequent code reads, and those that code
/// writes. See Note [Trace allocation].
pub struct Rise {
    pub reads: Keys,
    pub writes: Keys,
}

/// A planned trace. See Note [Trace allocation].
pub struct TracePlan {
    /// Per step: at a block's start its entry window, before an op the window
    /// the op wants.
    pub windows: Vec<Placement>,
    pub skips: Vec<usize>,
    /// Per block start, the registers its entry window has unboxed.
    pub unboxed: Vec<BitSet>,
    /// Per block start, the slots its entry window has dirty.
    pub dirty: Vec<Keys>,
    /// Per `Exit`, the window the trace leaves along it.
    pub exits: Vec<Option<Cache>>,
    /// Whether it is a trivial trace, its blocks entered with the hint as it is.
    pub trivial: bool,
}

/// What lies ahead of each step of a trace, for the worth of keeping a value.
/// See Note [Trace allocation].
struct Ahead {
    /// Per slot, the steps reading (`true`) or writing it, in order.
    events: Vec<Vec<(usize, bool)>>,
    /// Per slot, the steps reading it in a form, unboxed or not, in order.
    forms: Vec<Vec<(usize, bool)>>,
    /// Per slot, the side exits it is live along, in order.
    leaves: Vec<Vec<usize>>,
    flushes: Vec<usize>,
    /// Each jump back into the trace, `(back, start)`.
    backs: Vec<(usize, usize)>,
    /// The steps that may leave the trace to code reading any slot from the stack: an exit, a
    /// thunk, an op that can exit.
    blind: Vec<usize>,
}

impl Ahead {
    /// What lies ahead of each of `steps`, whose window is entered from `hint`.
    fn new(steps: &[Step], hint: &Cache) -> Ahead {
        // Every key a step or the hint names.
        let keys = steps
            .iter()
            .filter_map(|s| match s {
                Step::Op(op, _) => op.slots().iter().copied().max(),
                Step::Read(key) => Some(*key),
                Step::Exit { reads: keys, .. } | Step::Store(keys) | Step::Kill(keys) | Step::Forget(keys) => keys.last(),
                Step::Start { rise, live, .. } => rise.as_ref().and_then(|rise| rise.reads.last().max(rise.writes.last())).max(live.last()),
                _ => None,
            })
            .chain(hint.names.keys().copied())
            .max()
            .map_or(SLOT_KEYS, |last| (last + 1).max(SLOT_KEYS));
        let mut ahead = Ahead { events: vec![Vec::new(); keys], forms: vec![Vec::new(); keys], leaves: vec![Vec::new(); keys], flushes: Vec::new(), backs: Vec::new(), blind: Vec::new() };
        let mut renames: Vec<(usize, usize, usize)> = Vec::new();
        for (step, s) in steps.iter().enumerate() {
            match s {
                Step::Op(op, _) if is_move(op.op) && op.slots().iter().any(|&key| key >= SLOT_KEYS) => {
                    // A rename between a slot and an SSA value: the form it reads in is its
                    // destination's next, filled in once that is known.
                    let (src, dst) = (op.slots()[0], op.slots()[1]);
                    ahead.events[src].push((step, true));
                    ahead.events[dst].push((step, false));
                    renames.push((step, src, dst));
                }
                Step::Op(op, _) => {
                    if op.op.blind() {
                        ahead.blind.push(step);
                    }
                    // Its reads before its writes, whatever order its operands are declared in.
                    let operands = op.slots().iter().zip(op.op.accesses()).enumerate();
                    for (i, (&slot, _)) in operands.clone().filter(|(_, (_, access))| access.reads()) {
                        ahead.events[slot].push((step, true));
                        ahead.forms[slot].push((step, op.op.doubles().contains(i)));
                    }
                    for (_, (&slot, _)) in operands.filter(|(_, (_, access))| access.writes()) {
                        ahead.events[slot].push((step, false));
                    }
                }
                Step::Read(slot) => ahead.events[*slot].push((step, true)),
                Step::Exit { hot: true, reads } => {
                    reads.iter().for_each(|slot| ahead.events[slot].push((step, true)));
                    ahead.blind.push(step);
                }
                Step::Exit { hot: false, reads } => {
                    reads.iter().for_each(|slot| ahead.leaves[slot].push(step));
                    ahead.blind.push(step);
                }
                Step::Leave => ahead.blind.push(step),
                Step::Flush => ahead.flushes.push(step),
                Step::Store(slots) => slots.iter().for_each(|slot| ahead.events[slot].push((step, true))),
                Step::Kill(slots) => slots.iter().for_each(|slot| ahead.events[slot].push((step, false))),
                Step::Forget(_) => {}
                Step::Back(start) => ahead.backs.push((step, *start)),
                Step::Start { .. } => {}
            }
        }
        // Last first, so a chain of renames takes the form its last name is read in.
        for &(step, src, dst) in renames.iter().rev() {
            if let Some(unboxed) = ahead.next_form(dst, step) {
                let forms = &mut ahead.forms[src];
                forms.insert(forms.partition_point(|f| f.0 < step), (step, unboxed));
            }
        }
        ahead
    }

    /// The block starting at step `start` is entered with `window`, `unboxed`
    /// its registers holding theirs unboxed: each jump back to it reads that.
    fn entered(&mut self, start: usize, window: &Placement, unboxed: &BitSet) {
        for &(back, _) in self.backs.iter().filter(|&&(_, s)| s == start) {
            for (reg, &slot) in window.iter().enumerate() {
                let Some(slot) = slot else { continue };
                let events = &mut self.events[slot];
                events.insert(events.partition_point(|e| e.0 < back), (back, true));
                let forms = &mut self.forms[slot];
                forms.insert(forms.partition_point(|f| f.0 < back), (back, unboxed.contains(reg)));
            }
        }
    }

    /// The form `slot`'s next read after step `at` takes its current value in,
    /// unboxed or not, if one does before the slot is written or flushed. See
    /// Note [Unboxed doubles].
    fn next_form(&self, slot: usize, at: usize) -> Option<bool> {
        let forms = &self.forms[slot];
        let &(step, unboxed) = forms.get(forms.partition_point(|f| f.0 <= at))?;
        let events = &self.events[slot];
        let written = events[events.partition_point(|e| e.0 <= at)..].iter().find(|e| !e.1).map(|e| e.0);
        let flush = self.flushes.get(self.flushes.partition_point(|&f| f <= at)).copied();
        (written.is_none_or(|w| w >= step) && flush.is_none_or(|f| f > step)).then_some(unboxed)
    }

    /// The worth of keeping `slot` in a register after step `at`, `dirty` or
    /// not, if it has any, least first: how far off its next event that pays
    /// is, or failing one (`true`), the next side exit it is live along.
    fn worth(&self, slot: usize, at: usize, dirty: bool) -> Option<(bool, usize)> {
        if let Some(far) = self.pays(slot, at, dirty) {
            return Some((false, far));
        }
        // Live until its slot is next written, or a flush.
        let written = self.events[slot].get(self.events[slot].partition_point(|e| e.0 <= at)).map(|e| e.0);
        let flushed = self.flushes.get(self.flushes.partition_point(|&f| f <= at)).copied();
        let until = written.into_iter().chain(flushed).min().unwrap_or(usize::MAX);
        let leaves = &self.leaves[slot];
        let leave = leaves.get(leaves.partition_point(|&l| l <= at)).copied().filter(|&l| l < until)?;
        Some((true, leave - at))
    }

    /// Whether `slot`'s value after step `at` is dead: overwritten before anything reads it, the
    /// stack included, as code the trace leaves to may.
    fn dead(&self, slot: usize, at: usize) -> bool {
        let events = &self.events[slot];
        let Some(&(step, read)) = events.get(events.partition_point(|e| e.0 <= at)) else { return false };
        let after = |of: &[usize]| of.get(of.partition_point(|&s| s <= at)).is_none_or(|&s| s > step);
        !read && after(&self.flushes) && after(&self.leaves[slot]) && after(&self.blind)
            && !self.backs.iter().any(|&(back, _)| back > at && back < step)
    }

    /// How far after step `at` keeping `slot` in a register next pays off,
    /// `dirty` or not, if it does: its next event, unless a flush comes first,
    /// if that is a read, or an overwrite of a dirty value.
    fn pays(&self, slot: usize, at: usize, dirty: bool) -> Option<usize> {
        let events = &self.events[slot];
        let &(step, read) = events.get(events.partition_point(|e| e.0 <= at))?;
        let flush = self.flushes.get(self.flushes.partition_point(|&f| f <= at)).copied();
        (flush.is_none_or(|flush| flush > step) && (read || dirty)).then_some(step - at)
    }
}

/// Each value `cache` holds and its worth after step `at` (see `Ahead::worth`),
/// as `slot:distance`, `slot:exit distance` for one live only along a side
/// exit, or `slot:-` for none, for the trace (`alloc` events).
#[cfg(feature = "tracing")]
fn worths(ahead: &Ahead, cache: &Cache, at: usize) -> String {
    cache
        .slots()
        .map(|(_, slot)| match ahead.worth(slot, at, cache.dirty.contains(&slot)) {
            Some((false, far)) => format!("{slot}:{far}"),
            Some((true, far)) => format!("{slot}:exit {far}"),
            None => format!("{slot}:-"),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// Plan a trace's window ops in a window of `width` registers, its head
/// entered from `hint`; `trace` names it in the trace (`alloc` events, see
/// `just trace-sql`). See Note [Trace allocation].
pub fn plan_trace(steps: &[Step], width: usize, hint: &Cache, trace: u64) -> TracePlan {
    let _ = trace;
    assert!(width <= WINDOW);
    let mut ahead = Ahead::new(steps, hint);
    let trivial = steps.iter().all(|s| matches!(s, Step::Start { .. } | Step::Back(_) | Step::Exit { .. } | Step::Leave));
    let mut plan = TracePlan {
        windows: vec![[None; WINDOW]; steps.len()],
        skips: vec![0; steps.len()],
        unboxed: vec![BitSet::default(); steps.len()],
        dirty: vec![Keys::default(); steps.len()],
        exits: vec![None; steps.len()],
        trivial,
    };
    let mut alloc = WindowAlloc { width, cache: hint.clone(), dying: Keys::default() };
    // The steps a block's jump into the next comes before code after it, and the window there.
    let leaves_at: Vec<usize> = steps.iter().filter_map(|s| match s {
        Step::Start { entered, .. } => *entered,
        _ => None,
    }).collect();
    let mut entered: Option<Cache> = None;
    for (step, s) in steps.iter().enumerate() {
        if leaves_at.contains(&step) {
            entered = Some(alloc.cache().clone());
        }
        match s {
            Step::Start { rise, equal, live, .. } => {
                let now = alloc.cache();
                let worth = |slot: usize| ahead.worth(slot, step, now.dirty.contains(&slot));
                let mut regs = [None; WINDOW];
                let mut dirty = Keys::default();
                // An entry window names one slot per register. Each value keeps its register under
                // its first slot, and its other names take free registers. A name left without one
                // is stored on the edge if dirty.
                let put = |regs: &mut Placement, slot: usize, at: Option<usize>| match at.map_or_else(|| (0..width).find(|&reg| regs[reg].is_none()), |reg| regs[reg].is_none().then_some(reg)) {
                    Some(reg) => {
                        regs[reg] = Some(slot);
                        true
                    },
                    None => false,
                };
                // A slot the context knows holds a placed slot's value is named in its register.
                let implied = |regs: &Placement, slot: usize| regs.iter().flatten().any(|&placed| placed != slot && same(equal, placed, slot));
                let place = |regs: &mut Placement, dirty: &mut Keys, names: &[(usize, usize)]| {
                    let mut aliases: SmallVec<[usize; 16]> = SmallVec::new();
                    for &(reg, slot) in names {
                        if implied(regs, slot) {
                            if now.dirty.contains(&slot) {
                                dirty.insert(slot);
                            }
                        } else if !put(regs, slot, Some(reg)) {
                            aliases.push(slot);
                        } else if now.dirty.contains(&slot) {
                            dirty.insert(slot);
                        }
                    }
                    for slot in aliases {
                        if (implied(regs, slot) || put(regs, slot, None)) && now.dirty.contains(&slot) {
                            dirty.insert(slot);
                        }
                    }
                };
                match rise {
                    _ if trivial => {
                        let names: SmallVec<[(usize, usize); 16]> = now.slots().collect();
                        place(&mut regs, &mut dirty, &names);
                    }
                    Some(Rise { reads, writes }) => {
                        // The values worth most, those the trace brings in
                        // place. One it doesn't bring is loaded only for an
                        // event that pays, not to be live along a side exit.
                        let brought = now.slots().map(|(_, slot)| slot).filter(|&slot| reads.contains(slot));
                        let fresh = reads.iter().filter(|&slot| now.position(slot).is_none() && ahead.pays(slot, step, false).is_some());
                        let mut values: SmallVec<[((bool, usize), usize); 16]> = brought.chain(fresh).filter_map(|slot| Some((worth(slot)?, slot))).collect();
                        values.sort_unstable();
                        let mut kept: SmallVec<[usize; 16]> = SmallVec::new();
                        values.retain(|&mut (_, slot)| {
                            let new = !kept.iter().any(|&other| same(equal, other, slot));
                            kept.push(slot);
                            new
                        });
                        values.truncate(width);
                        let names: SmallVec<[(usize, usize); 16]> = values.iter().filter_map(|&(_, slot)| Some((now.position(slot)?, slot))).collect();
                        // Only the slots the entered code writes are dirty on entry.
                        place(&mut regs, &mut Keys::default(), &names);
                        for &(_, slot) in &values {
                            if now.position(slot).is_none() && !implied(&regs, slot) {
                                put(&mut regs, slot, None);
                            }
                        }
                        for slot in writes.iter().filter(|&slot| regs.contains(&Some(slot)) || implied(&regs, slot)).collect::<SmallVec<[usize; 16]>>() {
                            dirty.insert(slot);
                        }
                    }
                    None => {
                        // The slots worth most get registers first.
                        let mut worths: SmallVec<[((bool, usize), (usize, usize)); 16]> = now.slots().filter_map(|name| Some((worth(name.1)?, name))).collect();
                        worths.sort_unstable();
                        let names: SmallVec<[(usize, usize); 16]> = worths.into_iter().map(|(_, name)| name).collect();
                        place(&mut regs, &mut dirty, &names);
                    }
                }
                // Each value in the form its next read wants, else the one it
                // has; a trivial trace's as the hint has it. See Note [Unboxed
                // doubles].
                let mut unboxed = BitSet::default();
                for (reg, &slot) in regs.iter().enumerate() {
                    let Some(slot) = slot else { continue };
                    let has = now.source(slot, false).is_some_and(|src| src.unboxed);
                    let form = if trivial { now.unboxed.contains(reg) } else { ahead.next_form(slot, step).unwrap_or(has) };
                    unboxed.set(reg, form);
                }
                let entry = Cache::entry(regs, &unboxed, &Cache::default(), &dirty, equal, entered.take().as_ref().unwrap_or(now), live);
                #[cfg(feature = "tracing")]
                crate::tracing::instant("alloc", "start", &[
                    ("trace", trace.into()),
                    ("step", step.into()),
                    ("rise", usize::from(rise.is_some()).into()),
                    ("arrives", format!("{now}").as_str().into()),
                    ("worth", worths(&ahead, now, step).as_str().into()),
                    ("entry", format!("{entry}").as_str().into()),
                ]);
                alloc = WindowAlloc { width, cache: entry, dying: Keys::default() };
                ahead.entered(step, &regs, &unboxed);
                plan.windows[step] = regs;
                plan.unboxed[step] = unboxed;
                plan.dirty[step] = dirty;
            }
            Step::Op(..) if let Some(Step::Kill(keys)) = steps.get(step + 1) => {
                alloc.set_dying(keys.clone());
                plan_op(&mut alloc, &ahead, &mut plan, step, s, trace);
                alloc.set_dying(Keys::default());
            }
            Step::Op(..) => plan_op(&mut alloc, &ahead, &mut plan, step, s, trace),
            Step::Flush => {
                #[cfg(feature = "tracing")]
                crate::tracing::instant("alloc", "flush", &[("trace", trace.into()), ("step", step.into()), ("window", format!("{}", alloc.cache()).as_str().into())]);
                alloc.flush();
            }
            Step::Store(slots) => {
                alloc.clean(slots);
            }
            Step::Kill(slots) => {
                #[cfg(feature = "tracing")]
                crate::tracing::instant("alloc", "kill", &[
                    ("trace", trace.into()),
                    ("step", step.into()),
                    ("keys", format!("{:?}", slots.iter().collect::<Vec<_>>()).as_str().into()),
                    ("window", format!("{}", alloc.cache()).as_str().into()),
                ]);
                alloc.forget(slots);
            }
            Step::Forget(keys) => alloc.forget(keys),
            Step::Exit { hot, .. } => {
                #[cfg(feature = "tracing")]
                crate::tracing::instant("alloc", "exit", &[
                    ("trace", trace.into()),
                    ("step", step.into()),
                    ("hot", usize::from(*hot).into()),
                    ("window", format!("{}", alloc.cache()).as_str().into()),
                ]);
                let _ = hot;
                plan.exits[step] = Some(alloc.cache().clone());
            }
            Step::Read(_) | Step::Back(_) | Step::Leave => {}
        }
    }
    plan
}

/// Plan the op at `step` of a trace: a `Move` done as a rename, or an op placed as `place` says.
fn plan_op(alloc: &mut WindowAlloc, ahead: &Ahead, plan: &mut TracePlan, step: usize, s: &Step, trace: u64) {
    let _ = trace;
    match s {
        Step::Op(op, usable) if let Some(store) = renames(alloc, op) => {
            let emits = alloc.rename(op.slots()[0], op.slots()[1], store);
            #[cfg(feature = "tracing")]
            crate::tracing::instant("alloc", "op", &[
                ("trace", trace.into()),
                ("step", step.into()),
                ("name", "Move renamed".into()),
                ("emits", emits.iter().map(|emit| emit.to_string()).collect::<Vec<_>>().join("; ").as_str().into()),
                ("after", format!("{}", alloc.cache()).as_str().into()),
            ]);
            let _ = (emits, usable);
            plan.windows[step] = alloc.cache().regs();
            plan.skips[step] = if store { RENAME_STORE } else { RENAME };
        }
        Step::Op(op, usable) => {
            // An emitted op's `skip` is its output's register. See Note [Emitted ops].
            let (want, skip, regs) = match op.op {
                Op::Window(_) => {
                    let (want, skip) = place(alloc, ahead, step, op, usable);
                    (want, skip, op.run(skip))
                }
                Op::Emitted(_) => {
                    let (want, out) = place_free(alloc, ahead, step, op);
                    (want, out, op.placed(&want, out))
                }
            };
            #[cfg(feature = "tracing")]
            let (before, worth) = (format!("{}", alloc.cache()), worths(ahead, alloc.cache(), step));
            let mut emits = alloc.reconcile(&want, op, &regs);
            emits.extend(match op.op {
                Op::Window(_) => alloc.op(op, [skip]).expect("a placed op runs at its SKIP"),
                Op::Emitted(_) => alloc.emitted(op, &regs),
            });
            #[cfg(feature = "tracing")]
            crate::tracing::instant("alloc", "op", &[
                ("trace", trace.into()),
                ("step", step.into()),
                ("name", op.op.name().into()),
                ("before", before.as_str().into()),
                ("worth", worth.as_str().into()),
                ("skip", skip.into()),
                ("emits", emits.iter().map(|emit| emit.to_string()).collect::<Vec<_>>().join("; ").as_str().into()),
                ("after", format!("{}", alloc.cache()).as_str().into()),
            ]);
            let _ = emits;
            plan.windows[step] = want;
            plan.skips[step] = skip;
        }
        _ => unreachable!("an op's step"),
    }
}

/// Whether the op is a `Move` done as a rename, and if so whether its source is stored first. A
/// move is a rename when a register holds its source.
fn renames(alloc: &WindowAlloc, op: &Framed) -> Option<bool> {
    if !is_move(op.op) {
        return None;
    }
    let (src, dst) = (op.slots()[0], op.slots()[1]);
    if alloc.cache().position(src).is_none() && dst < SLOT_KEYS {
        return None;
    }
    (src != dst).then_some(false)
}

/// The values `now` holds that are worth keeping past step `at`, best first, leaving out the op's
/// inputs `reads`. A value is worth what its best name is worth, ignoring the slots the op
/// rewrites, `writes`. A dirty value goes before a clean one worth as much.
fn kept_values(ahead: &Ahead, now: &Cache, at: usize, reads: &[usize], writes: &[usize]) -> SmallVec<[((bool, usize), usize); WINDOW]> {
    let mut kept: SmallVec<[((bool, usize), usize); WINDOW]> = now
        .values()
        .filter(|(_, names)| !names.iter().any(|slot| reads.contains(slot)))
        .filter_map(|(_, names)| names.iter().copied().filter(|slot| !writes.contains(slot)).filter_map(|slot| Some((ahead.worth(slot, at, now.dirty.contains(&slot))?, slot))).min())
        .collect();
    kept.sort_unstable_by_key(|&(worth, slot)| (worth, !now.dirty.contains(&slot), slot));
    kept
}

/// Where the op at `step` runs, and the window it wants: its inputs in its
/// run, and the values worth most of the others, as many as fit outside it.
/// See Note [Trace allocation].
fn place(alloc: &WindowAlloc, ahead: &Ahead, step: usize, op: &Framed, usable: &[usize]) -> (Placement, usize) {
    let (slots, accesses) = (op.slots(), op.op.accesses());
    let now = alloc.cache();
    let width = alloc.width;
    let reads: SmallVec<[usize; WINDOW]> = slots.iter().zip(accesses).filter(|(_, a)| a.reads()).map(|(&slot, _)| slot).collect();
    let writes: SmallVec<[usize; WINDOW]> = slots.iter().zip(accesses).filter(|(_, a)| a.writes()).map(|(&slot, _)| slot).collect();
    let mut kept = kept_values(ahead, now, step, &reads, &writes);
    kept.truncate(width - slots.len());
    // A register outside the run that already holds a kept value.
    let outside = |slot: usize, run: &std::ops::Range<usize>| (0..width).find(|reg| !run.contains(reg) && now.has(*reg, slot));
    let inputs = |skip: usize| (skip..).zip(slots.iter().zip(accesses)).filter(|(_, (_, a))| a.reads()).map(|(reg, (&slot, _))| (reg, slot));
    let moves = |skip: usize| {
        let run = skip..skip + slots.len();
        let misplaced = inputs(skip).filter(|&(reg, slot)| !now.has(reg, slot) && now.position(slot).is_some()).count();
        misplaced + kept.iter().filter(|&&(_, slot)| outside(slot, &run).is_none()).count()
    };
    let skip = usable.iter().copied().filter(|&skip| skip + slots.len() <= width).min_by_key(|&skip| (moves(skip), skip)).expect("a usable SKIP");
    let run = skip..skip + slots.len();
    let mut want = [None; WINDOW];
    for (reg, slot) in inputs(skip) {
        want[reg] = Some(slot);
    }
    for &(_, slot) in &kept {
        if let Some(reg) = outside(slot, &run) {
            want[reg] = Some(slot);
        }
    }
    // A kept value only in the run moves out, to an empty register if there
    // is one, else over a clean value, else over a dirty one, which is stored.
    let dirty = |reg: usize| now.regs[reg].map(|value| 1 + usize::from(now.named(value).any(|slot| now.dirty.contains(&slot))));
    for &(_, slot) in kept.iter().filter(|&&(_, slot)| outside(slot, &run).is_none()) {
        let reg = (0..width)
            .filter(|&reg| !run.contains(&reg) && want[reg].is_none())
            .min_by_key(|&reg| (dirty(reg), reg))
            .expect("room outside the run");
        want[reg] = Some(slot);
    }
    (want, skip)
}

/// Where the emitted op at `step` runs, and the window it wants. Each input stays in its register
/// or takes a free one. The output takes the register that is cheapest to give up, and the rest
/// keep the values worth most. The output's register is returned in place of a `SKIP`. See Notes
/// [Trace allocation] and [Emitted ops].
fn place_free(alloc: &WindowAlloc, ahead: &Ahead, step: usize, op: &Framed) -> (Placement, usize) {
    let (slots, accesses) = (op.slots(), op.op.accesses());
    let now = alloc.cache();
    let width = alloc.width;
    let reads: SmallVec<[usize; WINDOW]> = slots.iter().zip(accesses).filter(|(_, a)| a.reads()).map(|(&slot, _)| slot).collect();
    let writes: SmallVec<[usize; WINDOW]> = slots.iter().zip(accesses).filter(|(_, a)| a.writes()).map(|(&slot, _)| slot).collect();
    // A value is worth what its best name is worth.
    let worth = |value: u32| now.named(value).filter_map(|slot| ahead.worth(slot, step, now.dirty.contains(&slot))).min();
    let dirty = |value: u32| now.named(value).any(|slot| now.dirty.contains(&slot));
    let mut want: Placement = [None; WINDOW];
    // The cheapest register to take: an empty one, then one holding a worthless value, then the
    // least valuable. A clean value goes before a dirty one worth as much.
    let free = |want: &Placement, taken: &[usize]| {
        (0..width)
            .filter(|reg| want[*reg].is_none() && !taken.contains(reg))
            .min_by_key(|&reg| match now.regs[reg] {
                None => (0, (false, 0), false),
                Some(value) if now.named(value).any(|slot| slots.contains(&slot)) => (3, (false, 0), false),
                Some(value) => match worth(value) {
                    None => (1, (false, 0), dirty(value)),
                    Some((exit, far)) => (2, (!exit, usize::MAX - far), dirty(value)),
                },
            })
            .expect("a register for an emitted op's operand")
    };
    for &slot in &reads {
        if want.contains(&Some(slot)) {
            continue;
        }
        let reg = now.position(slot).filter(|&reg| want[reg].is_none()).unwrap_or_else(|| free(&want, &[]));
        want[reg] = Some(slot);
    }
    let inputs: SmallVec<[usize; WINDOW]> = (0..width).filter(|&reg| want[reg].is_some()).collect();
    let dead = |slot: usize| !now.dirty.contains(&slot) || ahead.dead(slot, step);
    let mut taken: SmallVec<[usize; WINDOW]> = inputs.clone();
    // An op with no output, as a compare, takes no register for one.
    let output = writes.first().copied();
    let out = output.map_or(0, |out_slot| {
        inputs.iter().copied().find(|&reg| want[reg] == Some(out_slot))
            .or_else(|| now.position(out_slot).filter(|&reg| want[reg].is_none()))
            .or_else(|| inputs.iter().copied().find(|&reg| want[reg].is_some_and(|slot| ahead.worth(slot, step, now.dirty.contains(&slot)).is_none() && dead(slot))))
            .unwrap_or_else(|| free(&want, &[]))
    });
    if output.is_some() && !taken.contains(&out) {
        taken.push(out);
    }
    // The values worth most of the others, each in its register if the op doesn't take it, else
    // in a free one, as many as fit.
    for &(_, slot) in &kept_values(ahead, now, step, &reads, &writes) {
        if taken.len() >= width {
            break;
        }
        let at = (0..width).find(|&reg| now.has(reg, slot) && !taken.contains(&reg));
        let reg = match at {
            Some(reg) => reg,
            None => match (0..width).find(|&reg| !taken.contains(&reg) && want[reg].is_none() && now.regs[reg].is_none()) {
                Some(reg) => reg,
                None => continue,
            },
        };
        want[reg] = Some(slot);
        taken.push(reg);
    }
    (want, out)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Source {
    Reg(Loc),
    Memory(usize),
    Spill(u16),
}

/// Add filling `dst` with `slot`'s value, from `src` if a register has it, to
/// `moves`; else from its stack home, or, if another destination already loads
/// it, to `copies`, to copy from that one after the parallel move.
fn fill(moves: &mut SmallVec<[(Loc, Source); 8]>, copies: &mut SmallVec<[(Loc, Loc); WINDOW]>, dst: Loc, src: Option<Loc>, memory: impl FnOnce() -> Source) {
    match src {
        Some(src) => moves.push((dst, Source::Reg(src))),
        None => {
            let memory = memory();
            match moves.iter().find(|(_, src)| *src == memory) {
                Some(&(first, _)) => copies.push((dst, first)),
                None => moves.push((dst, memory)),
            }
        }
    }
}

/// Emit the parallel move `moves` (distinct destinations) as a sequence of
/// moves and loads. A register's halves are distinct locations, and an axle
/// is broken through the scratch of its destination's half. See Note
/// [Parallel moves].
fn parallel_move(moves: &mut SmallVec<[(Loc, Source); 8]>, emits: &mut SmallVec<[Emit; 16]>) {
    moves.retain(|(dst, src)| *src != Source::Reg(*dst));
    while !moves.is_empty() {
        let read = |loc: Loc, moves: &[(Loc, Source)]| moves.iter().any(|(_, src)| *src == Source::Reg(loc));
        match moves.iter().position(|&(dst, _)| !read(dst, moves)) {
            Some(i) => {
                let (dst, src) = moves.remove(i);
                emits.push(match src {
                    Source::Reg(src) => Emit::Move { dst, src },
                    Source::Memory(slot) => Emit::Load { reg: dst.reg, slot, unboxed: dst.unboxed },
                    Source::Spill(spill) => Emit::Reload { reg: dst.reg, spill, unboxed: dst.unboxed },
                });
            }
            None => {
                // Every destination is still read: an axle. Save one in SCRATCH.
                let (dst, _) = moves[0];
                let scratch = Loc { reg: SCRATCH, unboxed: dst.unboxed };
                emits.push(Emit::Move { dst: scratch, src: dst });
                for (_, src) in moves.iter_mut() {
                    if *src == Source::Reg(dst) {
                        *src = Source::Reg(scratch);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lboxed::LBoxed;
    use crate::window::windowed;
    use std::collections::HashMap;

    // Ops of each shape, their operands in window order as the emit sites
    // declare them, and one with its output first.
    windowed!(Bin, [], [], |owner, state, base| (a, b, out d) {
        *d = LBoxed::from_number(crate::unchecked_unwrap(a.as_number()) + crate::unchecked_unwrap(b.as_number()));
    });
    windowed!(BinFirst, [], [], |owner, state, base| (out d, a, b) {
        *d = LBoxed::from_number(crate::unchecked_unwrap(a.as_number()) + crate::unchecked_unwrap(b.as_number()));
    });
    windowed!(Get, [], [], |owner, state, base| (a, out d) {
        *d = a;
    });
    windowed!(Set, [], [], |owner, state, base| (a, b) {
        core::hint::black_box((a, b));
    });
    windowed!(Store, [], [], |owner, state, base| (a, b, c) {
        core::hint::black_box((a, b, c));
    });
    windowed!(Out, [], [], |owner, state, base| (out d) {
        *d = LBoxed::NIL;
    });
    windowed!(Loop, [], [], |owner, state, base| (i, l, s, out v) {
        *v = i;
        core::hint::black_box((l, s));
    });
    windowed!(Move, [], [], |owner, state, base| (a, out d) {
        *d = a;
    });

    /// A test op that takes and gives the operands of `1` unboxed.
    #[derive(Debug)]
    struct Doubles(Box<dyn Window>, BitSet);

    impl Window for Doubles {
        fn name(&self) -> &'static str { self.0.name() }
        fn operands(&self) -> &[usize] { self.0.operands() }
        fn accesses(&self) -> &'static [Access] { self.0.accesses() }
        fn memory(&self) -> crate::window::Memory { self.0.memory() }
        fn as_any(&self) -> &dyn std::any::Any { self.0.as_any() }
        fn captures(&self) -> crate::window::Captures { self.0.captures() }
        fn arity(&self) -> usize { self.0.arity() }
        fn stencil(&self, skip: usize) -> usize { self.0.stencil(skip) }
        fn next(&self) -> usize { self.0.next() }
        fn doubles(&self) -> BitSet { self.1.clone() }
        unsafe fn run<'src, 'intern>(&self, owner: &mut crate::Owner, state: &mut crate::vm::RunState<'src, 'intern>, base: *mut LBoxed<'src, 'intern>, w: &mut crate::window::Regs<'src, 'intern>, skip: usize) {
            unsafe { self.0.run(owner, state, base, w, skip) }
        }
        fn on_stack<'src, 'intern>(&self, owner: &mut crate::Owner, state: &mut crate::vm::RunState<'src, 'intern>) { self.0.on_stack(owner, state) }
    }

    /// A test emitted op, of a window op's operands, accesses and forms. See Note [Emitted ops].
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
        fn with_operands(&self, _: &[usize]) -> std::rc::Rc<dyn Emitted> { unreachable!() }
    }

    /// A test op as a window op, or as an emitted op.
    enum Built {
        Window(Box<dyn Window>),
        Emitted(Box<dyn Emitted>),
    }

    impl Built {
        fn framed(&self) -> Framed<'_> {
            match self {
                Built::Window(w) => Framed::new(&**w, 0),
                Built::Emitted(e) => Framed::emitted(&**e, 0),
            }
        }
    }

    /// An op of a test run: its input slots, then its output slot.
    #[derive(Debug, Clone, Copy)]
    enum TestOp {
        /// Arithmetic, `(a, b, out d)`.
        Bin(usize, usize, usize),
        /// Arithmetic declared `(out d, a, b)`.
        BinFirst(usize, usize, usize),
        /// A table get or move, `(a, out d)`.
        Get(usize, usize),
        /// A table set, `(table, value)`.
        Set(usize, usize),
        /// An array set, `(table, key, value)`.
        Store(usize, usize, usize),
        /// An upvalue get or constant load, `(out d)`.
        Out(usize),
        /// A for loop step, `(idx, limit, step, out var)`.
        Loop(usize, usize, usize, usize),
        /// A move, `(a, out d)`, which a plan may do as a rename.
        Move(usize, usize),
    }

    /// Runs allocator output on symbolic values and checks it. Each op must read its inputs' current
    /// values in the forms it takes, each store must write a slot's current value, and at the end
    /// the stack must hold every slot's current value. A value is an id. A slot never written has
    /// its own, a write makes a new one, and a rename copies its source's.
    #[derive(Debug, Default, Clone)]
    struct Machine {
        memory: HashMap<usize, u64>,
        /// Each spill slot's value.
        spills: HashMap<u16, u64>,
        current: HashMap<usize, u64>,
        regs: [Option<u64>; WINDOW + 1],
        xregs: [Option<u64>; WINDOW + 1],
        next: u64,
    }

    impl Machine {
        fn version(map: &HashMap<usize, u64>, slot: usize) -> u64 {
            map.get(&slot).copied().unwrap_or(slot as u64)
        }
        /// A value no slot has had.
        fn fresh(&mut self) -> u64 {
            self.next += 1;
            1 << 32 | self.next
        }
        fn half(&mut self, loc: Loc) -> &mut Option<u64> {
            if loc.unboxed { &mut self.xregs[loc.reg] } else { &mut self.regs[loc.reg] }
        }
        /// Load the registers with the window `cache` describes, each holding its slots' value.
        fn holding(&mut self, cache: &Cache) {
            for (reg, slot) in cache.regs().iter().enumerate() {
                let value = slot.map(|slot| Self::version(&self.current, slot));
                *self.half(cache.loc(reg)) = value;
            }
        }
        /// Check that each register of `cache` holds the current value of every slot naming it, in its
        /// form.
        fn check(&mut self, cache: &Cache, what: &str) {
            for (reg, slot) in cache.slots() {
                let current = Self::version(&self.current, slot);
                assert_eq!(*self.half(cache.loc(reg)), Some(current), "{what}: slot {slot} in register {reg} of {cache}");
            }
        }
        fn exec(&mut self, emit: Emit, op: Option<Op>, regs: &[usize]) {
            match emit {
                Emit::Load { reg, slot, unboxed } => {
                    *self.half(Loc { reg, unboxed }) = Some(Self::version(&self.memory, slot));
                }
                Emit::Store { slot, reg, unboxed } => {
                    let current = Self::version(&self.current, slot);
                    assert_eq!(*self.half(Loc { reg, unboxed }), Some(current), "store of a stale value to {slot}");
                    self.memory.insert(slot, current);
                }
                Emit::Move { dst, src } => {
                    *self.half(dst) = *self.half(src);
                }
                Emit::Reload { reg, spill, unboxed } => {
                    *self.half(Loc { reg, unboxed }) = Some(*self.spills.get(&spill).unwrap_or_else(|| panic!("reload of spill slot {spill}, never stored")));
                }
                Emit::Spill { spill, reg, unboxed } => {
                    let value = self.half(Loc { reg, unboxed }).expect("a spill of an empty register");
                    self.spills.insert(spill, value);
                }
                Emit::Op { .. } | Emit::Emitted => {
                    let op = op.expect("an op");
                    let reg = |i: usize| match emit {
                        Emit::Op { skip } => skip + i,
                        _ => regs[i],
                    };
                    let operands = op.operands().iter().zip(op.accesses()).enumerate();
                    for (i, (&slot, _)) in operands.clone().filter(|(_, (_, a))| a.reads()) {
                        let current = Self::version(&self.current, slot);
                        let loc = Loc { reg: reg(i), unboxed: op.doubles().contains(i) };
                        assert_eq!(*self.half(loc), Some(current), "input {i} of {} on {regs:?}", op.name());
                    }
                    for (i, (&slot, _)) in operands.filter(|(_, (_, a))| a.writes()) {
                        let value = self.fresh();
                        self.current.insert(slot, value);
                        *self.half(Loc { reg: reg(i), unboxed: op.doubles().contains(i) }) = Some(value);
                    }
                }
            }
        }
    }

    /// The ops of a run, the `i`th taking the operands of `doubles(i)` unboxed, its arithmetic and
    /// gets emitted ops if `emitted`.
    fn built(ops: &[TestOp], doubles: impl Fn(usize) -> BitSet, emitted: bool) -> Vec<Built> {
        windows(ops, &doubles)
            .into_iter()
            .zip(ops)
            .enumerate()
            .map(|(i, (w, op))| match op {
                TestOp::Bin(..) | TestOp::BinFirst(..) | TestOp::Get(..) | TestOp::Set(..) if emitted => {
                    // An emitted op takes each of its operands in one form.
                    let forms = if (0..w.arity()).any(|operand| doubles(i).contains(operand)) { (0..w.arity()).collect() } else { BitSet::default() };
                    Built::Emitted(Box::new(TestEmitted(w, forms)))
                }
                _ => Built::Window(w),
            })
            .collect()
    }

    /// The ops of a run, the `i`th taking the operands of `doubles(i)` unboxed.
    fn windows(ops: &[TestOp], doubles: impl Fn(usize) -> BitSet) -> Vec<Box<dyn Window>> {
        ops.iter()
            .enumerate()
            .map(|(i, op)| -> Box<dyn Window> {
                let w: Box<dyn Window> = match *op {
                    TestOp::Bin(a, b, d) => Box::new(Bin::new(&[a, b, d])),
                    TestOp::BinFirst(a, b, d) => Box::new(BinFirst::new(&[d, a, b])),
                    TestOp::Get(a, d) => Box::new(Get::new(&[a, d])),
                    TestOp::Set(a, b) => Box::new(Set::new(&[a, b])),
                    TestOp::Store(a, b, c) => Box::new(Store::new(&[a, b, c])),
                    TestOp::Out(d) => Box::new(Out::new(&[d])),
                    TestOp::Loop(i, l, s, v) => Box::new(Loop::new(&[i, l, s, v])),
                    TestOp::Move(a, d) => Box::new(Move::new(&[a, d])),
                };
                let forms: BitSet = doubles(i).iter().filter(|&operand| operand < w.arity()).collect();
                if forms == BitSet::default() { w } else { Box::new(Doubles(w, forms)) }
            })
            .collect()
    }

    /// Allocate a run streaming and execute it in a window of `width` registers.
    fn run(width: usize, ops: &[TestOp], doubles: impl Fn(usize) -> BitSet, emitted: bool) {
        let built = built(ops, doubles, emitted);
        let mut alloc = WindowAlloc::with_width(width);
        let mut machine = Machine::default();
        for b in &built {
            let framed = b.framed();
            match b {
                Built::Window(_) => {
                    for emit in alloc.op(&framed, 0..WINDOW).unwrap() {
                        machine.exec(emit, Some(framed.op), &[]);
                    }
                }
                Built::Emitted(_) => {
                    let regs = alloc.free_regs(&framed);
                    for emit in alloc.emitted(&framed, &regs) {
                        machine.exec(emit, Some(framed.op), &regs);
                    }
                }
            }
        }
        finish(alloc, machine, ops)
    }

    /// Run the op `framed` at `step` of `plan`, as code generation does: the window reconciled
    /// with the one planned before it, then the op on its planned registers.
    fn planned(alloc: &mut WindowAlloc, machine: &mut Machine, plan: &TracePlan, step: usize, framed: &Framed) {
        let want = plan.windows[step];
        let regs = match framed.op {
            Op::Window(_) => framed.run(plan.skips[step]),
            Op::Emitted(_) => framed.placed(&want, plan.skips[step]),
        };
        for emit in alloc.reconcile(&want, framed, &regs) {
            machine.exec(emit, None, &[]);
        }
        let emits = match framed.op {
            Op::Window(_) => alloc.op(framed, [plan.skips[step]]).unwrap(),
            Op::Emitted(_) => alloc.emitted(framed, &regs),
        };
        for emit in emits {
            machine.exec(emit, Some(framed.op), &regs);
        }
    }

    /// The `SKIP`s a test op can run at: any, or for an emitted op none.
    fn usable(b: &Built) -> SmallVec<[usize; WINDOW]> {
        match b {
            Built::Window(_) => (0..WINDOW).collect(),
            Built::Emitted(_) => SmallVec::new(),
        }
    }

    /// Plan a run as a trace of one block, then execute it as planned in a
    /// window of `width` registers.
    fn run_planned(width: usize, ops: &[TestOp], doubles: impl Fn(usize) -> BitSet, emitted: bool) {
        let built = built(ops, doubles, emitted);
        let steps: Vec<Step> = std::iter::once(Step::Start { rise: None, equal: Equal::default(), live: Keys::default(), entered: None }).chain(built.iter().map(|b| Step::Op(b.framed(), usable(b)))).collect();
        let plan = plan_trace(&steps, width, &Cache::default(), 0);
        let mut alloc = WindowAlloc::with_width(width);
        let mut machine = Machine::default();
        for (i, b) in built.iter().enumerate() {
            planned(&mut alloc, &mut machine, &plan, i + 1, &b.framed());
        }
        finish(alloc, machine, ops)
    }

    /// Flush the window and check the stack holds every slot's latest version.
    fn finish(mut alloc: WindowAlloc, mut machine: Machine, ops: &[TestOp]) {
        for emit in alloc.flush() {
            machine.exec(emit, None, &[]);
        }
        assert!(alloc.is_empty());
        for (&slot, &version) in &machine.current {
            assert_eq!(Machine::version(&machine.memory, slot), version, "slot {slot} not flushed in {ops:?}");
        }
    }

    use TestOp::{Bin as B, Get as G, Loop as L, Out as U, Set as S};

    /// Every sequence of `len` slots over at most `max` distinct slots, up to
    /// renaming: slots numbered in order of first use.
    fn slot_patterns(len: usize, max: usize) -> Vec<Vec<usize>> {
        fn extend(pattern: &mut Vec<usize>, len: usize, max: usize, out: &mut Vec<Vec<usize>>) {
            if pattern.len() == len {
                out.push(pattern.clone());
                return;
            }
            let fresh = pattern.iter().max().map_or(0, |m| m + 1);
            for slot in 0..=fresh.min(max - 1) {
                pattern.push(slot);
                extend(pattern, len, max, out);
                pattern.pop();
            }
        }
        let mut out = Vec::new();
        extend(&mut Vec::new(), len, max, &mut out);
        out
    }

    /// Every run of two or three ops of every shape with at most eight operands
    /// between them, over up to four slots (up to renaming, which the allocator
    /// is indifferent to), is allocated correctly in 4 registers (or as many as
    /// its widest op), so that the runs overwrite dirty values, both streaming
    /// and planned, with every operand boxed, and with ops taking some unboxed.
    #[test]
    fn exhaustive_small_runs() {
        let arity = |op: &TestOp| match op {
            TestOp::Bin(..) | TestOp::BinFirst(..) | TestOp::Store(..) => 3,
            TestOp::Get(..) | TestOp::Set(..) | TestOp::Move(..) => 2,
            TestOp::Out(..) => 1,
            TestOp::Loop(..) => 4,
        };
        let shapes = [B(0, 0, 0), TestOp::BinFirst(0, 0, 0), G(0, 0), S(0, 0), TestOp::Store(0, 0, 0), U(0), L(0, 0, 0, 0)];
        let mut runs: Vec<Vec<TestOp>> = Vec::new();
        for x in shapes {
            for y in shapes {
                if arity(&x) + arity(&y) <= 8 {
                    runs.push(vec![x, y]);
                }
                for z in shapes {
                    if arity(&x) + arity(&y) + arity(&z) <= 8 {
                        runs.push(vec![x, y, z]);
                    }
                }
            }
        }
        for run_shapes in runs {
            for pattern in slot_patterns(run_shapes.iter().map(arity).sum(), 4) {
                let mut slots = pattern.into_iter();
                let mut next = || slots.next().unwrap();
                let ops: Vec<TestOp> = run_shapes
                    .iter()
                    .map(|shape| match shape {
                        TestOp::Bin(..) => B(next(), next(), next()),
                        TestOp::BinFirst(..) => TestOp::BinFirst(next(), next(), next()),
                        TestOp::Get(..) => G(next(), next()),
                        TestOp::Set(..) => S(next(), next()),
                        TestOp::Store(..) => TestOp::Store(next(), next(), next()),
                        TestOp::Out(..) => U(next()),
                        TestOp::Loop(..) => L(next(), next(), next(), next()),
                        TestOp::Move(..) => TestOp::Move(next(), next()),
                    })
                    .collect();
                let width = ops.iter().map(arity).max().unwrap().max(4);
                let forms = |operands: &[usize]| -> BitSet { operands.iter().copied().collect() };
                let patterns: [&dyn Fn(usize) -> BitSet; 3] = [&|_| forms(&[]), &|i| if i % 2 == 0 { forms(&[0, 2]) } else { forms(&[1, 2]) }, &|_| forms(&[0, 1, 2])];
                for doubles in patterns {
                    for emitted in [false, true] {
                        run(width, &ops, doubles, emitted);
                        run_planned(width, &ops, doubles, emitted);
                    }
                }
            }
        }
    }

    /// A xorshift generator, for reproducible random traces.
    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % n as u64) as usize
        }
    }

    /// Random traces of ops over up to six slots, with block starts (some
    /// entered by a rising edge), jumps back to them, flushes, inline guards
    /// and exits, some ops taking some operands unboxed, in windows of 5 to 8
    /// registers, run as the JIT runs a planned
    /// trace: each op reconciled to its planned window, each block entered
    /// through a transfer into its entry window, each jump back's transfer
    /// into its target's checked, and each exit's stores. The trace starts
    /// from a window with dirty slots, and each exit is also followed through
    /// a trivial trace, to its thunk's exit and to a block the thunk is linked
    /// into. Every op reads current values, no write is lost, and the stack
    /// ends current.
    #[test]
    fn random_traces() {
        let mut rng = Rng(0x2545f4914f6cdd1d);
        for _ in 0..3000 {
            let width = 5 + rng.below(WINDOW - 4);
            let mut ops = Vec::new();
            let mut kinds = Vec::new();
            let mut starts = vec![0];
            for _ in 0..1 + rng.below(24) {
                let step = kinds.len() + 1;
                let k = rng.below(16);
                let mut slot = || rng.below(6);
                match k {
                    0 | 4 => {
                        starts.push(step);
                        kinds.push((if k == 0 { 1 } else { 5 }, 0));
                    }
                    1 => kinds.push((2, 0)),
                    2 => kinds.push((3, 0)),
                    3 => kinds.push((4, slot())),
                    5 => kinds.push((6, starts[slot() % starts.len()])),
                    14 => kinds.push((7, 0)),
                    k => {
                        ops.push(match k {
                            6..=8 => B(slot(), slot(), slot()),
                            9 => TestOp::BinFirst(slot(), slot(), slot()),
                            10 => G(slot(), slot()),
                            11 => S(slot(), slot()),
                            12 => U(slot()),
                            13 => L(slot(), slot(), slot(), slot()),
                            _ => TestOp::Move(slot(), slot()),
                        });
                        kinds.push((0, 0));
                    }
                }
            }
            let masks: Vec<BitSet> = ops.iter().map(|_| if rng.below(2) == 0 { (0..4).filter(|_| rng.below(2) == 0).collect() } else { BitSet::default() }).collect();
            let emitted = rng.below(2) == 0;
            let built = built(&ops, |i| masks[i].clone(), emitted);
            let mut next_op = built.iter();
            let some_slots = |rng: &mut Rng| {
                let mut slots = Slots::default();
                (0..rng.below(4)).for_each(|_| slots.insert(rng.below(6)));
                slots
            };
            let steps: Vec<Step> = std::iter::once(Step::Start { rise: None, equal: Equal::default(), live: Keys::default(), entered: None })
                .chain(kinds.iter().map(|&(kind, arg)| match kind {
                    0 => {
                        let b = next_op.next().unwrap();
                        Step::Op(b.framed(), usable(b))
                    }
                    1 => Step::Start { rise: None, equal: Equal::default(), live: Keys::default(), entered: None },
                    2 => Step::Flush,
                    3 => Step::Exit { hot: rng.below(2) == 0, reads: some_slots(&mut rng).into() },
                    4 => Step::Read(arg),
                    5 => Step::Start { rise: Some(Rise { reads: some_slots(&mut rng).into(), writes: some_slots(&mut rng).into() }), equal: Equal::default(), live: Keys::default(), entered: None },
                    7 => Step::Leave,
                    _ => Step::Back(arg),
                }))
                .collect();
            // Any window over `width` registers, some of its slots dirty.
            let some_window = |rng: &mut Rng| {
                let mut window = Cache::default();
                for reg in 0..rng.below(width + 1) {
                    let slot = rng.below(6);
                    if window.position(slot).is_none() {
                        window.set(reg, Some(slot), rng.below(2) == 0);
                        if rng.below(2) == 0 {
                            window.dirty.push(slot);
                        }
                    }
                }
                window
            };
            let hint = some_window(&mut rng);
            // A failure names its trace: its ops, its steps' kinds, and the window it starts from.
            let case = format!("{ops:?}{}, steps {kinds:?}, from {hint}", if emitted { " emitted" } else { "" });
            let replayed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let plan = plan_trace(&steps, width, &hint, 0);
                let mut machine = Machine::default();
                for &slot in &hint.dirty {
                    let value = machine.fresh();
                    machine.current.insert(slot, value);
                }
                machine.holding(&hint);
                let mut alloc = WindowAlloc { width, cache: hint, dying: Keys::default() };
                let mut entries = HashMap::new();
                for (step, s) in steps.iter().enumerate() {
                    match s {
                        Step::Start { rise, equal, .. } => {
                            let from = if rise.is_some() { Cache::default() } else { alloc.cache().clone() };
                            let entry = Cache::entry(plan.windows[step], &plan.unboxed[step], &from, &plan.dirty[step], equal, &from, &Keys::default());
                            for emit in alloc.transfer(&entry) {
                                machine.exec(emit, None, &[]);
                            }
                            entries.insert(step, entry.clone());
                            alloc = WindowAlloc { width, cache: entry, dying: Keys::default() };
                        }
                        // A move planned as a rename: its source's register holds the
                        // destination's new value.
                        Step::Op(op, _) if plan.skips[step] >= RENAME => {
                            let (src, dst) = (op.slots()[0], op.slots()[1]);
                            for emit in alloc.rename(src, dst, plan.skips[step] == RENAME_STORE) {
                                machine.exec(emit, None, &[]);
                            }
                            let value = Machine::version(&machine.current, src);
                            machine.current.insert(dst, value);
                        }
                        Step::Op(op, _) => planned(&mut alloc, &mut machine, &plan, step, op),
                        // Leaving through a thunk, which stores the window.
                        Step::Leave => {
                            let mut taken = machine.clone();
                            for emit in alloc.stores() {
                                taken.exec(emit, None, &[]);
                            }
                            for (&slot, &version) in &taken.current {
                                assert_eq!(Machine::version(&taken.memory, slot), version, "slot {slot} stale at the thunk at step {step} of {ops:?}");
                            }
                        }
                        Step::Flush => {
                            for emit in alloc.flush() {
                                machine.exec(emit, None, &[]);
                            }
                        }
                        Step::Back(start) => {
                            let entry = &entries[start];
                            let mut taken = machine.clone();
                            for emit in alloc.transfer(entry) {
                                taken.exec(emit, None, &[]);
                            }
                            taken.check(entry, &format!("back edge at step {step} of {ops:?}"));
                            for (&slot, &version) in taken.current.iter().filter(|(slot, _)| !entry.dirty.contains(slot)) {
                                assert_eq!(Machine::version(&taken.memory, slot), version, "slot {slot} stale at the back edge at step {step} of {ops:?}");
                            }
                        }
                        Step::Exit { .. } => {
                            let mut taken = machine.clone();
                            for emit in alloc.stores() {
                                taken.exec(emit, None, &[]);
                            }
                            for (&slot, &version) in &taken.current {
                                assert_eq!(Machine::version(&taken.memory, slot), version, "slot {slot} stale at the exit at step {step} of {ops:?}");
                            }
                            // The exit into a thunk-only block, a trivial trace
                            // planned from the window the plan leaves here: its
                            // thunk's exit, and the thunk linked into a block
                            // entered with any window, lose no write.
                            let trivial = plan_trace(&[Step::Start { rise: None, equal: Equal::default(), live: Keys::default(), entered: None }], width, plan.exits[step].as_ref().unwrap(), 0);
                            let entry = Cache::entry(trivial.windows[0], &trivial.unboxed[0], alloc.cache(), &trivial.dirty[0], &[], alloc.cache(), &Keys::default());
                            let mut linked = machine.clone();
                            for emit in alloc.transfer(&entry) {
                                linked.exec(emit, None, &[]);
                            }
                            let thunk = WindowAlloc { width, cache: entry, dying: Keys::default() };
                            let mut exited = linked.clone();
                            for emit in thunk.stores() {
                                exited.exec(emit, None, &[]);
                            }
                            for (&slot, &version) in &exited.current {
                                assert_eq!(Machine::version(&exited.memory, slot), version, "slot {slot} stale at the thunk after step {step} of {ops:?}");
                            }
                            let target = some_window(&mut rng);
                            for emit in thunk.transfer(&target) {
                                linked.exec(emit, None, &[]);
                            }
                            linked.check(&target, &format!("link after step {step} of {ops:?}"));
                            for (&slot, &version) in linked.current.iter().filter(|(slot, _)| !target.dirty.contains(slot)) {
                                assert_eq!(Machine::version(&linked.memory, slot), version, "slot {slot} lost by the link after step {step} of {ops:?} into {target:?}");
                            }
                        }
                        Step::Read(_) => {}
                        Step::Kill(_) | Step::Forget(_) => unreachable!("a test trace kills no slot"),
                        Step::Store(_) => unreachable!("a test trace stores no slot"),
                    }
                }
                finish(alloc, machine, &ops);
            }));
            if let Err(panic) = replayed {
                eprintln!("failing trace: {case}");
                std::panic::resume_unwind(panic);
            }
        }
    }

    /// Each SSA value of `live` in `alloc`'s window holds its current value: in a register naming
    /// it, or at its home.
    fn check_values(machine: &mut Machine, alloc: &WindowAlloc, live: &Keys, what: &str) {
        machine.check(alloc.cache(), what);
        for key in live.iter() {
            let current = Machine::version(&machine.current, key);
            if alloc.cache().value(key).is_some() {
                continue;
            }
            let held = match alloc.cache().home(key) {
                Home::Slot(slot) => Machine::version(&machine.memory, slot),
                Home::Spill(spill) => *machine.spills.get(&spill).unwrap_or_else(|| panic!("{what}: SSA value {key} homed in spill slot {spill}, never stored")),
            };
            assert_eq!(held, current, "{what}: SSA value {key} at its home {:?} in {}", alloc.cache().home(key), alloc.cache());
        }
    }

    /// Random traces as the SSA backend's lowered code gives them: SSA values past the slots, each
    /// defined once, by an op or a load (a `Move` from a slot), stored back by a `Move` into a
    /// slot, killed after their last use, and live across no flush; block starts carrying the SSA
    /// values live into them. Run as the JIT runs a planned trace, every live SSA value holds its
    /// current value after every step, in a register or at its home, every op reads current values,
    /// and every exit leaves the stack current.
    #[test]
    fn random_ssa_traces() {
        #[derive(Clone, Copy, Debug)]
        enum Item {
            Op(usize),
            Start,
            Flush,
            Exit,
            Read(usize),
            Leave,
        }
        let mut rng = Rng(0x9e3779b97f4a7c15);
        for _ in 0..3000 {
            let width = 4 + rng.below(WINDOW - 3);
            let mut ops = Vec::new();
            let mut items = Vec::new();
            let mut values: Vec<usize> = Vec::new();
            for _ in 0..1 + rng.below(30) {
                let k = rng.below(14);
                let mut any = |rng: &mut Rng| if !values.is_empty() && rng.below(2) == 0 { values[rng.below(values.len())] } else { rng.below(6) };
                let fresh = SLOT_KEYS + values.len();
                match k {
                    0 => items.push(Item::Start),
                    1 => items.push(Item::Flush),
                    2 => items.push(Item::Exit),
                    3 => {
                        let key = any(&mut rng);
                        items.push(Item::Read(key));
                    }
                    4 => items.push(Item::Leave),
                    k => {
                        let op = match k {
                            5 | 6 => {
                                let (a, b) = (any(&mut rng), any(&mut rng));
                                values.push(fresh);
                                B(a, b, fresh)
                            }
                            7 => {
                                let a = any(&mut rng);
                                values.push(fresh);
                                G(a, fresh)
                            }
                            // A load.
                            8 | 9 => {
                                values.push(fresh);
                                TestOp::Move(rng.below(6), fresh)
                            }
                            // A store.
                            10 | 11 => {
                                let a = any(&mut rng);
                                TestOp::Move(a, rng.below(6))
                            }
                            12 => {
                                let (a, b) = (any(&mut rng), any(&mut rng));
                                B(a, b, rng.below(6))
                            }
                            _ => {
                                values.push(fresh);
                                U(fresh)
                            }
                        };
                        items.push(Item::Op(ops.len()));
                        ops.push(op);
                    }
                }
            }
            // Each SSA value's last use, by item.
            let uses = |op: &TestOp| -> SmallVec<[usize; 4]> {
                match *op {
                    TestOp::Bin(a, b, _) => [a, b].into_iter().collect(),
                    TestOp::Get(a, _) | TestOp::Move(a, _) => [a].into_iter().collect(),
                    _ => SmallVec::new(),
                }
            };
            let mut last: HashMap<usize, usize> = HashMap::new();
            for (at, item) in items.iter().enumerate() {
                match *item {
                    Item::Op(i) => uses(&ops[i]).into_iter().filter(|&key| key >= SLOT_KEYS).for_each(|key| _ = last.insert(key, at)),
                    Item::Read(key) if key >= SLOT_KEYS => _ = last.insert(key, at),
                    _ => {}
                }
            }
            let defined = |items: &[Item], at: usize| -> Keys {
                let mut keys = Keys::default();
                for item in &items[..at] {
                    if let Item::Op(i) = *item
                        && let TestOp::Bin(_, _, d) | TestOp::Get(_, d) | TestOp::Move(_, d) | TestOp::Out(d) = ops[i]
                        && d >= SLOT_KEYS
                    {
                        keys.insert(d);
                    }
                }
                keys
            };
            // Live before item `at`: defined before it, used at or after it.
            let live = |items: &[Item], at: usize| -> Keys {
                let mut keys = Keys::default();
                defined(items, at).iter().filter(|key| last.get(key).is_some_and(|&l| l >= at)).for_each(|key| keys.insert(key));
                keys
            };
            // No SSA value lives past a flush.
            for at in 0..items.len() {
                if matches!(items[at], Item::Flush) && !live(&items, at).is_empty() {
                    items[at] = Item::Read(rng.below(6));
                }
            }
            let masks: Vec<BitSet> = ops.iter().map(|_| if rng.below(2) == 0 { (0..4).filter(|_| rng.below(2) == 0).collect() } else { BitSet::default() }).collect();
            let emitted = rng.below(2) == 0;
            let built = built(&ops, |i| masks[i].clone(), emitted);
            // The steps, each SSA value killed after its last use, and the live SSA values before each.
            let mut steps: Vec<Step> = vec![Step::Start { rise: None, equal: Equal::default(), live: Keys::default(), entered: None }];
            let mut lives: Vec<Keys> = vec![Keys::default()];
            for (at, item) in items.iter().enumerate() {
                lives.push(live(&items, at));
                steps.push(match *item {
                    Item::Op(i) => Step::Op(built[i].framed(), usable(&built[i])),
                    Item::Start => Step::Start { rise: None, equal: Equal::default(), live: live(&items, at), entered: None },
                    Item::Flush => Step::Flush,
                    Item::Exit => Step::Exit { hot: false, reads: Keys::default() },
                    Item::Read(key) => Step::Read(key),
                    Item::Leave => Step::Leave,
                });
                let mut dying = Keys::default();
                last.iter().filter(|&(_, &l)| l == at).for_each(|(&key, _)| dying.insert(key));
                if !dying.is_empty() {
                    lives.push(live(&items, at + 1));
                    steps.push(Step::Kill(dying));
                }
            }
            let case = format!("{ops:?}{}, items {items:?}, width {width}", if emitted { " emitted" } else { "" });
            // A failure is replayed printing each step's code and the window after it.
            let replay = |verbose: bool| {
                let plan = plan_trace(&steps, width, &Cache::default(), 0);
                let mut machine = Machine::default();
                let mut alloc = WindowAlloc { width, cache: Cache::default(), dying: Keys::default() };
                for (step, s) in steps.iter().enumerate() {
                    // As code generation has it: an op's dying values are those the kill after it names.
                    alloc.set_dying(match steps.get(step + 1) {
                        Some(Step::Kill(keys)) => keys.clone(),
                        _ => Keys::default(),
                    });
                    match s {
                        Step::Start { equal, live, .. } => {
                            let from = alloc.cache().clone();
                            let entry = Cache::entry(plan.windows[step], &plan.unboxed[step], &from, &plan.dirty[step], equal, &from, live);
                            for emit in alloc.transfer(&entry) {
                                machine.exec(emit, None, &[]);
                            }
                            alloc = WindowAlloc { width, cache: entry, dying: Keys::default() };
                        }
                        Step::Op(op, _) if plan.skips[step] >= RENAME => {
                            let (src, dst) = (op.slots()[0], op.slots()[1]);
                            for emit in alloc.rename(src, dst, plan.skips[step] == RENAME_STORE) {
                                machine.exec(emit, None, &[]);
                            }
                            let value = Machine::version(&machine.current, src);
                            machine.current.insert(dst, value);
                        }
                        Step::Op(op, _) => planned(&mut alloc, &mut machine, &plan, step, op),
                        Step::Leave | Step::Exit { .. } => {
                            let mut taken = machine.clone();
                            for emit in alloc.stores() {
                                taken.exec(emit, None, &[]);
                            }
                            for (&slot, &version) in taken.current.iter().filter(|&(&slot, _)| slot < SLOT_KEYS) {
                                assert_eq!(Machine::version(&taken.memory, slot), version, "slot {slot} stale at the exit at step {step}");
                            }
                        }
                        Step::Flush => {
                            for emit in alloc.flush() {
                                machine.exec(emit, None, &[]);
                            }
                        }
                        Step::Kill(keys) => alloc.forget(keys),
                        Step::Read(_) => {}
                        Step::Forget(_) | Step::Store(_) | Step::Back(_) => unreachable!("an SSA test trace has none"),
                    }
                    if verbose {
                        eprintln!("step {step}: window {}", alloc.cache());
                    }
                    check_values(&mut machine, &alloc, lives.get(step + 1).unwrap_or(&Keys::default()), &format!("after step {step}"));
                }
            };
            if let Err(panic) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| replay(false))) {
                eprintln!("failing trace: {case}");
                let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| replay(true)));
                std::panic::resume_unwind(panic);
            }
        }
    }

    /// Every window over three registers and three slots (each register caching
    /// a slot or nothing, each cached slot dirty or not, every value boxed, or
    /// unboxed, or only the second register's) transfers to every other:
    /// afterwards the target's registers hold their slots' current values in
    /// their forms, and every slot it doesn't carry dirty is current on the
    /// stack. A window transfers to itself with no code.
    #[test]
    fn transfer_exhaustive() {
        const REGS: usize = 3;
        const SLOTS: usize = 3;
        let mut caches = Vec::new();
        for code in 0..(SLOTS + 1).pow(REGS as u32) {
            let mut regs = [None; WINDOW];
            let mut digits = code;
            for reg in regs.iter_mut().take(REGS) {
                *reg = (digits % (SLOTS + 1)).checked_sub(1);
                digits /= SLOTS + 1;
            }
            let cached: Vec<usize> = (0..SLOTS).filter(|slot| regs.contains(&Some(*slot))).collect();
            for mask in 0..1u32 << cached.len() {
                let dirty: SmallVec<[usize; WINDOW]> = cached.iter().enumerate().filter(|(i, _)| mask & 1 << i != 0).map(|(_, &slot)| slot).collect();
                for unboxed in [BitSet::default(), [0, 1, 2].into_iter().collect(), [1].into_iter().collect()] {
                    let mut cache = Cache::default();
                    cache.hold(&regs, |reg, _| unboxed.contains(reg));
                    cache.dirty = dirty.clone();
                    caches.push(cache);
                }
            }
        }
        for from in &caches {
            for to in &caches {
                let mut machine = Machine::default();
                for &slot in &from.dirty {
                    let value = machine.fresh();
                    machine.current.insert(slot, value);
                }
                machine.holding(from);
                let emits = WindowAlloc::entering(from.clone()).transfer(to);
                assert!(from != to || emits.is_empty(), "{from:?} to itself: {emits:?}");
                for emit in emits {
                    machine.exec(emit, None, &[]);
                }
                machine.check(to, &format!("{from} to {to}"));
                for slot in (0..SLOTS).filter(|slot| !to.dirty.contains(slot)) {
                    let current = Machine::version(&machine.current, slot);
                    assert_eq!(Machine::version(&machine.memory, slot), current, "{from:?} to {to:?}: slot {slot}");
                }
            }
        }
    }

    /// A trivial trace, a block of only a thunk or only a jump, is entered with
    /// the hint as it is and leaves it along its exit, whether or not the edge
    /// into it enters more frequent code.
    #[test]
    fn trivial_trace_forwards_its_hint() {
        let mut hint = Cache::default();
        hint.set(1, Some(4), true);
        hint.set(3, Some(2), false);
        hint.dirty.push(2);
        let rise = || Some(Rise { reads: Keys::default(), writes: Keys::default() });
        for steps in [vec![Step::Start { rise: None, equal: Equal::default(), live: Keys::default(), entered: None }], vec![Step::Start { rise: rise(), equal: Equal::default(), live: Keys::default(), entered: None }], vec![Step::Start { rise: None, equal: Equal::default(), live: Keys::default(), entered: None }, Step::Exit { hot: true, reads: Keys::default() }]] {
            let plan = plan_trace(&steps, WINDOW, &hint, 0);
            assert!(plan.trivial);
            assert_eq!(plan.windows[0], hint.regs());
            assert_eq!(plan.unboxed[0], hint.unboxed);
            assert_eq!(plan.dirty[0].iter().collect::<Vec<_>>(), vec![2]);
            if steps.len() > 1 {
                assert_eq!(plan.exits[1].as_ref(), Some(&hint));
            }
        }
    }

    /// A renamed move: both slots name one register's value and both are dirty. A snapshot or a flush
    /// stores each of them from that register.
    #[test]
    fn renamed_slots_share_a_register() {
        let mut alloc = WindowAlloc::default();
        let get = Get::new(&[0, 1]);
        alloc.op(&Framed::new(&get, 0), [0]).unwrap();
        let reg = alloc.register_of(1).unwrap();
        assert!(alloc.rename(1, 2, false).is_empty(), "a rename is no code");
        assert_eq!(alloc.register_of(2), Some(reg));
        let mut stores: Vec<(usize, usize)> = alloc.stores().into_iter().map(|emit| match emit {
            Emit::Store { slot, reg, .. } => (slot, reg),
            emit => unreachable!("{emit}"),
        }).collect();
        stores.sort_unstable();
        assert_eq!(stores, vec![(1, reg), (2, reg)]);
    }

    /// A block whose context knows two slots hold one value is entered with them in one register:
    /// planning places one of them, and the entry window names both.
    #[test]
    fn equal_slots_share_an_entry_register() {
        let (get, mov, bin) = (Get::new(&[0, 1]), Move::new(&[1, 2]), Bin::new(&[1, 2, 3]));
        let all = || (0..WINDOW).collect();
        let equal: Equal = [None, Some(0), Some(0)].into_iter().collect();
        let steps = [
            Step::Start { rise: None, equal: Equal::default(), live: Keys::default(), entered: None },
            Step::Op(Framed::new(&get, 0), all()),
            Step::Op(Framed::new(&mov, 0), all()),
            Step::Start { rise: None, equal: equal.clone(), live: Keys::default(), entered: None },
            Step::Op(Framed::new(&bin, 0), all()),
        ];
        let plan = plan_trace(&steps, WINDOW, &Cache::default(), 0);
        assert!(plan.skips[2] >= RENAME, "the move is a rename");
        assert_eq!(plan.windows[3].iter().flatten().filter(|&&slot| slot == 1 || slot == 2).count(), 1, "one register for both slots");
        let entry = Cache::entry(plan.windows[3], &plan.unboxed[3], &Cache::default(), &plan.dirty[3], &equal, &Cache::default(), &Keys::default());
        let reg = entry.position(1).expect("slot 1 in a register");
        assert_eq!(entry.position(2), Some(reg), "slot 2 named in slot 1's register");
    }

    /// Cycles are broken through the scratch of a half: between general
    /// registers, between XMM registers, and between the halves of two
    /// registers, unboxing one into the other while boxing it back.
    #[test]
    fn parallel_move_cycle() {
        let w = |reg| Loc { reg, unboxed: false };
        let x = |reg| Loc { reg, unboxed: true };
        let cases: [&[(Loc, Source)]; 3] = [
            &[(w(0), Source::Reg(w(1))), (w(1), Source::Reg(w(0))), (w(2), Source::Memory(7))],
            &[(x(0), Source::Reg(x(1))), (x(1), Source::Reg(x(0)))],
            &[(x(0), Source::Reg(w(1))), (w(1), Source::Reg(x(0)))],
        ];
        for case in cases {
            let mut moves: SmallVec<[(Loc, Source); 8]> = SmallVec::from_slice(case);
            let mut emits = SmallVec::new();
            parallel_move(&mut moves, &mut emits);
            assert_eq!(emits.iter().filter(|e| matches!(e, Emit::Move { dst: Loc { reg: SCRATCH, .. }, .. })).count(), 1, "{case:?}");
            let mut machine = Machine::default();
            for reg in 0..WINDOW {
                machine.regs[reg] = Some(100 + reg as u64);
                machine.xregs[reg] = Some(200 + reg as u64);
            }
            let before = machine.clone();
            for emit in emits {
                machine.exec(emit, None, &[]);
            }
            for &(dst, src) in case {
                let want = match src {
                    Source::Reg(src) => *before.clone().half(src),
                    Source::Memory(slot) => Some(slot as u64),
                    Source::Spill(_) => unreachable!("no case spills"),
                };
                assert_eq!(*machine.half(dst), want, "{case:?}");
            }
        }
    }
}
