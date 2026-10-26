//! Register allocation for window ops in the JIT: which window register caches
//! which stack slot. Placements are planned over a compiled region, trace by
//! trace, then code is generated doing what they say. See Note [Register window] and Note [Window
//! allocation].

use smallvec::SmallVec;

use crate::bitset::BitSet;
use crate::emitted::Emitted;
use crate::trace::{FutureUse, Slots};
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
// passes over a compiled region, trace by trace (see Note [Trace register
// allocation]):
//
// * Planning placements, one trace at a time. A `Placement` says which slot's
//   current value the code wants in each register before a window op, and at a
//   block's start (its entry window); each op gets its `SKIP`.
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
// window planned for it, and any jump to it transfers the window to that one
// ([`WindowAlloc::transfer`]): dirty values the target doesn't carry dirty are
// stored, then its registers are filled as one parallel move. A block's entry window has dirty the slots planned dirty, and
// those the first jump to it that is compiled brings dirty.
// The entry stub, for a block entered from the interpreter, loads its window
// from the stack.

// Note [Window planning]
// ~~~~~~~~~~~~~~~~~~~~~~
// A trace is planned in one pass from its end back to its head, so that each op
// is placed knowing where the code after it wants its values. Going up, the
// planner keeps what it wants each register to hold: a slot's value, in the
// form its next use takes it. It starts from what the block the trace goes on
// into wants: its entry window if planned already, else the registers its
// future use is hinted to (Note [Future use]).
//
// A window op runs at the `SKIP` costing fewest moves: its outputs landing where
// they are wanted after it, and fewest wanted values displaced from its run.
// Among equally cheap ones it takes the highest, so that the ops before it,
// which mostly declare their outputs last, have room below to leave them where
// it reads them.
// Above it, its inputs are wanted in its run in the forms it reads them, nothing
// is wanted for its outputs, and a displaced value is kept in a free register:
// its hint if free, else one no other value of the block's future use is hinted
// to, else in place of the value wanted furthest ahead, if that is further than
// its own use. An emitted op's output goes where its next use wants it, and each
// input where a later use wants it, else in a free register. Nothing is wanted
// across a flush, and a block's cold path is planned from nothing.
//
// A block's entry window is what is wanted at its start, and the values of the
// block's future use are hinted to where its entry keeps them, unless an earlier
// trace hinted them already. A loop's header keeps dirty the values its future
// use says come in written, so the edge round the loop doesn't store them.
//
// Planning only decides placements: the code reconciles the window with each,
// storing and moving whatever it must (Note [Window allocation]), so a plan is
// correct whatever it decides.

// Note [Parallel moves]
// ~~~~~~~~~~~~~~~~~~~~~
// A parallel move fills distinct destination registers all at once, each with a
// value that registers hold or with a slot's stack home. A value may be held by
// several registers and wanted by several destinations. The destinations
// wanting one value are a class. Its representative is a destination already
// holding the value, if there is one.
//
// The representatives are filled first, each from any location still holding
// its value, preferring one in the form it wants. One waits while it holds the
// last copy of a value whose own representative isn't filled yet. When every
// one waits, what is left is cycles (Rideau, Serpette & Leroy, "Tilting at
// windmills with Coq"; https://compiler.club/parallel-moves/), and one is broken
// by copying such a last copy aside. The copy goes into another destination of
// its own value, which wants it anyway, or else into `SCRATCH`. Loads read no
// register, so they are never on a cycle. Then every other destination is
// copied from a location holding its value, register to register. `SCRATCH`
// holds one value at a time: filling doesn't stall again until a cycle broken
// through it has been filled completely.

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
// A block's entry window has each value in the form its next use wants: the
// edge into the block converts it once, rather than the code it enters each
// time that runs. So a loop's header has the doubles the loop computes unboxed,
// as its back edge brings them.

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
            Emit::Move { dst, src } => write!(f, "{dst} <- {src}"),
            Emit::Op { skip } => write!(f, "op at w{skip}"),
            Emit::Emitted => write!(f, "emitted op"),
        }
    }
}

impl Emit {
    fn cost(self) -> u32 {
        match self {
            Emit::Load { .. } | Emit::Store { .. } => MEMORY_COST,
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

/// A `Placement` in a byte per register, to keep per block: a Lua frame has at
/// most 250 slots, so a slot fits in a byte, with `u8::MAX` for none.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Packed([u8; WINDOW]);

impl Packed {
    pub fn pack(placement: &Placement) -> Packed {
        Packed(placement.map(|slot| match slot {
            None => u8::MAX,
            Some(slot) => u8::try_from(slot).ok().filter(|&byte| byte != u8::MAX).expect("a frame slot below 255"),
        }))
    }

    pub fn unpack(self) -> Placement {
        self.0.map(|byte| (byte != u8::MAX).then_some(byte as usize))
    }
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
            (regs, cache.unboxed.clone(), dirty)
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
        write!(f, "}}")
    }
}

impl Cache {
    /// A block's entry window. Each register of `regs` holds its slot's value, unboxed if
    /// `unboxed` says so, and also names the slots `equal` says hold that value. `from` is the
    /// window of the first jump to the block. A slot is dirty if it is dirty in `from` or planned
    /// dirty in `dirty`. A clean value marked dirty is only stored again, so any slot can be.
    pub fn entry(regs: Placement, unboxed: &BitSet, from: &Cache, dirty: &Slots, equal: &[Option<u32>]) -> Cache {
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
        entry.dirty = entry.names.keys().copied().filter(|&slot| from.dirty.contains(&slot) || dirty.contains(slot)).collect();
        entry
    }

    /// Each register half holding a value, with the value.
    fn holding(&self) -> SmallVec<[(Loc, u32); WINDOW]> {
        (0..WINDOW).filter_map(|reg| Some((self.loc(reg), self.regs[reg]?))).collect()
    }

    /// What a destination wanting `slot`'s current value is filled with.
    fn wanted(&self, slot: usize) -> Wanted {
        self.value(slot).map_or(Wanted::Memory(slot), Wanted::Held)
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

    /// Whether a register other than `reg`, of those `keeps` says keep their values, holds `reg`'s
    /// value: taking `reg` loses nothing.
    fn copied(&self, reg: usize, keeps: impl Fn(usize) -> bool) -> bool {
        self.regs[reg].is_some_and(|value| (0..WINDOW).any(|other| other != reg && self.regs[other] == Some(value) && keeps(other)))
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
        self.regs[reg] = Some(value);
        self.unboxed.set(reg, unboxed);
        if !self.dirty.contains(&slot) {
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
}

impl Default for WindowAlloc {
    fn default() -> Self {
        Self::with_width(ALLOCATED)
    }
}

impl WindowAlloc {
    fn with_width(width: usize) -> Self {
        assert!(width <= WINDOW);
        WindowAlloc { width, cache: Cache::default() }
    }

    /// Start a block entered with its window holding `cache`.
    pub fn entering(cache: Cache) -> Self {
        WindowAlloc { cache, ..Self::default() }
    }

    /// What the window holds now.
    pub fn cache(&self) -> &Cache {
        &self.cache
    }

    /// Leave the window's current contents for a block expecting `to`: store the dirty values `to`
    /// doesn't carry dirty, then fill its registers (see Note [Window allocation]). The window itself
    /// is unchanged, for the paths that don't take this edge.
    pub fn transfer(&self, to: &Cache) -> SmallVec<[Emit; 16]> {
        let now = &self.cache;
        let mut emits: SmallVec<[Emit; 16]> = now
            .dirty
            .iter()
            .filter(|&&slot| !to.dirty.contains(&slot))
            .map(|&slot| now.store(slot))
            .collect();
        let mut wants: SmallVec<[(Loc, Wanted); WINDOW]> = SmallVec::new();
        for reg in 0..WINDOW {
            let Some(value) = to.regs[reg] else { continue };
            // The names of a target register's value hold one value, so any of them is its source.
            // A slot no register names is current on the stack.
            let names = || to.named(value);
            let held = names().find(|&slot| now.has(reg, slot)).or_else(|| names().find(|&slot| now.value(slot).is_some())).map(|slot| now.wanted(slot));
            wants.push((to.loc(reg), held.unwrap_or_else(|| Wanted::Memory(names().next().expect("a held value has a name")))));
        }
        parallel_move(&wants, &now.holding(), &mut emits);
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
                    Some(_) if now.copied(reg, |other| !taken.contains(&other)) => 0,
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
        let mut emits: SmallVec<[Emit; 16]> = now
            .dirty
            .iter()
            .filter(|&&slot| now.value(slot).is_some_and(|value| !after.regs.contains(&Some(value))) && !rewritten(slot))
            .map(|&slot| now.store(slot))
            .collect();
        let wants: SmallVec<[(Loc, Wanted); WINDOW]> = want.iter().enumerate().filter_map(|(reg, &slot)| Some((after.loc(reg), now.wanted(slot?)))).collect();
        parallel_move(&wants, &now.holding(), &mut emits);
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
    pub fn rename(&mut self, src: usize, dst: usize, store: bool) -> SmallVec<[Emit; 16]> {
        let value = self.cache.value(src).expect("a renamed value in a register");
        let mut emits = SmallVec::new();
        if store && self.cache.dirty.contains(&src) {
            emits.push(self.cache.store(src));
            self.cache.dirty.retain(|slot| *slot != src);
        }
        if src != dst {
            self.cache.names.insert(dst, value);
            if !self.cache.dirty.contains(&dst) {
                self.cache.dirty.push(dst);
            }
            self.cache.prune();
        }
        emits
    }

    /// Store the dirty values of `slots`, which their registers keep, clean.
    pub fn clean(&mut self, slots: &Slots) -> SmallVec<[Emit; WINDOW]> {
        let stores = self.cache.dirty.iter().filter(|&&slot| slots.contains(slot)).map(|&slot| self.cache.store(slot)).collect();
        self.cache.dirty.retain(|slot| !slots.contains(*slot));
        stores
    }

    /// Drop `slots` from the window without storing them: their values are dead.
    pub fn forget(&mut self, slots: &Slots) {
        self.cache.names.retain(|&slot, _| !slots.contains(slot));
        self.cache.dirty.retain(|slot| !slots.contains(*slot));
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
        // rewrites them.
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
                    emits.push(Emit::Store { slot, reg, unboxed: now.unboxed.contains(reg) });
                }
            }
        }

        // Inputs into their registers in the forms the op takes them, as one parallel move.
        let mut wants: SmallVec<[(Loc, Wanted); WINDOW]> = SmallVec::new();
        for (i, (&slot, &access)) in slots.iter().zip(accesses).enumerate() {
            let dst = Loc { reg: regs[i], unboxed: doubles.contains(i) };
            if access.reads() && !wants.iter().any(|&(at, _)| at == dst) {
                wants.push((dst, now.wanted(slot)));
            }
        }
        parallel_move(&wants, &now.holding(), &mut emits);
        emits.push(skip.map_or(Emit::Emitted, |skip| Emit::Op { skip }));

        for emit in &emits {
            if let Emit::Store { slot, .. } = emit {
                after.dirty.retain(|s| s != slot);
            }
        }
        let named: SmallVec<[usize; WINDOW]> = after.names.keys().copied().collect();
        for slot in &after.dirty {
            assert!(named.contains(slot), "dirty slot {slot} dropped without a store");
        }
        let cost = emits.iter().map(|&emit| emit.cost()).sum();
        Plan { cost, overwritten, skip: skip.unwrap_or(0), emits, after }
    }
}

/// The `SKIP` a plan places a `Move` renamed at (see `WindowAlloc::rename`): its source's value
/// stored first, or not.
pub const RENAME_STORE: usize = 255;
pub const RENAME: usize = 254;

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

    /// An emitted op's operands' registers, as a plan placed them in `want`, its output in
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

/// A step of a trace's blocks, as planning sees their residuals.
pub enum Step<'a> {
    /// A block's start: the classes of its slots' values, its future use, and whether it heads a
    /// loop. A block after the trace's head continues from its `Continue`.
    Start { equal: Equal, future: FutureUse, header: bool },
    /// The jump into the trace's next block. Steps after it in its block are the cold path, which
    /// the next block isn't entered from.
    Continue,
    /// A window op, and the `SKIP`s it can run at; an emitted op, with none.
    Op(Framed<'a>, SmallVec<[usize; WINDOW]>),
    /// An inline guard testing `slot` in its register, if the window has one.
    Read(usize),
    /// A residual that flushes the window.
    Flush,
    /// Slots whose values die, which the window drops without storing them: an inlined callee's
    /// frame past its arguments, its caller's dead temporaries, which it nils. See Note [Inlined
    /// calls].
    Kill(Slots),
}

/// A planned trace, per step. See Note [Window planning].
pub struct TracePlan {
    /// At a block's start its entry window, before an op the placement the op wants.
    pub windows: Vec<Placement>,
    /// For a window op its `SKIP`, for an emitted op its output's register.
    pub skips: Vec<usize>,
    /// At a block's start, the registers its entry window has unboxed.
    pub unboxed: Vec<BitSet>,
    /// At a block's start, the slots its entry window has dirty.
    pub dirty: Vec<Slots>,
}

/// What planning wants a register to hold, going up a trace: `slot`'s value, in the form its next
/// use takes it, that use being step `at`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Want {
    slot: usize,
    unboxed: bool,
    at: usize,
}

type Wants = [Option<Want>; WINDOW];

fn placement(wants: &Wants) -> Placement {
    wants.map(|want| want.map(|want| want.slot))
}

fn drop_slots(wants: &mut Wants, dropped: impl Fn(usize) -> bool) {
    for want in wants.iter_mut() {
        if want.is_some_and(|want| dropped(want.slot)) {
            *want = None;
        }
    }
}

/// The hints of the future use of the block a step is in. See Note [Future use].
#[derive(Clone, Copy)]
struct Hints<'a>(Option<&'a FutureUse>);

impl Hints<'_> {
    /// The register `slot`'s value is hinted to.
    fn register(self, slot: usize) -> Option<usize> {
        self.0?.hint(slot)?.register.get()
    }

    /// Whether a value other than `slot`'s is hinted to `reg`.
    fn claimed(self, reg: usize, slot: usize) -> bool {
        self.0.is_some_and(|future| future.hints.iter().any(|(other, hint)| *other != slot && hint.register.get() == Some(reg)))
    }
}

/// Keep `want` in one of the first `width` registers outside `avoid`: its hint if free, else a free
/// one no other value is hinted to, else any free one, else in place of the value wanted furthest
/// ahead if that is further than `want`'s use, else nowhere.
fn keep(wants: &mut Wants, want: Want, avoid: &[usize], width: usize, hints: Hints) {
    let free = |reg: usize| reg < width && !avoid.contains(&reg) && wants[reg].is_none();
    let reg = hints
        .register(want.slot)
        .filter(|&reg| free(reg))
        .or_else(|| (0..width).find(|&reg| free(reg) && !hints.claimed(reg, want.slot)))
        .or_else(|| (0..width).find(|&reg| free(reg)))
        .or_else(|| {
            (0..width)
                .filter(|reg| !avoid.contains(reg))
                .max_by_key(|&reg| wants[reg].map_or(0, |other| other.at))
                .filter(|&reg| wants[reg].is_some_and(|other| other.at > want.at))
        });
    if let Some(reg) = reg {
        wants[reg] = Some(want);
    }
}

/// Plan a trace's `steps` in its first `width` registers, from `end`, the slot and form (unboxed or
/// not) the code its last block goes on into wants in each register. See Note [Window planning].
pub fn plan_trace(steps: &[Step], end: &[Option<(usize, bool)>; WINDOW], width: usize) -> TracePlan {
    let n = steps.len();
    let mut plan = TracePlan { windows: vec![[None; WINDOW]; n], skips: vec![0; n], unboxed: vec![BitSet::default(); n], dirty: vec![Slots::default(); n] };
    let mut block = None;
    let hints: Vec<Hints> = steps
        .iter()
        .map(|step| {
            if let Step::Start { future, .. } = step {
                block = Some(future);
            }
            Hints(block)
        })
        .collect();
    let mut wants: Wants = end.map(|want| want.map(|(slot, unboxed)| Want { slot, unboxed, at: n }));
    // The entry window of the block after the one being planned, for the jump into it.
    let mut next_entry = None;
    for at in (0..n).rev() {
        match &steps[at] {
            Step::Start { future, header, .. } => {
                plan.windows[at] = placement(&wants);
                plan.unboxed[at] = (0..WINDOW).filter(|&reg| wants[reg].is_some_and(|want| want.unboxed)).collect();
                for (reg, want) in wants.iter().enumerate().filter_map(|(reg, want)| Some((reg, (*want)?))) {
                    let Some(hint) = future.hint(want.slot) else { continue };
                    if hint.register.get().is_none() {
                        hint.register.set(Some(reg));
                    }
                    if *header && hint.written.get() {
                        plan.dirty[at].insert(want.slot);
                    }
                }
                next_entry = Some(wants);
                wants = [None; WINDOW];
            }
            Step::Continue => wants = next_entry.take().expect("a block after the jump into it"),
            Step::Op(framed, skips) => {
                plan.skips[at] = if skips.is_empty() { plan_emitted(&mut wants, framed, at, width, hints[at]) } else { plan_op(&mut wants, framed, skips, at, width, hints[at]) };
                plan.windows[at] = placement(&wants);
            }
            Step::Read(slot) => {
                if !wants.iter().flatten().any(|want| want.slot == *slot) {
                    keep(&mut wants, Want { slot: *slot, unboxed: false, at }, &[], width, hints[at]);
                }
            }
            Step::Flush => wants = [None; WINDOW],
            Step::Kill(slots) => drop_slots(&mut wants, |slot| slots.contains(slot)),
        }
    }
    plan
}

/// Plan a window op at the cheapest of its `skips`, the op being step `at`, leaving `wants` what
/// the window wants before it. Returns its `SKIP`.
fn plan_op(wants: &mut Wants, framed: &Framed, skips: &[usize], at: usize, width: usize, hints: Hints) -> usize {
    let (slots, accesses, doubles) = (framed.slots(), framed.op.accesses(), framed.op.doubles());
    let writes = |slot: usize| slots.iter().zip(accesses).any(|(&s, a)| s == slot && a.writes());
    let reads = |slot: usize| slots.iter().zip(accesses).any(|(&s, a)| s == slot && a.reads());
    // Whether the op run at `skip` leaves the value `want` names in `reg`: an output there, or an
    // input there it doesn't write.
    let lands = |skip: usize, reg: usize, want: Want| {
        reg.checked_sub(skip).filter(|&i| i < slots.len()).is_some_and(|i| slots[i] == want.slot && (accesses[i].writes() || !writes(want.slot)))
    };
    let cost = |skip: usize| {
        let run = skip..skip + slots.len();
        let mut free = (0..width).filter(|reg| !run.contains(reg) && wants[*reg].is_none()).count();
        let mut cost = 0;
        for (reg, want) in wants.iter().enumerate().filter_map(|(reg, want)| Some((reg, (*want)?))) {
            let operand = writes(want.slot) || reads(want.slot);
            if lands(skip, reg, want) || !run.contains(&reg) && !operand {
                continue;
            }
            // An operand moved where it is wanted after the op, or a displaced value moved to a
            // free register, or with none left reloaded.
            if operand {
                cost += MOVE_COST;
            } else if free > 0 {
                free -= 1;
                cost += MOVE_COST;
            } else {
                cost += MEMORY_COST;
            }
        }
        cost
    };
    let skip = skips
        .iter()
        .copied()
        .filter(|&skip| skip + slots.len() <= width)
        .min_by_key(|&skip| (cost(skip), std::cmp::Reverse(skip)))
        .expect("a SKIP the window fits");
    let run = framed.run(skip);
    let mut displaced: SmallVec<[Want; WINDOW]> = SmallVec::new();
    for &reg in &run {
        if let Some(want) = wants[reg].take()
            && !lands(skip, reg, want)
            && !writes(want.slot)
            && !reads(want.slot)
        {
            displaced.push(want);
        }
    }
    drop_slots(wants, writes);
    for (i, (&slot, access)) in slots.iter().zip(accesses).enumerate() {
        if access.reads() {
            wants[run[i]] = Some(Want { slot, unboxed: doubles.contains(i), at });
        }
    }
    for want in displaced {
        keep(wants, want, &run, width, hints);
    }
    skip
}

/// Plan an emitted op, step `at`: its output in a register its next use wants it in, each input in
/// one a later use wants it in, else a free one, leaving `wants` what the window wants before it.
/// Returns its output's register.
fn plan_emitted(wants: &mut Wants, framed: &Framed, at: usize, width: usize, hints: Hints) -> usize {
    let (slots, accesses, doubles) = (framed.slots(), framed.op.accesses(), framed.op.doubles());
    let writes = |slot: usize| slots.iter().zip(accesses).any(|(&s, a)| s == slot && a.writes());
    let output = slots.iter().zip(accesses).find(|(_, a)| a.writes()).map(|(&slot, _)| slot);
    let wanted = |wants: &Wants, slot: usize, taken: &[usize]| (0..width).find(|reg| !taken.contains(reg) && wants[*reg].is_some_and(|want| want.slot == slot));
    let free = |wants: &Wants, taken: &[usize]| (0..width).find(|reg| !taken.contains(reg) && wants[*reg].is_none());
    let furthest = |wants: &Wants, taken: &[usize]| {
        (0..width).filter(|reg| !taken.contains(reg)).max_by_key(|&reg| wants[reg].map_or(0, |want| want.at)).expect("a register for an emitted op's operand")
    };
    let out = output.map_or(0, |slot| wanted(wants, slot, &[]).or_else(|| free(wants, &[])).unwrap_or_else(|| furthest(wants, &[])));
    // A wanted value whose register an operand takes, kept elsewhere: not one of the op's own.
    let mut displaced: SmallVec<[Want; WINDOW]> = SmallVec::new();
    let mut take = |wants: &mut Wants, reg: usize| {
        if let Some(want) = wants[reg].take()
            && !slots.contains(&want.slot)
        {
            displaced.push(want);
        }
    };
    if output.is_some() {
        take(wants, out);
    }
    drop_slots(wants, writes);
    let mut taken: SmallVec<[usize; WINDOW]> = SmallVec::from_slice(&[out]);
    let mut placed: SmallVec<[(usize, usize); WINDOW]> = SmallVec::new();
    for (i, (&slot, access)) in slots.iter().zip(accesses).enumerate() {
        if !access.reads() {
            continue;
        }
        let reg = match placed.iter().find(|&&(s, _)| s == slot) {
            Some(&(_, reg)) => reg,
            None if output == Some(slot) => out,
            None => {
                let reg = wanted(wants, slot, &taken)
                    .or_else(|| hints.register(slot).filter(|&reg| reg < width && !taken.contains(&reg) && wants[reg].is_none()))
                    .or_else(|| free(wants, &taken))
                    .unwrap_or_else(|| furthest(wants, &taken));
                take(wants, reg);
                taken.push(reg);
                reg
            }
        };
        placed.push((slot, reg));
        wants[reg] = Some(Want { slot, unboxed: doubles.contains(i), at });
    }
    for want in displaced {
        keep(wants, want, &taken, width, hints);
    }
    out
}

/// What a destination of a parallel move is filled with: a value registers hold, by its id in
/// the window, or a slot's stack home.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Wanted {
    Held(u32),
    Memory(usize),
}

/// The destinations of a parallel move wanting one value, and the one filled first.
struct Class {
    wanted: Wanted,
    dsts: SmallVec<[Loc; 4]>,
    rep: Loc,
    filled: bool,
}

/// Emit the moves and loads filling each destination of `wants` with its value. The destinations
/// are distinct, and `holding` says what each location holds now. A register's halves are distinct
/// locations. See Note [Parallel moves].
fn parallel_move(wants: &[(Loc, Wanted)], holding: &[(Loc, u32)], emits: &mut SmallVec<[Emit; 16]>) {
    let mut contents: SmallVec<[(Loc, Wanted); 24]> = holding.iter().map(|&(loc, value)| (loc, Wanted::Held(value))).collect();
    let mut classes: SmallVec<[Class; 8]> = SmallVec::new();
    for &(dst, wanted) in wants {
        match classes.iter_mut().find(|class| class.wanted == wanted) {
            Some(class) => class.dsts.push(dst),
            None => classes.push(Class { wanted, dsts: SmallVec::from_slice(&[dst]), rep: dst, filled: false }),
        }
    }
    for class in &mut classes {
        if let Some(&dst) = class.dsts.iter().find(|&&dst| contents.contains(&(dst, class.wanted))) {
            class.rep = dst;
            class.filled = true;
        }
    }
    let content = |contents: &[(Loc, Wanted)], loc: Loc| contents.iter().find(|&&(at, _)| at == loc).map(|&(_, wanted)| wanted);
    // A location holding `wanted`, preferring one in the form `dst` wants.
    let source = |contents: &[(Loc, Wanted)], wanted: Wanted, dst: Loc| {
        let holders = || contents.iter().filter(move |&&(_, w)| w == wanted).map(|&(loc, _)| loc);
        holders().find(|loc| loc.unboxed == dst.unboxed).or_else(|| holders().next())
    };
    // Whether `loc` can be overwritten: it isn't a filled representative, or the last copy of a
    // value whose representative isn't filled.
    let safe = |contents: &[(Loc, Wanted)], classes: &[Class], loc: Loc| {
        let last = content(contents, loc).is_some_and(|held| {
            classes.iter().any(|class| class.wanted == held && !class.filled) && contents.iter().filter(|&&(_, w)| w == held).count() == 1
        });
        !last && !classes.iter().any(|class| class.filled && class.rep == loc)
    };
    let set = |contents: &mut SmallVec<[(Loc, Wanted); 24]>, loc: Loc, wanted: Wanted| {
        contents.retain(|&mut (at, _)| at != loc);
        contents.push((loc, wanted));
    };
    loop {
        let pending: SmallVec<[usize; 8]> = (0..classes.len()).filter(|&i| !classes[i].filled).collect();
        let Some(&first) = pending.first() else { break };
        if let Some(&i) = pending.iter().find(|&&i| safe(&contents, &classes, classes[i].rep)) {
            let (dst, wanted) = (classes[i].rep, classes[i].wanted);
            emits.push(match wanted {
                Wanted::Held(_) => Emit::Move { dst, src: source(&contents, wanted, dst).expect("a held value in some location") },
                Wanted::Memory(slot) => Emit::Load { reg: dst.reg, slot, unboxed: dst.unboxed },
            });
            set(&mut contents, dst, wanted);
            classes[i].filled = true;
            continue;
        }
        // Every pending representative holds the last copy of a value still wanted: copy one
        // aside, into another destination of that value if one can be overwritten.
        let aside = pending.iter().find_map(|&i| {
            let at = classes[i].rep;
            let held = content(&contents, at)?;
            let owner = classes.iter().find(|class| class.wanted == held)?;
            owner.dsts.iter().copied().find(|&dst| dst != owner.rep && dst != at && safe(&contents, &classes, dst)).map(|dst| (at, dst))
        });
        let (at, dst) = aside.unwrap_or_else(|| {
            let at = classes[first].rep;
            let scratch = Loc { reg: SCRATCH, unboxed: at.unboxed };
            assert!(safe(&contents, &classes, scratch), "SCRATCH holds one value at a time");
            (at, scratch)
        });
        let held = content(&contents, at).expect("a waiting representative holds a value");
        emits.push(Emit::Move { dst, src: at });
        set(&mut contents, dst, held);
    }
    for class in &classes {
        for &dst in class.dsts.iter().filter(|&&dst| dst != class.rep) {
            if content(&contents, dst) != Some(class.wanted) {
                emits.push(Emit::Move { dst, src: source(&contents, class.wanted, dst).expect("a filled value in some location") });
                set(&mut contents, dst, class.wanted);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lboxed::LBoxed;
    use crate::trace::Hint;
    use crate::window::windowed;
    use std::cell::Cell;
    use std::collections::HashMap;
    use std::rc::Rc;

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

    /// Every run of two or three ops of every shape with at most eight operands between them, over
    /// up to four slots (up to renaming, which the allocator is indifferent to), in 4 registers (or
    /// as many as its widest op), so that the runs overwrite dirty values: each run in each set of
    /// forms, with every operand boxed, and with ops taking some unboxed, as window ops and with
    /// emitted ops among them, given to `check` with its width.
    fn small_runs(check: impl Fn(usize, &[TestOp], &dyn Fn(usize) -> BitSet, bool)) {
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
                        check(width, &ops, doubles, emitted);
                    }
                }
            }
        }
    }

    /// Every small run is allocated correctly streaming.
    #[test]
    fn exhaustive_small_runs() {
        small_runs(|width, ops, doubles, emitted| run(width, ops, doubles, emitted));
    }

    /// Every small run is allocated correctly as planned.
    #[test]
    fn exhaustive_planned_runs() {
        small_runs(|width, ops, doubles, emitted| {
            run_planned(width, ops, doubles, emitted);
        });
    }

    /// The steps of one block starting a trace, of `built`'s ops in a window of `width` registers.
    fn block_steps<'a>(built: &'a [Built], width: usize, future: FutureUse, header: bool) -> Vec<Step<'a>> {
        let mut steps = vec![Step::Start { equal: Equal::default(), future, header }];
        steps.extend(built.iter().map(|b| match b {
            Built::Window(w) => Step::Op(b.framed(), (0..=width - w.arity()).collect()),
            Built::Emitted(_) => Step::Op(b.framed(), SmallVec::new()),
        }));
        steps
    }

    /// Execute a planned trace along its hot path in a window of `width` registers, as the JIT
    /// would: the first block entered with its entry window loaded from the stack, each op after
    /// reconciling the window with the placement planned before it, each jump into the next block
    /// through that block's entry window, past the rest of its block. Checks each op reads its
    /// inputs' current values, and that the stack is current once the window is flushed. Returns
    /// the code emitted.
    fn execute(steps: &[Step], plan: &TracePlan, width: usize) -> Vec<Emit> {
        let entry_window = |at: usize, from: &Cache| Cache::entry(plan.windows[at], &plan.unboxed[at], from, &plan.dirty[at], &[]);
        let entry = entry_window(0, &Cache::default());
        let mut machine = Machine::default();
        machine.holding(&entry);
        let mut alloc = WindowAlloc { width, cache: entry };
        let mut emits = Vec::new();
        let mut cold = false;
        for (at, step) in steps.iter().enumerate().skip(1) {
            let mut run = |emit: Emit, op: Option<Op>, regs: &[usize]| {
                machine.exec(emit, op, regs);
                emits.push(emit);
            };
            match step {
                Step::Start { .. } => cold = false,
                _ if cold => {}
                Step::Continue => {
                    let next = at + steps[at..].iter().position(|step| matches!(step, Step::Start { .. })).expect("a block after the jump into it");
                    let to = entry_window(next, alloc.cache());
                    for emit in alloc.transfer(&to) {
                        run(emit, None, &[]);
                    }
                    alloc = WindowAlloc { width, cache: to };
                    machine.check(alloc.cache(), "the next block's entry window");
                    cold = true;
                }
                Step::Op(framed, skips) => {
                    let want = plan.windows[at];
                    let regs = if skips.is_empty() { framed.placed(&want, plan.skips[at]) } else { framed.run(plan.skips[at]) };
                    let mut op = alloc.reconcile(&want, framed, &regs);
                    op.extend(if skips.is_empty() { alloc.emitted(framed, &regs) } else { alloc.op(framed, [plan.skips[at]]).expect("a placed op runs at its SKIP") });
                    for emit in op {
                        run(emit, Some(framed.op), &regs);
                    }
                }
                Step::Read(_) => {}
                Step::Flush => {
                    for emit in alloc.flush() {
                        run(emit, None, &[]);
                    }
                }
                Step::Kill(slots) => alloc.forget(slots),
            }
        }
        for emit in alloc.flush() {
            machine.exec(emit, None, &[]);
        }
        for (&slot, &version) in &machine.current {
            assert_eq!(Machine::version(&machine.memory, slot), version, "slot {slot} not flushed");
        }
        emits
    }

    /// Plan a run as one block in a window of `width` registers and execute it as planned, the
    /// `i`th op taking the operands of `doubles(i)` unboxed, its arithmetic and gets emitted ops if
    /// `emitted`. Returns the code emitted.
    fn run_planned(width: usize, ops: &[TestOp], doubles: impl Fn(usize) -> BitSet, emitted: bool) -> Vec<Emit> {
        let built = built(ops, doubles, emitted);
        let steps = block_steps(&built, width, FutureUse::default(), false);
        let plan = plan_trace(&steps, &[None; WINDOW], width);
        execute(&steps, &plan, width)
    }

    /// An op's output is left where the op after it reads it, at no cost.
    #[test]
    fn an_output_lands_where_it_is_read() {
        let emits = run_planned(WINDOW, &[B(0, 1, 2), G(2, 3), B(3, 0, 4)], |_| BitSet::default(), false);
        assert!(emits.iter().all(|emit| matches!(emit, Emit::Op { .. })), "{emits:?}");
    }

    /// A trace of two blocks, the first with a cold path after its jump into the second, runs as
    /// planned across the jump, its values carried in registers into the second block's entry.
    #[test]
    fn a_trace_goes_on_through_its_next_blocks_entry() {
        let built = built(&[B(0, 1, 2), G(2, 3), G(2, 4), S(4, 0)], |_| BitSet::default(), false);
        let width = WINDOW;
        let skips = |b: &Built| match b {
            Built::Window(w) => (0..=width - w.arity()).collect(),
            Built::Emitted(_) => SmallVec::new(),
        };
        let start = || Step::Start { equal: Equal::default(), future: FutureUse::default(), header: false };
        let steps = vec![
            start(),
            Step::Op(built[0].framed(), skips(&built[0])),
            Step::Continue,
            Step::Op(built[1].framed(), skips(&built[1])),
            start(),
            Step::Op(built[2].framed(), skips(&built[2])),
            Step::Op(built[3].framed(), skips(&built[3])),
        ];
        let plan = plan_trace(&steps, &[None; WINDOW], width);
        // The second block wants slot 2 and 0 at its entry, and the first leaves them there.
        let entry = plan.windows[4];
        assert!(entry.contains(&Some(2)) && entry.contains(&Some(0)), "{entry:?}");
        let emits = execute(&steps, &plan, width);
        assert!(!emits.iter().any(|emit| matches!(emit, Emit::Load { .. })), "{emits:?}");
    }

    /// A loop's header keeps dirty in its entry window the values its future use says come in
    /// written, and hints the values of its future use to where its entry keeps them.
    #[test]
    fn a_loop_header_keeps_written_values_dirty() {
        let hint = |written: bool| Rc::new(Hint { register: Cell::new(None), written: Cell::new(written) });
        let (written, read) = (hint(true), hint(false));
        let mut slots = Slots::default();
        slots.insert(0);
        slots.insert(1);
        let future = FutureUse { slots, hints: vec![(0, written.clone()), (1, read.clone())] };
        let built = built(&[B(0, 1, 0)], |_| BitSet::default(), false);
        let steps = block_steps(&built, WINDOW, future, true);
        let plan = plan_trace(&steps, &[None; WINDOW], WINDOW);
        let mut dirty = Slots::default();
        dirty.insert(0);
        assert_eq!(plan.dirty[0], dirty);
        let entry = plan.windows[0];
        assert_eq!(entry[written.register.get().expect("a hinted register")], Some(0));
        assert_eq!(entry[read.register.get().expect("a hinted register")], Some(1));
        execute(&steps, &plan, WINDOW);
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

    /// Run the parallel move filling `wants` from `holding` on a machine whose every half holds a
    /// value of its own, and check each destination gets its value. Returns how many moves went
    /// through `SCRATCH` and how many moves and loads there were.
    fn check_parallel_move(wants: &[(Loc, Wanted)], holding: &[(Loc, u32)]) -> (usize, usize) {
        let mut emits = SmallVec::new();
        parallel_move(wants, holding, &mut emits);
        let mut machine = Machine::default();
        for &(loc, value) in holding {
            *machine.half(loc) = Some(1000 + value as u64);
        }
        for emit in &emits {
            machine.exec(*emit, None, &[]);
        }
        for &(dst, wanted) in wants {
            let value = match wanted {
                Wanted::Held(value) => 1000 + value as u64,
                Wanted::Memory(slot) => slot as u64,
            };
            assert_eq!(*machine.half(dst), Some(value), "{dst} of {wants:?} from {holding:?}: {emits:?}");
        }
        let scratch = emits.iter().filter(|e| matches!(e, Emit::Move { dst: Loc { reg: SCRATCH, .. }, .. })).count();
        (scratch, emits.len())
    }

    /// A cycle with no other destination of its values to copy one aside into goes through
    /// `SCRATCH`, in either half of the registers, and across halves, unboxing one value while
    /// boxing the other.
    #[test]
    fn parallel_move_cycle() {
        let w = |reg| Loc { reg, unboxed: false };
        let x = |reg| Loc { reg, unboxed: true };
        let cases: [(&[(Loc, Wanted)], &[(Loc, u32)]); 3] = [
            (&[(w(0), Wanted::Held(1)), (w(1), Wanted::Held(0)), (w(2), Wanted::Memory(7))], &[(w(0), 0), (w(1), 1)]),
            (&[(x(0), Wanted::Held(1)), (x(1), Wanted::Held(0))], &[(x(0), 0), (x(1), 1)]),
            (&[(x(0), Wanted::Held(1)), (w(1), Wanted::Held(0))], &[(x(0), 0), (w(1), 1)]),
        ];
        for (wants, holding) in cases {
            assert_eq!(check_parallel_move(wants, holding).0, 1, "{wants:?}");
        }
    }

    /// A value held twice is a source wherever it is, and a value wanted twice is moved once and
    /// then copied: a cycle breaks through another destination of its value, not `SCRATCH`.
    #[test]
    fn parallel_move_aliases() {
        let w = |reg| Loc { reg, unboxed: false };
        // Value 0 in w0 and w1: w0 takes value 1 with w1 still holding value 0.
        assert_eq!(check_parallel_move(&[(w(0), Wanted::Held(1)), (w(2), Wanted::Held(0))], &[(w(0), 0), (w(1), 0), (w(2), 1)]), (0, 2));
        // A swap whose value 0 is also wanted in w3: w3 takes it first, breaking the cycle.
        assert_eq!(check_parallel_move(&[(w(0), Wanted::Held(1)), (w(1), Wanted::Held(0)), (w(3), Wanted::Held(0))], &[(w(0), 0), (w(1), 1)]), (0, 3));
        // One load, then copies.
        assert_eq!(check_parallel_move(&[(w(0), Wanted::Memory(4)), (w(1), Wanted::Memory(4)), (w(2), Wanted::Memory(4))], &[]), (0, 3));
    }
}
