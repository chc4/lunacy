//! Register allocation for window ops in the JIT: which window register caches
//! which stack slot. Placements are planned over a compiled region, trace by
//! trace, then code is generated doing what they say. See Note [Register window] and Note [Window
//! allocation].

use smallvec::SmallVec;

use crate::bitset::BitSet;
use crate::emitted::Emitted;
use crate::trace::Slots;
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
// the target doesn't carry dirty and that are live into it are stored, then
// its registers are filled as one parallel move. A block's entry window has
// dirty the slots planned dirty and those the first jump to it that is
// compiled brings dirty, except a loop header's, which has dirty exactly the
// slots the loop writes, as its back edge
// brings them: the back edge doesn't store them every iteration, and the jump
// into the loop stores the rest once, rather than the body whenever it drops
// them.
// The entry stub, for a block entered from the interpreter, loads its window
// from the stack.

// Note [Parallel moves]
// ~~~~~~~~~~~~~~~~~~~~~
// A parallel move fills distinct destination registers all at once, each with a
// value: one that registers hold, or a slot's stack home. A value may be held
// by several registers and wanted by several destinations. The destinations
// wanting one value are a class, and one of them is its representative: one
// already holding the value if there is one.
//
// The representatives are filled first, each from any location still holding
// its value, preferring one in the form it wants. One waits while it holds the
// last copy of a value whose own representative isn't filled yet. When every
// one waits, what is left is cycles (Rideau, Serpette & Leroy, "Tilting at
// windmills with Coq"; https://compiler.club/parallel-moves/), and one is broken
// by copying such a last copy aside: into another destination of its own value,
// which wants it anyway, or failing one into `SCRATCH`. Loads read no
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
// A trace's head, and a block entered from outside a loop it is in, has each
// value of its entry window in the form its next read in the trace wants: the
// edge into the block converts it once, rather than the code it enters each
// time that runs. So a loop's header has the doubles the loop computes unboxed,
// as its back edge brings them. A block continuing its trace otherwise keeps
// each value in the form the jump into it has.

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
    /// A block's entry window: `regs`, those of `unboxed` unboxed, each register also naming the
    /// slots `equal` says hold its slot's value. `from` is the window of the first jump to the
    /// block. A slot is dirty if it is dirty in `from` or planned dirty in `dirty`. A clean value
    /// marked dirty is only stored again, so any slot can be.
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

    /// Leave the window's current contents for a block expecting `to`, with `live` the slots live
    /// into it: store the dirty values `to` doesn't carry dirty that are live, then fill its
    /// registers (see Note [Window allocation]). The window itself is unchanged, for the paths that don't take
    /// this edge.
    pub fn transfer(&self, to: &Cache, live: &Slots) -> SmallVec<[Emit; 16]> {
        let now = &self.cache;
        let mut emits: SmallVec<[Emit; 16]> = now
            .dirty
            .iter()
            .filter(|&&slot| !to.dirty.contains(&slot) && live.contains(slot))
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
// Outside a trivial trace (below), a block's entry window names only slots
// live into the block, by the region's liveness, as the thesis's
// pseudo-definition at its top. Every edge into the block delivers its entry
// window, so a value the block never uses would be loaded for nothing. A dirty
// value left out is dead, and no edge into the block stores it.
//
// One window is planned along the whole trace. A block continuing the trace
// is entered with the window of the jump into it as it is, so that jump needs
// no code. Its entry window also leaves out clean values of no further worth and a value's copies
// in other registers. A slot naming a value with another slot takes a
// register of its own unless the block's context knows the two equal. The
// code after that jump in the block before is another path, which plans from
// the same window and doesn't reach the block.
// The trace's head starts from a hint, as the thesis's inter-trace hints: the
// window an edge from a trace planned earlier leaves into it, or the window of
// a thunk linked into the region's entry. Its entry window is the hint less
// the values of no further worth.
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

/// A step of a trace's blocks as [`plan_trace`] sees their residuals.
pub enum Step<'a> {
    /// A block's start, with its `Rise` if the edge into it enters more frequent code, the classes
    /// of its slots' values, and the slots live into it. A block after the trace's head continues
    /// from its `Continue`.
    Start { rise: Option<Rise>, equal: Equal, live: Slots },
    /// The jump into the trace's next block. Steps after it in its block are another path, which
    /// the next block isn't entered from.
    Continue,
    /// A window op, and the `SKIP`s it can run at.
    Op(Framed<'a>, SmallVec<[usize; WINDOW]>),
    /// An inline guard testing `slot` in its register, if the window has one.
    Read(usize),
    /// A residual that flushes the window.
    Flush,
    /// Slots whose dirty values are stored, kept in their registers: an op's memory may be their
    /// stack homes. See Note [Window memory].
    Store(Slots),
    /// Slots whose values die, which the window drops without storing them: an inlined callee's
    /// frame past its arguments, its caller's dead temporaries, which it nils. See Note [Inlined
    /// calls].
    Kill(Slots),
    /// A jump to the block starting at step `start`, earlier in the trace:
    /// an edge into it, reading its entry window.
    Back(usize),
    /// An edge leaving the trace into a block `reads` are live into, or that
    /// is entered with them: the trace's own continuation if `hot`, else a
    /// side exit (with none, into a block that never ran).
    Exit { hot: bool, reads: Slots },
    /// A thunk the trace may leave through, storing the window: the code it lays out may read
    /// any slot.
    Leave,
}

/// An edge into more frequent code than it leaves: the slots the more frequent code reads, and
/// those it writes. See Note [Trace allocation].
pub struct Rise {
    pub reads: Slots,
    pub writes: Slots,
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
    pub dirty: Vec<Slots>,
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
    fn new(steps: &[Step]) -> Ahead {
        let mut ahead = Ahead { events: vec![Vec::new(); 256], forms: vec![Vec::new(); 256], leaves: vec![Vec::new(); 256], flushes: Vec::new(), backs: Vec::new(), blind: Vec::new() };
        for (step, s) in steps.iter().enumerate() {
            match s {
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
                Step::Back(start) => ahead.backs.push((step, *start)),
                Step::Start { .. } | Step::Continue => {}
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
    let mut ahead = Ahead::new(steps);
    let trivial = steps.iter().all(|s| matches!(s, Step::Start { .. } | Step::Continue | Step::Back(_) | Step::Exit { .. } | Step::Leave));
    let mut plan = TracePlan {
        windows: vec![[None; WINDOW]; steps.len()],
        skips: vec![0; steps.len()],
        unboxed: vec![BitSet::default(); steps.len()],
        dirty: vec![Slots::default(); steps.len()],
        exits: vec![None; steps.len()],
        trivial,
    };
    let mut alloc = WindowAlloc { width, cache: hint.clone() };
    // The window at the jump into the trace's next block.
    let mut continued: Option<Cache> = None;
    for (step, s) in steps.iter().enumerate() {
        match s {
            Step::Continue => continued = Some(alloc.cache().clone()),
            Step::Start { rise, equal, live } => {
                let head = step == 0;
                let arrives = if head { hint.clone() } else { continued.take().expect("a block after a trace's head starts from the jump into it") };
                let now = &arrives;
                let worth = |slot: usize| ahead.worth(slot, step, now.dirty.contains(&slot));
                let mut regs = [None; WINDOW];
                let mut dirty = Slots::default();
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
                let place = |regs: &mut Placement, dirty: &mut Slots, names: &[(usize, usize)]| {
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
                        let brought = now.slots().map(|(_, slot)| slot).filter(|&slot| reads.contains(slot) && live.contains(slot));
                        let fresh = reads.iter().filter(|&slot| live.contains(slot) && now.position(slot).is_none() && ahead.pays(slot, step, false).is_some());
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
                        place(&mut regs, &mut Slots::default(), &names);
                        for &(_, slot) in &values {
                            if now.position(slot).is_none() && !implied(&regs, slot) {
                                put(&mut regs, slot, None);
                            }
                        }
                        for slot in writes.iter().filter(|&slot| regs.contains(&Some(slot)) || implied(&regs, slot)).collect::<SmallVec<[usize; 16]>>() {
                            dirty.insert(slot);
                        }
                    }
                    None if head => {
                        // The slots worth most get registers first.
                        let mut worths: SmallVec<[((bool, usize), (usize, usize)); 16]> = now.slots().filter(|&(_, slot)| live.contains(slot)).filter_map(|name| Some((worth(name.1)?, name))).collect();
                        worths.sort_unstable();
                        let names: SmallVec<[(usize, usize); 16]> = worths.into_iter().map(|(_, name)| name).collect();
                        place(&mut regs, &mut dirty, &names);
                    }
                    None => {
                        // See Note [Trace allocation].
                        let mut worths: SmallVec<[(Option<(bool, usize)>, (usize, usize)); 16]> = now.slots().map(|name| (worth(name.1), name)).filter(|&(worth, (_, slot))| live.contains(slot) && (worth.is_some() || now.dirty.contains(&slot))).collect();
                        worths.sort_unstable_by_key(|&(worth, name)| (worth.is_none(), worth, name));
                        let names: SmallVec<[(usize, usize); 16]> = worths.into_iter().map(|(_, name)| name).collect();
                        place(&mut regs, &mut dirty, &names);
                    }
                }
                // A trivial trace keeps the hint's forms. See Note [Unboxed doubles].
                let continues = !head && rise.is_none();
                let mut unboxed = BitSet::default();
                for (reg, &slot) in regs.iter().enumerate() {
                    let Some(slot) = slot else { continue };
                    let has = if now.has(reg, slot) { now.unboxed.contains(reg) } else { now.source(slot, false).is_some_and(|src| src.unboxed) };
                    let form = if trivial || continues { has } else { ahead.next_form(slot, step).unwrap_or(has) };
                    unboxed.set(reg, form);
                }
                let entry = Cache::entry(regs, &unboxed, &Cache::default(), &dirty, equal);
                #[cfg(feature = "tracing")]
                crate::tracing::instant("alloc", "start", &[
                    ("trace", trace.into()),
                    ("step", step.into()),
                    ("rise", usize::from(rise.is_some()).into()),
                    ("arrives", format!("{now}").as_str().into()),
                    ("worth", worths(&ahead, now, step).as_str().into()),
                    ("entry", format!("{entry}").as_str().into()),
                ]);
                alloc = WindowAlloc { width, cache: entry };
                ahead.entered(step, &regs, &unboxed);
                plan.windows[step] = regs;
                plan.unboxed[step] = unboxed;
                plan.dirty[step] = dirty;
            }
            Step::Op(op, usable) if let Some(store) = renames(&alloc, op) => {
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
                        let (want, skip) = place(&alloc, &ahead, step, op, usable);
                        (want, skip, op.run(skip))
                    }
                    Op::Emitted(_) => {
                        let (want, out) = place_free(&alloc, &ahead, step, op);
                        (want, out, op.placed(&want, out))
                    }
                };
                #[cfg(feature = "tracing")]
                let (before, worth) = (format!("{}", alloc.cache()), worths(&ahead, alloc.cache(), step));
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
            Step::Flush => {
                #[cfg(feature = "tracing")]
                crate::tracing::instant("alloc", "flush", &[("trace", trace.into()), ("step", step.into()), ("window", format!("{}", alloc.cache()).as_str().into())]);
                alloc.flush();
            }
            Step::Store(slots) => {
                alloc.clean(slots);
            }
            Step::Kill(slots) => alloc.forget(slots),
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

/// Whether the op is a `Move` done as a rename, and if so whether its source is stored first. A
/// move is a rename when a register holds its source.
fn renames(alloc: &WindowAlloc, op: &Framed) -> Option<bool> {
    if !is_move(op.op) {
        return None;
    }
    let (src, dst) = (op.slots()[0], op.slots()[1]);
    alloc.cache().position(src)?;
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
    // A kept value only in the run moves out, to an empty register or one whose value another
    // register keeps if there is one, else over a clean value, else over a dirty one, which is
    // stored.
    let cost = |reg: usize, want: &Placement| match now.regs[reg] {
        None => 0,
        Some(_) if now.copied(reg, |other| !run.contains(&other) && want[other].is_none_or(|slot| now.value(slot) == now.regs[other])) => 0,
        Some(value) => 1 + usize::from(now.named(value).any(|slot| now.dirty.contains(&slot))),
    };
    for &(_, slot) in kept.iter().filter(|&&(_, slot)| outside(slot, &run).is_none()) {
        let reg = (0..width)
            .filter(|&reg| !run.contains(&reg) && want[reg].is_none())
            .min_by_key(|&reg| (cost(reg, &want), reg))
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
    // The cheapest register to take: an empty one or one whose value another register keeps, then
    // one holding a worthless value, then the least valuable. A clean value goes before a dirty one
    // worth as much.
    let free = |want: &Placement, taken: &[usize]| {
        (0..width)
            .filter(|reg| want[*reg].is_none() && !taken.contains(reg))
            .min_by_key(|&reg| match now.regs[reg] {
                None => (0, (false, 0), false),
                Some(value) if now.named(value).any(|slot| slots.contains(&slot)) => (3, (false, 0), false),
                Some(_) if now.copied(reg, |other| want[other].map_or(!taken.contains(&other), |slot| now.value(slot) == now.regs[other])) => (0, (false, 0), false),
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

    /// A block's start, every slot live into it.
    fn start<'a>(rise: Option<Rise>, equal: Equal) -> Step<'a> {
        Step::Start { rise, equal, live: Slots::every() }
    }

    /// What is live into the block starting at step `at` of `steps`, as a trace's liveness may
    /// have it: every slot but those its ops overwrite before anything else after the start uses
    /// them.
    fn live_from(steps: &[Step], at: usize) -> Slots {
        let (mut live, mut used) = (Slots::every(), Slots::default());
        for step in &steps[at + 1..] {
            let Step::Op(op, _) = step else { break };
            let operands = || op.slots().iter().zip(op.op.accesses());
            operands().filter(|(_, access)| access.reads()).for_each(|(&slot, _)| used.insert(slot));
            for (&slot, _) in operands().filter(|(_, access)| access.writes()) {
                if !used.contains(slot) {
                    live.remove(slot);
                }
                used.insert(slot);
            }
        }
        live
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
        let steps: Vec<Step> = std::iter::once(start(None, Equal::default())).chain(built.iter().map(|b| Step::Op(b.framed(), usable(b)))).collect();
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
    /// through a transfer from the window at the jump into it, each jump back's transfer
    /// into its target's checked, and each exit's stores. The trace starts
    /// from a window with dirty slots, and each exit is also followed through
    /// a trivial trace, to its thunk's exit and to a block the thunk is linked
    /// into. Every op reads current values, no write is lost, and the stack
    /// ends current. The steps after a jump into the next block run as
    /// another path, and the jump into a block continuing its trace loads and
    /// converts nothing.
    #[test]
    fn random_traces() {
        let mut rng = Rng(0x2545f4914f6cdd1d);
        for _ in 0..3000 {
            let width = 5 + rng.below(WINDOW - 4);
            let mut ops = Vec::new();
            let mut kinds = Vec::new();
            let mut starts = vec![0];
            for _ in 0..1 + rng.below(24) {
                let k = rng.below(16);
                let mut slot = || rng.below(6);
                match k {
                    0 | 4 => {
                        // The jump into the block, anywhere after the last block's start.
                        let last = *starts.last().unwrap();
                        kinds.insert(last + rng.below(kinds.len() - last + 1), (8, 0));
                        starts.push(kinds.len() + 1);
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
            let mut steps: Vec<Step> = std::iter::once(start(None, Equal::default()))
                .chain(kinds.iter().map(|&(kind, arg)| match kind {
                    0 => {
                        let b = next_op.next().unwrap();
                        Step::Op(b.framed(), usable(b))
                    }
                    1 => start(None, Equal::default()),
                    2 => Step::Flush,
                    3 => Step::Exit { hot: rng.below(2) == 0, reads: some_slots(&mut rng) },
                    4 => Step::Read(arg),
                    5 => start(Some(Rise { reads: some_slots(&mut rng), writes: some_slots(&mut rng) }), Equal::default()),
                    7 => Step::Leave,
                    8 => Step::Continue,
                    _ => Step::Back(arg),
                }))
                .collect();
            let lives: Vec<(usize, Slots)> = (0..steps.len()).filter(|&at| matches!(steps[at], Step::Start { .. })).map(|at| (at, live_from(&steps, at))).collect();
            for (at, slots) in lives {
                let Step::Start { live, .. } = &mut steps[at] else { unreachable!() };
                *live = slots;
            }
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
                let mut alloc = WindowAlloc { width, cache: hint };
                let mut entries = HashMap::new();
                // The window and the machine at the jump into the next block.
                let mut continued = None;
                for (step, s) in steps.iter().enumerate() {
                    match s {
                        Step::Continue => continued = Some((alloc.cache().clone(), machine.clone())),
                        Step::Start { rise, equal, live } => {
                            if step > 0 {
                                let (cache, jumped) = continued.take().expect("a block entered through a jump");
                                alloc = WindowAlloc { width, cache };
                                machine = jumped;
                            }
                            let from = if rise.is_some() { Cache::default() } else { alloc.cache().clone() };
                            let entry = Cache::entry(plan.windows[step], &plan.unboxed[step], &from, &plan.dirty[step], equal);
                            let transfer = alloc.transfer(&entry, live);
                            // A block continuing its trace is entered with the window as the jump
                            // has it, its values neither loaded nor converted.
                            if step > 0 && rise.is_none() {
                                let reshapes = |emit: &Emit| matches!(emit, Emit::Load { .. }) || matches!(emit, Emit::Move { dst, src } if dst.unboxed != src.unboxed);
                                assert!(!transfer.iter().any(reshapes), "the jump into step {step} reshapes the window: {transfer:?}");
                            }
                            for emit in transfer {
                                machine.exec(emit, None, &[]);
                            }
                            entries.insert(step, (entry.clone(), *live));
                            alloc = WindowAlloc { width, cache: entry };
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
                            let (entry, live) = &entries[start];
                            let mut taken = machine.clone();
                            for emit in alloc.transfer(entry, live) {
                                taken.exec(emit, None, &[]);
                            }
                            taken.check(entry, &format!("back edge at step {step} of {ops:?}"));
                            for (&slot, &version) in taken.current.iter().filter(|&(&slot, _)| !entry.dirty.contains(&slot) && live.contains(slot)) {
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
                            let trivial = plan_trace(&[start(None, Equal::default())], width, plan.exits[step].as_ref().unwrap(), 0);
                            let entry = Cache::entry(trivial.windows[0], &trivial.unboxed[0], alloc.cache(), &trivial.dirty[0], &[]);
                            let mut linked = machine.clone();
                            for emit in alloc.transfer(&entry, &Slots::every()) {
                                linked.exec(emit, None, &[]);
                            }
                            let thunk = WindowAlloc { width, cache: entry };
                            let mut exited = linked.clone();
                            for emit in thunk.stores() {
                                exited.exec(emit, None, &[]);
                            }
                            for (&slot, &version) in &exited.current {
                                assert_eq!(Machine::version(&exited.memory, slot), version, "slot {slot} stale at the thunk after step {step} of {ops:?}");
                            }
                            let target = some_window(&mut rng);
                            for emit in thunk.transfer(&target, &Slots::every()) {
                                linked.exec(emit, None, &[]);
                            }
                            linked.check(&target, &format!("link after step {step} of {ops:?}"));
                            for (&slot, &version) in linked.current.iter().filter(|(slot, _)| !target.dirty.contains(slot)) {
                                assert_eq!(Machine::version(&linked.memory, slot), version, "slot {slot} lost by the link after step {step} of {ops:?} into {target:?}");
                            }
                        }
                        Step::Read(_) => {}
                        Step::Kill(_) => unreachable!("a test trace kills no slot"),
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
                let emits = WindowAlloc::entering(from.clone()).transfer(to, &Slots::every());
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
        let rise = || Some(Rise { reads: Slots::default(), writes: Slots::default() });
        for steps in [vec![start(None, Equal::default())], vec![start(rise(), Equal::default())], vec![start(None, Equal::default()), Step::Exit { hot: true, reads: Slots::default() }]] {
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
            start(None, Equal::default()),
            Step::Op(Framed::new(&get, 0), all()),
            Step::Op(Framed::new(&mov, 0), all()),
            Step::Continue,
            start(None, equal.clone()),
            Step::Op(Framed::new(&bin, 0), all()),
        ];
        let plan = plan_trace(&steps, WINDOW, &Cache::default(), 0);
        assert!(plan.skips[2] >= RENAME, "the move is a rename");
        assert_eq!(plan.windows[4].iter().flatten().filter(|&&slot| slot == 1 || slot == 2).count(), 1, "one register for both slots");
        let entry = Cache::entry(plan.windows[4], &plan.unboxed[4], &Cache::default(), &plan.dirty[4], &equal);
        let reg = entry.position(1).expect("slot 1 in a register");
        assert_eq!(entry.position(2), Some(reg), "slot 2 named in slot 1's register");
    }

    /// A block continuing its trace is entered with the window the jump into it has, dirty values
    /// and forms as they are, whatever its block runs after that jump. The jump needs no code.
    #[test]
    fn a_continuing_block_keeps_the_window_of_its_jump() {
        let ops = [TestOp::Get(0, 1), TestOp::Bin(1, 1, 2), TestOp::Bin(3, 3, 4), TestOp::Get(0, 1)];
        let w = windows(&ops, |i| if i == 1 || i == 2 { (0..3).collect() } else { BitSet::default() });
        let op = |i: usize| Step::Op(Framed::new(&*w[i], 0), (0..WINDOW).collect());
        let mut reads = Slots::default();
        reads.insert(1);
        reads.insert(2);
        let steps = [
            start(None, Equal::default()),
            op(0),
            op(1),
            Step::Continue,
            // The block's other path, which the next block isn't entered from.
            op(2),
            Step::Flush,
            start(None, Equal::default()),
            op(3),
            Step::Exit { hot: true, reads },
        ];
        let plan = plan_trace(&steps, WINDOW, &Cache::default(), 0);
        let (mut alloc, mut machine) = (WindowAlloc::default(), Machine::default());
        for step in [1, 2] {
            planned(&mut alloc, &mut machine, &plan, step, &Framed::new(&*w[step - 1], 0));
        }
        let jumped = alloc.cache().clone();
        let entry = Cache::entry(plan.windows[6], &plan.unboxed[6], &jumped, &plan.dirty[6], &[]);
        assert!(alloc.transfer(&entry, &Slots::every()).is_empty(), "no code on the jump from {jumped} into {entry}");
        for (reg, slot) in jumped.slots() {
            assert!(entry.has(reg, slot) && entry.loc(reg) == jumped.loc(reg), "slot {slot} kept in {} by {entry}", jumped.loc(reg));
        }
        assert_eq!(entry.dirty, jumped.dirty, "dirty slots of {entry}");
        machine.check(&entry, "the entry window");
    }

    /// A block's entry window names only slots live into it. A dirty value dead there, which the
    /// block overwrites before anything uses it, is left out with no store.
    #[test]
    fn a_dead_dirty_value_is_dropped_unstored() {
        let ops = [TestOp::Get(0, 1), TestOp::Get(0, 2), TestOp::Get(1, 2)];
        let w = windows(&ops, |_| BitSet::default());
        let op = |i: usize| Step::Op(Framed::new(&*w[i], 0), (0..WINDOW).collect());
        let mut steps = vec![start(None, Equal::default()), op(0), op(1), Step::Continue, start(None, Equal::default()), op(2), Step::Flush];
        let live = live_from(&steps, 4);
        assert!(!live.contains(2) && live.contains(1), "slot 2 dead into the block");
        steps[4] = Step::Start { rise: None, equal: Equal::default(), live };
        let plan = plan_trace(&steps, WINDOW, &Cache::default(), 0);
        let (mut alloc, mut machine) = (WindowAlloc::default(), Machine::default());
        for step in [1, 2] {
            planned(&mut alloc, &mut machine, &plan, step, &Framed::new(&*w[step - 1], 0));
        }
        let entry = Cache::entry(plan.windows[4], &plan.unboxed[4], &Cache::default(), &plan.dirty[4], &[]);
        assert!(entry.position(2).is_none() && entry.position(1).is_some(), "the entry window {entry}");
        let transfer = alloc.transfer(&entry, &live);
        assert!(transfer.is_empty(), "the jump stores nothing: {transfer:?}");
        let mut alloc = WindowAlloc::entering(entry);
        planned(&mut alloc, &mut machine, &plan, 5, &Framed::new(&*w[2], 0));
        finish(alloc, machine, &ops);
    }

    /// A value moving out of an op's run takes a register holding a copy of a value another
    /// register keeps, dirty or not, before one holding a value no other register has.
    #[test]
    fn a_copy_is_given_up_first() {
        let w = windows(&[TestOp::Out(4)], |_| BitSet::default());
        let mut reads = Slots::default();
        reads.insert(5);
        reads.insert(1);
        let steps = [start(None, Equal::default()), Step::Op(Framed::new(&*w[0], 0), [0].into_iter().collect()), Step::Exit { hot: true, reads }];
        let mut cache = Cache::default();
        cache.set(0, Some(5), false);
        cache.set(1, Some(1), false);
        cache.set(2, Some(1), false);
        cache.dirty.push(1);
        cache.set(3, Some(3), false);
        let alloc = WindowAlloc { width: 4, cache };
        let Step::Op(op, usable) = &steps[1] else { unreachable!() };
        let (want, skip) = place(&alloc, &Ahead::new(&steps), 1, op, usable);
        assert_eq!(skip, 0);
        assert_eq!((want[1], want[2], want[3]), (Some(1), Some(5), None), "slot 5 over the copy of slot 1, not over slot 3");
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

    /// A cycle with no other destination of its values to copy one aside into goes through the
    /// scratch of a half: between general registers, between XMM registers, and between the halves
    /// of two registers, unboxing one into the other while boxing it back.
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
