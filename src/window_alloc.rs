//! Register allocation for window ops in the JIT: which window register caches
//! which stack slot, and the code doing what a plan says. See Note [Register window] and Note
//! [Window allocation].

use smallvec::SmallVec;

use crate::bitset::BitSet;
use crate::emitted::Emitted;
use crate::trace::{At, Number, Slots};
use crate::window::{Access, Window, WINDOW};

// Note [Window allocation]
// ~~~~~~~~~~~~~~~~~~~~~~~~
// A register holds at most one value, and any number of slots may name it. A
// `Move` emits no code: its destination names its source's value. A named slot
// is dirty while its stack home is stale, and is stored from whichever register
// holds its value. The values are a block's value numbers (see Note [Value
// numbering]), and the window's slots name them as the numbering does at each
// residual. Every edge into a block must deliver its entry window, so its
// numbering has the slots its context knows equal name one value at its start.
// A version's context knows two slots equal only if every jump it accepts does.
//
// A plan gives each window op a `SKIP` and a `Placement`, which says which value
// the code wants in each register before the op, and gives each block its entry
// window. Code generation does exactly what the plan
// says. Before each window op, the window is reconciled with its placement
// ([`WindowAlloc::reconcile`]): the dirty values it overwrites that survive
// nowhere else and that the op doesn't rewrite are stored, then its wanted
// registers are filled as one parallel move (see Note [Parallel moves]). The op
// then runs at its `SKIP` ([`WindowAlloc::op`]). Registers a placement doesn't
// care about keep their values.
//
// Any other residual ends a run of window ops and flushes every dirty
// register, except an inline type guard: it tests the register caching its
// slot, and both its edges carry the window on, the failure edge falling
// through to the residual after it (a thunk, which stores the dirty registers
// before it exits, or a jump). A gas exit stores them too, without ending the
// run ([`Cache::stores`]).
//
// Jumps carry the window across block edges. Each block is entered with a
// window planned for it, and any jump to it transfers the window to that one
// ([`Cache::transfer`]): dirty values the target doesn't carry dirty are
// stored, then its registers are filled as one parallel move. A block's entry window has dirty the
// slots its plan has dirty, whichever jump into it is compiled first.
// The entry stub, for a block entered from the interpreter, loads its window
// from the stack.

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

/// For each window register, the value it should hold, if any, by its number in the block's value
/// numbering. See Note [Window allocation].
pub type Placement = [Option<u32>; WINDOW];

/// The class of each window slot's value in a block's context, if the context knows one. Slots of
/// one class hold one value whenever the block is entered. See Note [Window allocation].
pub type Equal = std::rc::Rc<[Option<u32>]>;

/// What the window registers hold at a point in the code. The allocator keeps it to emit only the
/// loads, stores and moves that change it, and a block is entered with the one its jumps bring
/// about. See Note [Window allocation].
#[derive(Debug, Clone, Default)]
pub struct Cache {
    /// The value each register holds, by its number in the value numbering of the block the window
    /// is in.
    regs: [Option<u32>; WINDOW],
    /// The registers holding theirs unboxed, bit `reg` for register `reg`: only
    /// registers holding a value. See Note [Unboxed doubles].
    unboxed: BitSet,
    /// The value each named slot has. Several slots may name one value.
    names: std::collections::BTreeMap<usize, u32>,
    /// Named slots whose stack home is stale, with the value each names.
    dirty: SmallVec<[(usize, u32); WINDOW]>,
    /// Slots the code entered with this window writes before it may read their stack homes, whose
    /// dirty values an edge into it drops. See Note [Window liveness].
    unobserved: Slots,
}

/// Two windows are equal when each register's value has the same names, form and dirty slots.
/// Value numbers don't matter.
impl PartialEq for Cache {
    fn eq(&self, other: &Cache) -> bool {
        let shape = |cache: &Cache| {
            let regs: Vec<Vec<usize>> = (0..WINDOW).map(|reg| {
                let mut names: Vec<usize> = cache.regs[reg].map_or_else(Vec::new, |value| cache.named(value).collect());
                names.sort_unstable();
                names
            }).collect();
            let mut dirty: Vec<usize> = cache.dirty_slots().collect();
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
            let names: Vec<String> = self.named(value).map(|slot| format!("{slot}{}", if self.is_dirty(slot) { "*" } else { "" })).collect();
            write!(f, "{sep}{}=[{}]", self.loc(reg), names.join(","))?;
            sep = " ";
        }
        write!(f, "}}")
    }
}

impl Cache {
    /// A block's entry window: `regs`, those of `unboxed` unboxed, named as the block's values are
    /// at its start, `at`, those of `dirty` dirty, its block observing the stack homes of only the
    /// slots of `observed`. A clean value marked dirty is only stored again, so any slot can be.
    pub fn entry(regs: Placement, unboxed: &BitSet, dirty: &Slots, observed: &Slots, at: At) -> Cache {
        let mut entry = Cache::default();
        entry.hold(&regs, |reg, _| unboxed.contains(reg));
        entry.name(at);
        entry.dirty = entry.names.iter().filter(|&(&slot, _)| dirty.contains(slot)).map(|(&slot, &value)| (slot, value)).collect();
        entry.unobserved = Slots::every().without(observed);
        entry
    }

    /// Leave the window's contents for a block expecting `to`: store the dirty values `to` doesn't
    /// carry dirty and may read the stack homes of, then fill its registers (see Note [Window
    /// allocation]). The window itself is unchanged, for the paths that don't take this edge. The
    /// two are matched by slot, since each has the value numbers of its own block.
    pub fn transfer(&self, to: &Cache) -> SmallVec<[Emit; 16]> {
        let stored = |slot: usize| !to.is_dirty(slot) && !to.unobserved.contains(slot);
        let mut emits: SmallVec<[Emit; 16]> = self.dirty_slots().filter(|&slot| stored(slot)).map(|slot| self.store(slot)).collect();
        let mut wants: SmallVec<[(Loc, Wanted); WINDOW]> = SmallVec::new();
        for reg in 0..WINDOW {
            let Some(value) = to.regs[reg] else { continue };
            // The names of a target register's value hold one value, so any of them is its source.
            // A slot no register names is current on the stack.
            let names = || to.named(value);
            let held = names().find(|&slot| self.has(reg, slot)).or_else(|| names().find(|&slot| self.value(slot).is_some())).map(|slot| self.wanted(slot));
            wants.push((to.loc(reg), held.unwrap_or_else(|| Wanted::Memory(names().next().expect("a held value has a name")))));
        }
        parallel_move(&wants, &self.holding(), &mut emits);
        emits
    }

    /// Its dirty slots.
    pub fn dirty(&self) -> Slots {
        let mut slots = Slots::default();
        for slot in self.dirty_slots() {
            slots.insert(slot);
        }
        slots
    }

    /// The stores that bring every dirty slot's stack home up to date, for a path leaving the
    /// window (the cache itself is kept for the other paths).
    pub fn stores(&self) -> SmallVec<[Emit; WINDOW]> {
        self.dirty_slots().map(|slot| self.store(slot)).collect()
    }

    /// Each register half holding a value, with the value.
    fn holding(&self) -> SmallVec<[(Loc, u32); WINDOW]> {
        (0..WINDOW).filter_map(|reg| Some((self.loc(reg), self.regs[reg]?))).collect()
    }

    /// What a destination wanting `slot`'s current value is filled with.
    fn wanted(&self, slot: usize) -> Wanted {
        self.value(slot).map_or(Wanted::Memory(slot), Wanted::Held)
    }

    /// A slot naming the value `reg` holds, if no slot naming it is dirty.
    pub fn clean_slot(&self, reg: usize) -> Option<usize> {
        let value = self.regs[reg]?;
        let slot = self.named(value).next()?;
        (!self.dirty.iter().any(|&(_, dirty)| dirty == value)).then_some(slot)
    }

    /// For each register, a slot naming the value it holds.
    pub fn regs(&self) -> [Option<usize>; WINDOW] {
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

    fn is_dirty(&self, slot: usize) -> bool {
        self.dirty.iter().any(|&(s, _)| s == slot)
    }

    fn dirty_slots(&self) -> impl Iterator<Item = usize> + '_ {
        self.dirty.iter().map(|&(slot, _)| slot)
    }

    fn position(&self, slot: usize) -> Option<usize> {
        let value = self.value(slot)?;
        self.regs.iter().position(|&v| v == Some(value))
    }

    /// A register holding `value`, preferring one in the form `unboxed` asks for.
    fn source(&self, value: u32, unboxed: bool) -> Option<Loc> {
        let regs = || (0..WINDOW).filter(move |&reg| self.regs[reg] == Some(value));
        regs().find(|&reg| self.unboxed.contains(reg) == unboxed).or_else(|| regs().next()).map(|reg| self.loc(reg))
    }

    /// The store bringing dirty `slot`'s stack home up to date.
    fn store(&self, slot: usize) -> Emit {
        let reg = self.position(slot).expect("dirty slot in a register");
        Emit::Store { slot, reg, unboxed: self.unboxed.contains(reg) }
    }

    /// Make each register `want` gives a value hold it, all at once, in the form `form` gives.
    fn hold(&mut self, want: &Placement, form: impl Fn(usize, u32) -> bool) {
        for reg in 0..WINDOW {
            if let Some(value) = want[reg] {
                self.regs[reg] = Some(value);
                self.unboxed.set(reg, form(reg, value));
            }
        }
    }

    /// `reg` holds `value`, the one an op writes to `slot`, which becomes dirty.
    fn write(&mut self, reg: usize, slot: usize, value: u32, unboxed: bool) {
        self.regs[reg] = Some(value);
        self.unboxed.set(reg, unboxed);
        self.dirty.retain(|&mut (s, _)| s != slot);
        self.dirty.push((slot, value));
    }

    /// Name the values the registers hold as the block's value numbering does at `at`, and empty
    /// the registers whose value no slot names there. Every dirty slot must still name its value.
    fn name(&mut self, at: At) {
        let regs = self.regs;
        self.names = at.values().filter(|(_, value)| regs.contains(&Some(*value))).collect();
        self.prune();
        for &(slot, value) in &self.dirty {
            assert_eq!(self.value(slot), Some(value), "dirty slot {slot} renamed without a store");
        }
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
    emits: SmallVec<[Emit; 16]>,
    after: Cache,
}

/// Allocates the window registers of a block's run of window residuals. See Note [Window
/// allocation].
#[derive(Debug)]
pub struct WindowAlloc<'a> {
    cache: Cache,
    /// The block's value numbers.
    numbers: &'a [Number],
    /// The index of each of the block's residuals' first event, then its event count.
    firsts: &'a [usize],
    /// The residual the window is at.
    off: usize,
}

impl<'a> WindowAlloc<'a> {
    /// Start a block numbered by `numbers`, its residuals' events starting at `firsts`, entered with
    /// its window holding `cache`.
    pub fn entering(cache: Cache, numbers: &'a [Number], firsts: &'a [usize]) -> Self {
        WindowAlloc { cache, numbers, firsts, off: 0 }
    }

    /// What the window holds now.
    pub fn cache(&self) -> &Cache {
        &self.cache
    }

    /// Go on to the residual at `off`, the window named as the block's values are before it.
    pub fn at(&mut self, off: usize) {
        self.off = off;
        self.cache.name(self.before());
    }

    /// The block's values before the current residual's events.
    fn before(&self) -> At<'a> {
        At { numbers: self.numbers, event: self.firsts[self.off] }
    }

    /// The block's values after the current residual's events.
    fn after(&self) -> At<'a> {
        At { numbers: self.numbers, event: self.firsts[self.off + 1] }
    }

    /// Whether no register holds a value.
    pub fn is_empty(&self) -> bool {
        self.cache.regs.iter().all(Option::is_none)
    }

    /// The next op of the run: bring its inputs into its run at `skip`, and run it.
    pub fn op(&mut self, op: &Framed, skip: usize) -> SmallVec<[Emit; 16]> {
        let plan = self.plan(op.slots(), op.op.accesses(), &op.op.doubles(), &op.run(skip), Some(skip));
        self.cache = plan.after;
        plan.emits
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

    /// Before `op` runs with its operands in `regs`, make each register `want` gives a value hold
    /// it. Other registers keep theirs. A dirty value about to be lost is stored first, unless `op`
    /// rewrites its slot. See Note [Window allocation].
    pub fn reconcile(&mut self, want: &Placement, framed: &Framed, regs: &[usize]) -> SmallVec<[Emit; 16]> {
        let op = framed.op;
        let rewritten = |slot: usize| framed.slots().iter().zip(op.accesses()).any(|(&s, &a)| s == slot && a.writes());
        let before = self.before();
        let now = &self.cache;
        // Each wanted value in the form its op reads it in, if in one of its operands' registers,
        // else in the one it has.
        let form = |reg: usize, value: u32| match regs.iter().zip(op.accesses()).position(|(&r, a)| r == reg && a.reads()) {
            Some(i) => op.doubles().contains(i),
            None if now.regs[reg] == Some(value) => now.unboxed.contains(reg),
            None => now.source(value, false).is_some_and(|src| src.unboxed),
        };
        let mut after = now.clone();
        after.hold(want, form);
        let lost = |value: u32| !after.regs.contains(&Some(value));
        let mut emits: SmallVec<[Emit; 16]> = now.dirty.iter().filter(|&&(slot, value)| lost(value) && !rewritten(slot)).map(|&(slot, _)| now.store(slot)).collect();
        // A wanted value no register holds is current in the stack home of every slot naming it.
        let wants: SmallVec<[(Loc, Wanted); WINDOW]> = want
            .iter()
            .enumerate()
            .filter_map(|(reg, &value)| {
                let value = value?;
                let wanted = if now.regs.contains(&Some(value)) { Wanted::Held(value) } else { Wanted::Memory(before.named(value).next().expect("a wanted value a slot names")) };
                Some((after.loc(reg), wanted))
            })
            .collect();
        parallel_move(&wants, &now.holding(), &mut emits);
        // The dirty values leaving the window are stored, or rewritten by the op.
        after.dirty.retain(|&mut (_, value)| !lost(value));
        after.name(before);
        self.cache = after;
        emits
    }

    /// A window op as its plan places it, at `skip` with the window `want` before it: a `Move`
    /// planned as a rename renamed, else run at its `SKIP`, the window reconciled with `want` first.
    pub fn planned(&mut self, op: &Framed, skip: u8, want: &Placement) -> SmallVec<[Emit; 16]> {
        if skip as usize >= RENAME {
            let mut emits = self.reconcile(want, op, &[]);
            emits.extend(self.rename(op.slots()[0], op.slots()[1], skip as usize == RENAME_STORE));
            return emits;
        }
        let mut emits = self.reconcile(want, op, &op.run(skip as usize));
        emits.extend(self.op(op, skip as usize));
        emits
    }

    /// An emitted op as its plan places it, its output in `out` with the window `want` before it:
    /// its operands' registers, and the code bringing its inputs there and running it.
    pub fn planned_emitted(&mut self, op: &Framed, out: u8, want: &Placement) -> (SmallVec<[usize; WINDOW]>, SmallVec<[Emit; 16]>) {
        let regs = self.placed(op, want, out as usize);
        let mut emits = self.reconcile(want, op, &regs);
        emits.extend(self.emitted(op, &regs));
        (regs, emits)
    }

    /// An emitted op's operands' registers, as a plan placed them in `want`, its output in
    /// `out`.
    pub fn placed(&self, op: &Framed, want: &Placement, out: usize) -> SmallVec<[usize; WINDOW]> {
        let before = self.before();
        op.slots().iter().zip(op.op.accesses())
            .map(|(&slot, access)| match access {
                Access::Write => out,
                _ => want.iter().position(|&value| value.is_some() && value == before.value(slot)).expect("an emitted op's input placed"),
            })
            .collect()
    }

    /// A register holding `slot`'s current value, if any.
    pub fn register_of(&self, slot: usize) -> Option<usize> {
        self.cache.position(slot)
    }

    /// The stores that bring every dirty slot's stack home up to date, for a
    /// path leaving the window (the cache itself is kept for the other paths).
    pub fn stores(&self) -> SmallVec<[Emit; WINDOW]> {
        self.cache.stores()
    }

    /// A `Move` from `src` to `dst` done as a rename: `dst` names the value of `src`'s register and
    /// is dirty. The only code is a store of `src`, when `store` asks for one.
    pub fn rename(&mut self, src: usize, dst: usize, store: bool) -> SmallVec<[Emit; 16]> {
        let value = self.cache.value(src).expect("a renamed value in a register");
        let mut emits = SmallVec::new();
        if store && self.cache.is_dirty(src) {
            emits.push(self.cache.store(src));
            self.cache.dirty.retain(|&mut (slot, _)| slot != src);
        }
        if src != dst {
            assert_eq!(self.after().value(dst), Some(value), "a rename of {src} to {dst} the value numbering doesn't join");
            self.cache.dirty.retain(|&mut (slot, _)| slot != dst);
            self.cache.dirty.push((dst, value));
        }
        self.cache.name(self.after());
        emits
    }

    /// Store the dirty values of `slots`, which their registers keep, clean.
    pub fn clean(&mut self, slots: &Slots) -> SmallVec<[Emit; WINDOW]> {
        let stores = self.cache.dirty_slots().filter(|&slot| slots.contains(slot)).map(|slot| self.cache.store(slot)).collect();
        self.cache.dirty.retain(|&mut (slot, _)| !slots.contains(slot));
        stores
    }

    /// Drop `slots` from the window without storing them: their values are dead.
    pub fn forget(&mut self, slots: &Slots) {
        self.cache.names.retain(|&slot, _| !slots.contains(slot));
        self.cache.dirty.retain(|&mut (slot, _)| !slots.contains(slot));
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
        let (before, after_op) = (self.before(), self.after());
        let rewritten = |slot: usize| slots.iter().zip(accesses).any(|(&s, a)| s == slot && a.writes());

        // Its inputs stay in their registers, in the forms it reads them. Each output is the value
        // the block's numbering gives its slot after the op.
        let mut after = now.clone();
        let mut inputs = [None; WINDOW];
        for (i, (&slot, &access)) in slots.iter().zip(accesses).enumerate() {
            if access.reads() {
                inputs[regs[i]] = Some(before.value(slot).expect("an input the value numbering names"));
            }
        }
        after.hold(&inputs, |reg, _| regs.iter().position(|&r| r == reg).is_some_and(|i| doubles.contains(i)));
        for (i, (&slot, &access)) in slots.iter().zip(accesses).enumerate() {
            if access.writes() {
                after.write(regs[i], slot, after_op.value(slot).expect("an output the value numbering names"), doubles.contains(i));
            }
        }

        // A displaced value no other register keeps has its dirty names stored, unless the op
        // rewrites them.
        let mut emits = SmallVec::new();
        for reg in regs.iter().copied().filter(|&reg| now.regs[reg].is_some()) {
            let value = now.regs[reg].unwrap();
            if after.regs.contains(&Some(value)) || now.regs.iter().position(|&v| v == Some(value)) != Some(reg) {
                continue;
            }
            for slot in now.named(value).filter(|&slot| now.is_dirty(slot) && !rewritten(slot)) {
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
                after.dirty.retain(|&mut (s, _)| s != *slot);
            }
        }
        after.name(after_op);
        Plan { emits, after }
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

    /// Its operands' registers at a run of the window at `skip`. See Note [Accumulator].
    pub fn run(&self, skip: usize) -> SmallVec<[usize; WINDOW]> {
        let accumulated = match self.op {
            Op::Window(w) => w.accumulated(),
            Op::Emitted(_) => &[],
        };
        (0..self.slots.len()).map(|i| crate::window::register(accumulated, skip, i)).collect()
    }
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
pub(crate) mod tests {
    use super::*;
    use crate::window::windowed;
    use std::collections::HashMap;

    windowed!(Get, [], [], |owner, state, base| (a, out d) {
        *d = a;
    });

    /// Runs allocator output on symbolic values and checks it. Each op must read its inputs' current
    /// values in the forms it takes, each store must write a slot's current value, and at the end
    /// the stack must hold every slot's current value. A value is an id. A slot never written has
    /// its own, a write makes a new one, and a rename copies its source's.
    #[derive(Debug, Default, Clone)]
    pub(crate) struct Machine {
        pub(crate) memory: HashMap<usize, u64>,
        pub(crate) current: HashMap<usize, u64>,
        regs: [Option<u64>; WINDOW + 1],
        xregs: [Option<u64>; WINDOW + 1],
        next: u64,
    }

    impl Machine {
        pub(crate) fn version(map: &HashMap<usize, u64>, slot: usize) -> u64 {
            map.get(&slot).copied().unwrap_or(slot as u64)
        }
        /// A value no slot has had.
        pub(crate) fn fresh(&mut self) -> u64 {
            self.next += 1;
            1 << 32 | self.next
        }
        pub(crate) fn half(&mut self, loc: Loc) -> &mut Option<u64> {
            if loc.unboxed { &mut self.xregs[loc.reg] } else { &mut self.regs[loc.reg] }
        }
        /// Load the registers with the window `cache` describes, each holding its slots' value.
        pub(crate) fn holding(&mut self, cache: &Cache) {
            for (reg, slot) in cache.regs().iter().enumerate() {
                let value = slot.map(|slot| Self::version(&self.current, slot));
                *self.half(cache.loc(reg)) = value;
            }
        }
        /// Check that each register of `cache` holds the current value of every slot naming it, in its
        /// form.
        pub(crate) fn check(&mut self, cache: &Cache, what: &str) {
            for (reg, slot) in cache.slots() {
                let current = Self::version(&self.current, slot);
                assert_eq!(*self.half(cache.loc(reg)), Some(current), "{what}: slot {slot} in register {reg} of {cache}");
            }
        }
        pub(crate) fn exec(&mut self, emit: Emit, op: Option<Op>, regs: &[usize]) {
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
                    let reg = |i: usize| regs[i];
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
        // Each slot names a value of its own, numbered as the slot.
        let numbers: Vec<Number> = (0..SLOTS).map(|slot| Number { slot, start: 0, last: 0, value: slot as u32 }).collect();
        let at = At { numbers: &numbers, event: 0 };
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
                let dirty: SmallVec<[(usize, u32); WINDOW]> = cached.iter().enumerate().filter(|(i, _)| mask & 1 << i != 0).map(|(_, &slot)| (slot, slot as u32)).collect();
                for unboxed in [BitSet::default(), [0, 1, 2].into_iter().collect(), [1].into_iter().collect()] {
                    let mut cache = Cache::default();
                    cache.hold(&regs.map(|slot| slot.map(|slot| slot as u32)), |reg, _| unboxed.contains(reg));
                    cache.dirty = dirty.clone();
                    cache.name(at);
                    caches.push(cache);
                }
            }
        }
        for from in &caches {
            for to in &caches {
                let mut machine = Machine::default();
                for slot in from.dirty_slots() {
                    let value = machine.fresh();
                    machine.current.insert(slot, value);
                }
                machine.holding(from);
                let emits = from.transfer(to);
                assert!(from != to || emits.is_empty(), "{from:?} to itself: {emits:?}");
                for emit in emits {
                    machine.exec(emit, None, &[]);
                }
                machine.check(to, &format!("{from} to {to}"));
                for slot in (0..SLOTS).filter(|&slot| !to.is_dirty(slot)) {
                    let current = Machine::version(&machine.current, slot);
                    assert_eq!(Machine::version(&machine.memory, slot), current, "{from:?} to {to:?}: slot {slot}");
                }
            }
        }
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
