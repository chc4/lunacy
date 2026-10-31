//! Copy&patch register-window ops. See `docs/jit-register-cache.md`.
//!
//! The mechanism is op-agnostic: any emit site declares its own window op with
//! [`windowed!`], exactly as it would a `define_exec!` closure. That produces:
//!
//! * a struct whose fields are the op's **captures** (its holes' values) plus the
//!   stack slots of its operands, and which implements [`Window`] — a trait
//!   object the specializer stores in `Residual::ExecWindow`, so no processing
//!   site enumerates ops (like `Exec`'s closure);
//! * an `#[inline(always)]` body shared by both tiers (single source of truth);
//! * a `rust-preserve-none` stencil `__stencil::<SKIP>`: the fixed params
//!   `(state, base, tag)` (the ABI the JIT pins in r12/r13/r14; `tag` is
//!   `LBoxed::NUMBER_TAG`, see Note [Pinned tag]) followed by the register
//!   window as **scalar** `LBoxed` params `w0..w7` (r15, rdi, rsi, rdx, rcx, r8, r9, r11; see
//!   `WINDOW`). The body's `owner` is forged (`crate::forge_owner`): the
//!   token is zero-sized, so passing it would only spend a register.
//!   Scalars, not `[LBoxed; N]`, because Rust passes arrays by pointer whatever
//!   the ABI, which would put the window in memory. Operand `i`, in the order
//!   the op declares them, is `w[SKIP + i]` (see Note [Register window]).
//!   The stencil ends in `become` to
//!   the op's own continuation, which the copier slices off so the window falls
//!   through into the next stencil.
//!
//! Captures reach the stencil through `extern_weak` hole statics (`__lunacy_holeN`).
//! Under plain PIE each read is a RIP-relative load from the hole's GOT slot; the
//! copier finds those loads via this executable's own dynamic relocations (goblin)
//! and repoints them at a shared value pool laid after the code. The interpreter
//! tier cannot run the stencil itself (its holes read 0 until patched), so it runs
//! the same body with captures from the struct.
//!
//! Copying a stencil (`stencil_body`) decodes it (yaxpeax-x86). Every exit of a
//! well-formed stencil is its `become`, a tail jump to the op's continuation,
//! which the copy redirects to its end so the next stencil falls through (a
//! final `become` is simply sliced off). Every other
//! RIP-relative reference in the body is reported so it can be re-targeted
//! wherever the body lands: hole loads (repointed at the op's capture values),
//! other continuation references (at the copy's fall-through point), and
//! everything else — calls out of line (e.g. into a table's hash part), GOT slots,
//! rodata — at its original absolute address, which stays in rel32 range because
//! JIT memory is mapped within ±2GiB of the binary. In the JIT these all become
//! dynasm relocations patched at `finalize`; `assemble` does the same by hand.
//! Calls are fine anywhere (they return), but a jump that leaves the stencil
//! without being a `become` would skip the rest of the chain, so it is rejected
//! with a [`StencilError`]: a sibling tail call, or an indirect jump such as a
//! jump table (whose entries lead back into the original function). An opt-level
//! 0 build of `NumericRR` hits the latter (`match OP` isn't folded);
//! optimized builds don't. The interpreter tier runs any window op regardless,
//! and the JIT calls the body of an op the copier rejects.

// Note [Register window]
// ~~~~~~~~~~~~~~~~~~~~~~
// A window op's operands are whole `LBoxed` values held in the register window:
// `WINDOW` registers, passed between stencils as the scalar params `w0..w7`. An
// op always runs on a contiguous run of the window: operand `i`, in the order
// the op declares its operands, is register `SKIP + i`, unless it is in the
// accumulator or tied (Note [Accumulator]), and `Window::stencil(skip)` is the instance
// for that `SKIP`. The order is the op's choice (e.g. its output last, where the
// next op can start); the allocator handles any.
// An op's inputs are read-only and only its outputs are written, so the
// registers outside its run, and its inputs, keep their values. An op's body
// must reach this frame's stack slots only through its operands: any of them
// may have a newer value in a register than in its stack home.
//
// The specializer never chooses registers: the emit site builds the op from
// its operands' stack slots, and its `ExecWindow` is the only residual.
//
// The JIT allocates registers (`crate::window_alloc`) at each `ExecWindow`,
// knowing all of its operands from the op: it picks `SKIP` and resculpts the
// window from `SKIP` on: each
// input is moved there from the register already caching its slot, or loaded
// from the slot's stack home, and cached values displaced from the run are moved
// to spare registers or evicted. A register holding the only copy of a slot's
// current value is dirty until flushed to the stack home, at an eviction or when
// the run of window residuals ends. An inline type guard does not end the run:
// it tests the cached register, and both its edges carry the window on.
//
// The interpreter keeps no window between residuals: `ExecWindow` runs the op's
// body on its operands' stack homes (`Window::on_stack`: inputs read from them,
// outputs written to them, no window), so resuming a block at any residual is
// sound.

// Note [Accumulator]
// ~~~~~~~~~~~~~~~~~~
// An op may take some of its operands in the accumulator, the window's last
// register, rather than in its run: its other operands are a run from `SKIP`
// below the accumulator. An op whose run is a single operand can then run
// wherever that operand is, and a value one op leaves in the accumulator for
// the next needs no register of its own. An input and an output may both be in
// the accumulator, which the output overwrites; an input in the accumulator
// keeps its value only if no output is there too. An output may instead be tied
// to the op's first operand, in its register, which it overwrites as a
// two-address instruction's output does: an op whose run is that operand then
// runs wherever it is, with no register of its own fixed. The stencils are the
// op's own body, as for any `SKIP`, so pins are only where the operands are.

use std::collections::HashMap;
use std::rc::Rc;

use dynasmrt::mmap::{ExecutableBuffer, MutableBuffer};
use smallvec::SmallVec;

use crate::lboxed::LBoxed;
use crate::vm::RunState;
use crate::Owner;

/// Number of register-window slots (w0..w7 = r15, rdi, rsi, rdx, rcx, r8, r9, r11).
/// `rust-preserve-none` passes 12 integer arguments in registers, 3 of them the
/// fixed params, but the 12th (rax) can't be a window register: a stencil's
/// `become` may be an indirect jump through the GOT, whose target LLVM loads
/// into rax even when rax carries an argument, and that load stays in the copy.
pub const WINDOW: usize = 8;
/// The window register an op's operands in the accumulator are. See Note [Accumulator].
pub const ACCUMULATOR: usize = WINDOW - 1;

/// The operands of an op that aren't in its run, by index: those in the accumulator, and the
/// outputs tied to its first operand, in its register. See Note [Accumulator].
#[derive(Debug, Clone, Copy)]
pub struct Pins {
    pub accumulated: &'static [usize],
    pub tied: &'static [usize],
}

impl Pins {
    /// An op whose operands are all its run.
    pub const NONE: Pins = Pins { accumulated: &[], tied: &[] };

    // A stencil maps its operands through these at its `SKIP`, which only folds to constants if
    // they are inlined into it: called, they make it spill the window around each call.
    #[inline(always)]
    const fn holds(list: &[usize], i: usize) -> bool {
        let mut j = 0;
        while j < list.len() {
            if list[j] == i {
                return true;
            }
            j += 1;
        }
        false
    }

    /// Whether operand `i` is in the op's run.
    #[inline(always)]
    pub const fn in_run(self, i: usize) -> bool {
        !Pins::holds(self.accumulated, i) && !Pins::holds(self.tied, i)
    }

    /// The window register operand `i` is in at `skip`.
    #[inline(always)]
    pub const fn register(self, skip: usize, i: usize) -> usize {
        if Pins::holds(self.accumulated, i) {
            return ACCUMULATOR;
        }
        if Pins::holds(self.tied, i) {
            return self.register(skip, 0);
        }
        let mut run = 0;
        let mut j = 0;
        while j < i {
            if self.in_run(j) {
                run += 1;
            }
            j += 1;
        }
        skip + run
    }

    /// Whether an op with `arity` operands can run at `skip`: its run ends below the accumulator if
    /// it has any operands there, else in the window.
    #[inline(always)]
    pub const fn fits(self, arity: usize, skip: usize) -> bool {
        skip + arity - self.accumulated.len() - self.tied.len() <= if self.accumulated.is_empty() { WINDOW } else { ACCUMULATOR }
    }
}
/// Number of hole statics available to captures.
pub const MAX_HOLES: usize = 5;
/// The hole past the captures' holes, whose value is the address of the site's
/// record. See Note [Cold stencils].
pub const SITE_HOLE: usize = MAX_HOLES;
// `Captures` and `Regs` use literal lengths: with `generic_const_exprs` on, a named
// const in a trait method signature makes `Window` dyn-incompatible.
/// A window op's hole values.
pub type Captures = SmallVec<[u64; 5]>;
/// The register window's values.
pub type Regs<'src, 'intern> = [LBoxed<'src, 'intern>; 8];
const _: () = assert!(MAX_HOLES == 5 && WINDOW == 8);

// ---- holes / continuation / anchor ---------------------------------------

unsafe extern "C" {
    #[linkage = "extern_weak"]
    static __lunacy_hole0: *const ();
    #[linkage = "extern_weak"]
    static __lunacy_hole1: *const ();
    #[linkage = "extern_weak"]
    static __lunacy_hole2: *const ();
    #[linkage = "extern_weak"]
    static __lunacy_hole3: *const ();
    #[linkage = "extern_weak"]
    static __lunacy_hole4: *const ();
    /// The site hole: the address of the site's record, for its op's cold
    /// stencil. See Note [Cold stencils].
    #[linkage = "extern_weak"]
    static __lunacy_site: *const ();
    /// Deliberately never defined, and *not* weak: it is only referenced by a
    /// window op that declares more captures than there are holes
    /// (`MAX_HOLES`), so that mistake fails loudly at link time.
    static unresolved_window_hole__too_many_captures: *const ();
}

/// Read hole `I`. The index is a const generic, so monomorphization picks the
/// arm: a stencil only references the hole statics it actually uses, and only an
/// over-captured op references the unresolved symbol (even in debug builds).
#[doc(hidden)]
#[inline(always)]
pub unsafe fn hole<const I: usize>() -> u64 {
    let mut value = unsafe {
        match I {
            0 => __lunacy_hole0 as u64,
            1 => __lunacy_hole1 as u64,
            2 => __lunacy_hole2 as u64,
            3 => __lunacy_hole3 as u64,
            4 => __lunacy_hole4 as u64,
            SITE_HOLE => __lunacy_site as u64,
            _ => unresolved_window_hole__too_many_captures as u64,
        }
    };
    // A value the op takes apart (`(v >> 16) as u16`) could otherwise be loaded a
    // piece at a time from inside the GOT slot, which the copier can't point at
    // the hole: the empty `asm!` wants all of it in a register, so the slot is
    // loaded whole.
    unsafe { core::arch::asm!("/* hole {0} */", inout(reg) value, options(pure, nomem, nostack, preserves_flags)) };
    value
}

/// Stable symbol for recovering the PIE load bias (runtime address vs ELF vaddr).
#[unsafe(no_mangle)]
pub extern "C" fn __lunacy_window_anchor() {}

// ---- captures -------------------------------------------------------------

/// A value that can live in a hole: any `Copy` type of at most 8 bytes, with no
/// borrowed lifetimes (window structs are `'static`). It travels as its raw bits.
pub trait Capture: Copy + std::fmt::Debug + 'static {
    fn to_bits(self) -> u64;
    unsafe fn from_bits(bits: u64) -> Self;
}

/// Monomorphization-time check that a capture fits in a hole. (An associated
/// const, since `generic_const_exprs` rejects inline `const { assert!(..) }`.)
struct FitsInHole<T>(core::marker::PhantomData<T>);
impl<T> FitsInHole<T> {
    const OK: () = assert!(core::mem::size_of::<T>() <= 8, "captures must fit in 8 bytes");
}

impl<T: Copy + std::fmt::Debug + 'static> Capture for T {
    #[inline(always)]
    fn to_bits(self) -> u64 {
        let () = FitsInHole::<T>::OK;
        let mut bits = 0u64;
        unsafe {
            core::ptr::copy_nonoverlapping(
                &self as *const T as *const u8,
                &mut bits as *mut u64 as *mut u8,
                core::mem::size_of::<T>(),
            )
        };
        bits
    }
    #[inline(always)]
    unsafe fn from_bits(bits: u64) -> Self {
        let () = FitsInHole::<T>::OK;
        unsafe { core::ptr::read_unaligned(&bits as *const u64 as *const T) }
    }
}

// ---- operands -------------------------------------------------------------

/// How an op uses one of its operands' slots.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Access {
    /// The op reads the slot's value.
    Read,
    /// The op only writes the slot.
    Write,
    /// The op reads the slot's value and writes its new one in place, in the
    /// same register.
    Update,
}

impl Access {
    /// Whether the op reads the slot's value.
    pub fn reads(self) -> bool {
        matches!(self, Access::Read | Access::Update)
    }

    /// Whether the op writes the slot.
    pub fn writes(self) -> bool {
        matches!(self, Access::Write | Access::Update)
    }
}

/// Check a window op's operand slots against its operands' accesses: no two
/// outputs write the same slot, and a slot updated in place is no other
/// operand.
#[doc(hidden)]
pub fn check_operands(name: &str, operands: &[usize], accesses: &[Access]) {
    let outputs = || operands.iter().zip(accesses).filter(|(_, a)| a.writes()).map(|(slot, _)| *slot);
    for (i, a) in outputs().enumerate() {
        assert!(outputs().skip(i + 1).all(|b| b != a), "{name}: two outputs write slot {a}");
    }
    for (slot, _) in operands.iter().zip(accesses).filter(|(_, a)| **a == Access::Update) {
        assert_eq!(operands.iter().filter(|s| *s == slot).count(), 1, "{name}: slot {slot} updated in place is another operand too");
    }
}

// Note [Window exits]
// ~~~~~~~~~~~~~~~~~~~
// A window op continues at one of its exits: 0, or for an op with a second exit, 1.
// Its body evaluates to which: a plain op's always 0, a guard's 1 when it passes, a
// select's (`windowed!(select ..)`) what it evaluates to, and an op with a cold path
// takes it (`TO_COLD`) or exit 0, its cold block evaluating to its exit. Run by the
// interpreter, an op that selects selects its exit (`state.select`), which the residual
// after it reads: a `Select`, a `Branch`, or the `GuardDynamic` it is.
//
// A stencil instead ends in a continuation per exit, `__next` for exit 0 and `__exit1`
// for exit 1, and in `__to_cold` for its cold path. The JIT points each where its
// exit goes: a guard's at its edges, an op's before a `Select` or `Branch` at that
// residual's targets, so the code after the op branches on its exit directly and the
// residual emits no test of `select`; anywhere else, at code storing the exit to
// `select`. The cold stencil continues where its site's record says its exit goes
// (Note [Cold stencils]).

/// The exit of a body taking its cold path. See Note [Window exits].
pub const TO_COLD: usize = 2;

/// How many exits a window op can have: the addresses a site's record holds. See
/// Notes [Window exits] and [Cold stencils].
pub const EXITS: usize = 2;

// ---- the Window trait -----------------------------------------------------

/// A window op's twin: the same op on the same operands, taking and giving
/// some unboxed (`Window::doubles`), which the JIT copies in the op's place, so
/// the generators that emit the op know nothing of it. An op has one where an
/// impl for its type says, the default none. See Note [Unboxed doubles].
pub trait Twin {
    fn twin(&self) -> Option<Rc<dyn Window>>;
}

impl<T> Twin for T {
    default fn twin(&self) -> Option<Rc<dyn Window>> {
        None
    }
}

/// A copy&patch window op, as stored in `Residual::ExecWindow`.
pub trait Window: std::fmt::Debug {
    fn name(&self) -> &'static str;
    /// The operands' stack slots, relative to the frame's base, in the order the
    /// op declares them: operand `i` is window register `SKIP + i`.
    fn operands(&self) -> &[usize];
    /// Whether each operand is read (an input) or written (an output).
    fn accesses(&self) -> &'static [Access];
    /// The operands not in its run. See Note [Accumulator].
    fn pins(&self) -> Pins;
    /// Hole values, in `__lunacy_holeN` order.
    fn captures(&self) -> Captures;
    /// Number of operands: the op runs on `w[skip..skip + arity()]`.
    fn arity(&self) -> usize;
    /// Address of the stencil running at `skip`.
    fn stencil(&self, skip: usize) -> usize;
    /// Address of this op's `become` continuation (what every one of its
    /// stencils ends by jumping to, and what the copier slices off).
    fn next(&self) -> usize;
    /// Address of the op's cold stencil at `skip`, which its copy at `skip`
    /// continues to off its hot path, if it has a cold path. See Note [Cold
    /// stencils].
    fn cold(&self, _skip: usize) -> Option<usize> {
        None
    }
    /// Address of the second continuation of an op with a cold path, which its
    /// stencils jump to when they take it, and the copier points at the way
    /// into the cold stencil. See Note [Cold stencils].
    fn to_cold(&self) -> Option<usize> {
        None
    }
    /// Address of the continuation of the op's second exit, a guard's or a
    /// select's, which its stencils jump to to take it. See Note [Window
    /// exits].
    fn exit1(&self) -> Option<usize> {
        None
    }
    /// Whether the op selects its exit: has a second exit, or a cold path,
    /// whose exit is either. See Note [Window exits].
    fn selects(&self) -> bool {
        false
    }
    /// Whether its only output is a copy of its only input: the two slots then name one value.
    fn copies(&self) -> bool {
        false
    }
    /// Whether the memory it touches is the running closure's, its upvalues, which code in an
    /// inlined call's frame finds only once the frame is made. See Note [Inlined frames].
    fn closure(&self) -> bool {
        false
    }
    /// Whether it reads, or writes, upvalues' cells. See Note [Window memory].
    fn cells(&self) -> Option<Cells<'_>> {
        None
    }
    /// It, knowing no cell it touches is open onto the slots `apart` below its frame. See Note
    /// [Window memory].
    fn with_apart(&self, _apart: crate::window::Slots) -> std::rc::Rc<dyn Window> {
        unreachable!("{} touches no cells", self.name())
    }
    /// The operands its stencils take and give as unboxed doubles, in their
    /// window registers' paired XMM registers, by index. See Note [Unboxed
    /// doubles].
    fn doubles(&self) -> crate::bitset::BitSet {
        crate::bitset::BitSet::default()
    }
    /// The same op on `operands` in place of its own, as `new` takes them.
    fn with_operands(&self, operands: &[usize]) -> Rc<dyn Window> {
        let _ = operands;
        unimplemented!("{} on other operands", self.name())
    }
    /// Its twin, if it has one: the same op on the same operands, taking some
    /// unboxed, which the JIT copies in its place. See `Twin`.
    fn twin(&self) -> Option<Rc<dyn Window>> {
        None
    }
    /// Run the body on the window `w` at `skip`, with the captures from `self`.
    unsafe fn run<'src, 'intern>(
        &self,
        owner: &mut Owner,
        state: &mut RunState<'src, 'intern>,
        base: *mut LBoxed<'src, 'intern>,
        w: &mut Regs<'src, 'intern>,
        skip: usize,
    );
    /// Run the body on the operands' stack homes: inputs read from and outputs
    /// written to them directly, with no window.
    fn on_stack<'src, 'intern>(&self, owner: &mut Owner, state: &mut RunState<'src, 'intern>);
}

impl dyn Window {
    /// Interpreter tier: run the op on its operands' stack homes. See Note
    /// [Register window].
    pub fn interp<'src, 'intern>(&self, owner: &mut Owner, state: &mut RunState<'src, 'intern>) {
        #[cfg(feature = "check_windows")]
        self.interp_checked(owner, state);
        #[cfg(not(feature = "check_windows"))]
        self.on_stack(owner, state);
    }

    /// `interp` through a window, checked against the op's copy&patched stencil
    /// (see `check`).
    #[cfg(feature = "check_windows")]
    fn interp_checked<'src, 'intern>(&self, owner: &mut Owner, state: &mut RunState<'src, 'intern>) {
        let operands = self.operands().iter().zip(self.accesses()).enumerate();
        let mut w = [LBoxed::NIL; WINDOW];
        for (i, (slot, _)) in operands.clone().filter(|(_, (_, a))| a.reads()) {
            w[self.pins().register(0, i)] = state.vals[state.base.wrapping_add(*slot)];
        }
        let base = unsafe { state.vals.stack_ptr.as_non_null_ptr().add(state.base).as_ptr() };
        let before = w;
        unsafe { self.run(owner, state, base, &mut w, 0) };
        check::check(self, owner, state, base, before, &w);
        if let Some(twin) = self.twin() {
            check::check(&*twin, owner, state, base, before, &w);
        }
        for (i, (slot, _)) in operands.filter(|(_, (_, a))| a.writes()) {
            state.vals[state.base.wrapping_add(*slot)] = w[self.pins().register(0, i)];
        }
    }
}

// ---- windowed! ------------------------------------------------------------

/// Bind each capture from its hole, `I` counting up from 0 at compile time.
#[doc(hidden)]
macro_rules! bind_holes {
    ($idx:expr;) => {};
    ($idx:expr; $cap:ident : $cty:ty $(, $rcap:ident : $rcty:ty)*) => {
        let $cap: $cty = unsafe {
            <$cty as $crate::window::Capture>::from_bits($crate::window::hole::<{ $idx }>())
        };
        $crate::window::bind_holes!($idx + 1; $($rcap : $rcty),*);
    };
}
#[doc(hidden)]
pub(crate) use bind_holes;

/// Bind each capture through a site's record, `I` counting up from 0: the
/// record's `I`th displacement, after its exits' addresses, is from the record
/// to the capture's value. See Note [Cold stencils].
#[doc(hidden)]
macro_rules! bind_record {
    ($site:ident, $idx:expr;) => {};
    ($site:ident, $idx:expr; $cap:ident : $cty:ty $(, $rcap:ident : $rcty:ty)*) => {
        let $cap: $cty = unsafe {
            let displacement = *($site.add($crate::window::EXITS) as *const i32).add($idx);
            <$cty as $crate::window::Capture>::from_bits(*($site as *const u8).offset(displacement as isize).cast::<u64>())
        };
        $crate::window::bind_record!($site, $idx + 1; $($rcap : $rcty),*);
    };
}
#[doc(hidden)]
pub(crate) use bind_record;

// Note [Window memory]
// ~~~~~~~~~~~~~~~~~~~~~
// A window op reads and writes its operands, which it declares, and may read or write memory
// besides: the heap, through the owner of its cells, a table's elements and fields, upvalues, the
// running closure. Whether it may is part of its declaration, as `reads` or `writes` before it,
// and only an op declaring it is given the owner, shared to read or not to write: without it, its
// body can't reach the heap. One reaching memory through the running closure, its upvalues,
// declares `upvalues` or `sets_upvalues` instead. One reading upvalues through a closure it is
// given declares `cells`.
//
// An upvalue's cell may be open onto a slot of a frame below the op's own, which JIT code inlining
// that frame may hold in a register. So the window stores those slots before an op touching
// upvalues, and forgets them after one setting an upvalue. A cell is open only onto a slot a
// closure captured, so the specializer gives such an op the slots below that no cell is open
// onto, which the window leaves as they are.

/// A set of stack slots. A Lua frame has at most 250.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Slots([u64; 4]);

impl Slots {
    pub fn every() -> Slots {
        Slots([u64::MAX; 4])
    }

    /// The set of `slot` alone.
    pub fn of(slot: usize) -> Slots {
        let mut slots = Slots::default();
        slots.insert(slot);
        slots
    }

    pub fn insert(&mut self, slot: usize) {
        assert!(slot < 256, "a frame slot below 256");
        self.0[slot / 64] |= 1 << (slot % 64);
    }

    pub fn remove(&mut self, slot: usize) {
        self.0[slot / 64] &= !(1 << (slot % 64));
    }

    pub fn contains(&self, slot: usize) -> bool {
        slot < 256 && self.0[slot / 64] & (1 << (slot % 64)) != 0
    }

    pub fn union(&mut self, other: &Slots) {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a |= b;
        }
    }

    pub fn intersect(&mut self, other: &Slots) {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a &= b;
        }
    }

    /// The slots of `self` not in `other`.
    pub fn without(&self, other: &Slots) -> Slots {
        let mut slots = *self;
        for (a, b) in slots.0.iter_mut().zip(other.0) {
            *a &= !b;
        }
        slots
    }

    /// Whether every slot in `other` is in `self`.
    pub fn covers(&self, other: &Slots) -> bool {
        self.0.iter().zip(other.0).all(|(a, b)| b & !a == 0)
    }

    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        (0..256).filter(|&slot| self.contains(slot))
    }
}

/// The owner of an op that touches no memory: nothing to reach the heap through. See Note
/// [Window memory].
pub struct NoMemory;

/// What an op touching upvalues' cells does to them, and the slots of the frames below its own
/// no cell is open onto, by their distance below its frame's base, less one. See Note [Window
/// memory].
pub struct Cells<'a> {
    pub access: Access,
    pub apart: &'a crate::window::Slots,
}

/// Declare a window op, usable at any emit site (like `define_exec!`):
///
/// ```ignore
/// windowed!(Name, [k: f64], [OP: Opcode], |owner, state, base| (out d, a, b) {
///     *d = /* ... uses a, b, k, OP, owner, state, base ... */;
/// });
/// let w: Rc<dyn Window> = Rc::new(Name::<{ Opcode::ADD }>::new(k, &[d, a, b])); // slots
/// ```
///
/// * `[captures]` — struct fields, and the stencil's holes (at most `MAX_HOLES`;
///   more fails at link time; any [`Capture`] type).
/// * `[const params]` — compile-time parameters baked into the stencil.
/// * `|owner, state, base|` — names for the fixed params, and optionally a
///   fourth, `|owner, state, base, tag|`, for `LBoxed::NUMBER_TAG` as the
///   stencil has it in a register (see Note [Pinned tag]).
/// * `(operands)` — the window operands in window order: operand `i` is register
///   `SKIP + i`. An input is bound in the body as an `LBoxed` value, an output
///   (marked `out`) as `&mut LBoxed` to write the result to. The body must not
///   otherwise read or write this frame's stack slots (see Note [Register
///   window]). An operand marked `acc` is in the accumulator, an output marked
///   `tied` in the register of the first operand, and the others are the run
///   (see Note [Accumulator]).
///
/// `new(captures.., operands)` takes the operands' stack slots in the same
/// order. See Note [Register window].
///
/// A `cold { .. }` block after the body is the op's cold path: the body then
/// evaluates to whether to take it, and the cold block, with the same bindings,
/// runs after it when it does, in a stencil of its own. See Note [Cold
/// stencils]. A `rejoin { .. }` block in its place is a cold path that always
/// goes on at the op's only exit: the op selects nothing.
///
/// `windowed!(reads Name, ...)` or `windowed!(writes ...)` declares an op that reads, or writes,
/// memory besides its operands: only one does is given `owner`. See Note [Window memory].
///
/// `windowed!(copy Name, ...)` declares an op whose output is a copy of its input
/// (`Window::copies`).
///
/// `windowed!(guard Name, ...)` declares a dynamic guard's op, whose body
/// evaluates to whether it passes: the op selects 0 when it does, and its
/// stencils jump to a second continuation instead. See Note [Exit stencils].
///
/// `windowed!(frame Name, ...)`, with no operands, declares an op that only
/// runs at `SKIP` 0 into an empty window, and after which the JIT code loads
/// `base` again, if it needs it: its stencil takes only `state`, and passes on
/// only `state`, so every other register is free for it, rather than kept for a
/// window it has none of. It may have a `rejoin` block, whose body says whether
/// to take it, as an op with operands may.
macro_rules! windowed {
    // What the op may do to memory: nothing, unless it says it `reads` or `writes` it. See Note
    // [Window memory].
    (reads $($rest:tt)*) => {
        $crate::window::windowed!(@mem reads $($rest)*);
    };
    (writes $($rest:tt)*) => {
        $crate::window::windowed!(@mem writes $($rest)*);
    };
    // Memory through the running closure: its upvalues, which it `upvalues` reads, or
    // `sets_upvalues` writes. See Note [Window memory].
    (upvalues $($rest:tt)*) => {
        $crate::window::windowed!(@mem upvalues $($rest)*);
    };
    (sets_upvalues $($rest:tt)*) => {
        $crate::window::windowed!(@mem sets_upvalues $($rest)*);
    };
    // Upvalues through a closure it is given. See Note [Window memory].
    (cells $($rest:tt)*) => {
        $crate::window::windowed!(@mem cells $($rest)*);
    };
    // A copy of its input into its output, touching no memory.
    (copy $($rest:tt)*) => {
        $crate::window::windowed!(@mem copy $($rest)*);
    };
    (
        @mem $mem:ident
        $(#[$meta:meta])*
        frame $name:ident,
        [$($cap:ident : $cty:ty),* $(,)?],
        [$($cp:ident : $cpt:ty),* $(,)?],
        |$owner:ident, $state:ident, $base:ident| ()
        $body:block
    ) => {
        $crate::window::windowed!(@sort
            [frame $mem $(#[$meta])* $name, [$($cap : $cty),*], [$($cp : $cpt),*], |$owner, $state, $base| $body [] [] __tag []]
            [] [] [] [] [] (0usize)
        );
    };
    (
        @mem $mem:ident
        $(#[$meta:meta])*
        frame $name:ident,
        [$($cap:ident : $cty:ty),* $(,)?],
        [$($cp:ident : $cpt:ty),* $(,)?],
        |$owner:ident, $state:ident, $base:ident| ()
        $body:block
        rejoin $rejoin:block
    ) => {
        $crate::window::windowed!(@sort
            [frame $mem $(#[$meta])* $name, [$($cap : $cty),*], [$($cp : $cpt),*], |$owner, $state, $base| $body [{ let () = $rejoin; 0 }] [rejoin] __tag []]
            [] [] [] [] [] (0usize)
        );
    };
    (
        @mem $mem:ident
        $(#[$meta:meta])*
        guard $name:ident,
        [$($cap:ident : $cty:ty),* $(,)?],
        [$($cp:ident : $cpt:ty),* $(,)?],
        |$owner:ident, $state:ident, $base:ident $(, $tag:ident)?| ($($operands:tt)*)
        $body:block
    ) => {
        $crate::window::windowed!(@sort
            [window $mem $(#[$meta])* $name, [$($cap : $cty),*], [$($cp : $cpt),*], |$owner, $state, $base| $body [] [guard] __tag [$($tag)?]]
            [] [] [] [] [] (0usize) $($operands)*
        );
    };
    (
        @mem $mem:ident
        $(#[$meta:meta])*
        select $name:ident,
        [$($cap:ident : $cty:ty),* $(,)?],
        [$($cp:ident : $cpt:ty),* $(,)?],
        |$owner:ident, $state:ident, $base:ident $(, $tag:ident)?| ($($operands:tt)*)
        $body:block
    ) => {
        $crate::window::windowed!(@sort
            [window $mem $(#[$meta])* $name, [$($cap : $cty),*], [$($cp : $cpt),*], |$owner, $state, $base| $body [] [select] __tag [$($tag)?]]
            [] [] [] [] [] (0usize) $($operands)*
        );
    };
    (
        @mem $mem:ident
        $(#[$meta:meta])*
        $name:ident,
        [$($cap:ident : $cty:ty),* $(,)?],
        [$($cp:ident : $cpt:ty),* $(,)?],
        |$owner:ident, $state:ident, $base:ident $(, $tag:ident)?| ($($operands:tt)*)
        $body:block
        rejoin $rejoin:block
    ) => {
        $crate::window::windowed!(@sort
            [window $mem $(#[$meta])* $name, [$($cap : $cty),*], [$($cp : $cpt),*], |$owner, $state, $base| $body [{ let () = $rejoin; 0 }] [rejoin] __tag [$($tag)?]]
            [] [] [] [] [] (0usize) $($operands)*
        );
    };
    (
        @mem $mem:ident
        $(#[$meta:meta])*
        $name:ident,
        [$($cap:ident : $cty:ty),* $(,)?],
        [$($cp:ident : $cpt:ty),* $(,)?],
        |$owner:ident, $state:ident, $base:ident $(, $tag:ident)?| ($($operands:tt)*)
        $body:block
        $(cold $cold:block)?
    ) => {
        $crate::window::windowed!(@sort
            [window $mem $(#[$meta])* $name, [$($cap : $cty),*], [$($cp : $cpt),*], |$owner, $state, $base| $body [$($cold)?] [] __tag [$($tag)?]]
            [] [] [] [] [] (0usize) $($operands)*
        );
    };
    // `code`, if the op has a second exit: a guard's or a select's. See Note
    // [Window exits].
    (@if_exit1 [] $($code:tt)*) => {};
    (@if_exit1 [rejoin] $($code:tt)*) => {};
    (@if_exit1 [$kind:ident] $($code:tt)*) => {
        $($code)*
    };
    // `code`, if the op selects: it has exits, or a cold path that doesn't
    // rejoin. See Note [Window exits].
    (@if_selects [] [] $($code:tt)*) => {};
    (@if_selects [$cold:block] [] $($code:tt)*) => {
        $($code)*
    };
    (@if_selects [$cold:block] [rejoin] $($code:tt)*) => {};
    (@if_selects [] [$kind:ident] $($code:tt)*) => {
        $($code)*
    };
    // The body's exit, or `TO_COLD`: of an op with no cold path, 0; of one
    // with a cold path, `TO_COLD` if the body takes it; of a guard, 1 if it
    // passes; of a select, what it evaluates to. See Note [Window exits].
    (@run [] $body:block) => {
        { let () = unsafe { $body }; 0 }
    };
    (@run [$($rejoin:ident)?] $body:block, $cold:block) => {
        if unsafe { $body } { $crate::window::TO_COLD } else { 0 }
    };
    (@run [guard] $body:block) => {
        unsafe { $body } as usize
    };
    (@run [select] $body:block) => {
        unsafe { $body }
    };
    // What the body's `owner` is: nothing to read memory through, or the owner, shared or not.
    (@owner none, $owner:ident) => { $crate::window::NoMemory };
    (@owner copy, $owner:ident) => { $crate::window::NoMemory };
    (@owner reads, $owner:ident) => { &*$owner };
    (@owner writes, $owner:ident) => { $owner };
    (@owner upvalues, $owner:ident) => { &*$owner };
    (@owner sets_upvalues, $owner:ident) => { $owner };
    (@owner cells, $owner:ident) => { &*$owner };
    (@copies copy) => { true };
    (@copies $other:ident) => { false };
    (@closure upvalues) => { true };
    (@closure sets_upvalues) => { true };
    (@closure $other:ident) => { false };
    (@cells upvalues, $op:expr) => { Some($crate::window::Cells { access: $crate::window::Access::Read, apart: &$op.apart }) };
    (@cells cells, $op:expr) => { Some($crate::window::Cells { access: $crate::window::Access::Read, apart: &$op.apart }) };
    (@cells sets_upvalues, $op:expr) => { Some($crate::window::Cells { access: $crate::window::Access::Write, apart: &$op.apart }) };
    (@cells $other:ident, $op:expr) => { None };
    // The slots below an op touching cells no cell is open onto, which only it has.
    (@apart upvalues) => { $crate::window::Slots };
    (@apart cells) => { $crate::window::Slots };
    (@apart sets_upvalues) => { $crate::window::Slots };
    (@apart $other:ident) => { () };
    (@with_apart upvalues, $op:expr, $apart:ident) => { std::rc::Rc::new(Self { apart: $apart, ..$op.clone() }) };
    (@with_apart cells, $op:expr, $apart:ident) => { std::rc::Rc::new(Self { apart: $apart, ..$op.clone() }) };
    (@with_apart sets_upvalues, $op:expr, $apart:ident) => { std::rc::Rc::new(Self { apart: $apart, ..$op.clone() }) };
    (@with_apart $other:ident, $op:expr, $apart:ident) => { unreachable!("{} touches no cells", stringify!($other)) };
    (@cold_body []) => {
        { 0 }
    };
    (@cold_body [$cold:block]) => {
        $cold
    };
    // What the pinned tag binds to: its name, if the op names it. See Note
    // [Pinned tag].
    (@tag_pattern []) => { _ };
    (@tag_pattern [$tag:ident]) => { $tag };
    // `code`, if the op has a cold path.
    (@if_cold [] $($code:tt)*) => {};
    (@if_cold [$cold:block] $($code:tt)*) => {
        $($code)*
    };
    // `code`, if the op has no cold path.
    (@if_not_cold [] $($code:tt)*) => {
        $($code)*
    };
    (@if_not_cold [$cold:block] $($code:tt)*) => {};
    // Sort the operands into inputs and outputs, each with its window offset
    // and form (`f64` unboxed, see Note [Unboxed doubles]),
    // and their accesses in window order.
    (@sort $decl:tt [$($in:tt)*] [$($out:tt)*] [$($acc:tt)*] [$($accum:tt)*] [$($tied:tt)*] ($i:expr) acc $($rest:tt)*) => {
        $crate::window::windowed!(@sort $decl [$($in)*] [$($out)*] [$($acc)*] [$($accum)* ($i)] [$($tied)*] ($i) $($rest)*);
    };
    (@sort $decl:tt [$($in:tt)*] [$($out:tt)*] [$($acc:tt)*] [$($accum:tt)*] [$($tied:tt)*] ($i:expr) tied $($rest:tt)*) => {
        $crate::window::windowed!(@sort $decl [$($in)*] [$($out)*] [$($acc)*] [$($accum)*] [$($tied)* ($i)] ($i) $($rest)*);
    };
    (@sort $decl:tt [$($in:tt)*] [$($out:tt)*] [$($acc:tt)*] [$($accum:tt)*] [$($tied:tt)*] ($i:expr) out f64 $op:ident $(, $($rest:tt)*)?) => {
        $crate::window::windowed!(@sort $decl [$($in)*] [$($out)* ($op, $i, double)] [$($acc)* Write] [$($accum)*] [$($tied)*] ($i + 1) $($($rest)*)?);
    };
    (@sort $decl:tt [$($in:tt)*] [$($out:tt)*] [$($acc:tt)*] [$($accum:tt)*] [$($tied:tt)*] ($i:expr) f64 $op:ident $(, $($rest:tt)*)?) => {
        $crate::window::windowed!(@sort $decl [$($in)* ($op, $i, double)] [$($out)*] [$($acc)* Read] [$($accum)*] [$($tied)*] ($i + 1) $($($rest)*)?);
    };
    (@sort $decl:tt [$($in:tt)*] [$($out:tt)*] [$($acc:tt)*] [$($accum:tt)*] [$($tied:tt)*] ($i:expr) inout $op:ident $(, $($rest:tt)*)?) => {
        $crate::window::windowed!(@sort $decl [$($in)*] [$($out)* ($op, $i, boxed)] [$($acc)* Update] [$($accum)*] [$($tied)*] ($i + 1) $($($rest)*)?);
    };
    (@sort $decl:tt [$($in:tt)*] [$($out:tt)*] [$($acc:tt)*] [$($accum:tt)*] [$($tied:tt)*] ($i:expr) out $op:ident $(, $($rest:tt)*)?) => {
        $crate::window::windowed!(@sort $decl [$($in)*] [$($out)* ($op, $i, boxed)] [$($acc)* Write] [$($accum)*] [$($tied)*] ($i + 1) $($($rest)*)?);
    };
    (@sort $decl:tt [$($in:tt)*] [$($out:tt)*] [$($acc:tt)*] [$($accum:tt)*] [$($tied:tt)*] ($i:expr) $op:ident $(, $($rest:tt)*)?) => {
        $crate::window::windowed!(@sort $decl [$($in)* ($op, $i, boxed)] [$($out)*] [$($acc)* Read] [$($accum)*] [$($tied)*] ($i + 1) $($($rest)*)?);
    };
    // An operand of form `boxed` or `double`: its type, reading it from the
    // window `w` or its paired XMM registers `x` at `at`, writing it there, the
    // same from and to its stack home (where it is boxed), and its bit in
    // `Window::doubles`.
    (@ty boxed, $s:lifetime, $i:lifetime) => { $crate::lboxed::LBoxed<$s, $i> };
    (@ty double, $s:lifetime, $i:lifetime) => { f64 };
    (@get boxed, $w:ident, $x:ident, $at:expr) => { $w[$at] };
    (@get double, $w:ident, $x:ident, $at:expr) => { $x[$at] };
    (@put boxed, $w:ident, $x:ident, $at:expr, $v:expr) => { $w[$at] = $v };
    (@put double, $w:ident, $x:ident, $at:expr, $v:expr) => { $x[$at] = $v };
    (@from_stack boxed, $v:expr) => { $v };
    (@from_stack double, $v:expr) => { unsafe { $v.as_double() } };
    (@out_from_stack boxed, $v:expr) => { $v };
    (@out_from_stack double, $v:expr) => { 0.0f64 };
    (@to_stack boxed, $v:expr) => { $v };
    (@to_stack double, $v:expr) => { unsafe { $crate::lboxed::LBoxed::from_arith($v) } };
    (@unbox boxed, $w:ident, $x:ident, $at:expr) => {};
    (@unbox double, $w:ident, $x:ident, $at:expr) => { $x[$at] = unsafe { $w[$at].as_double() } };
    (@double boxed) => { false };
    (@double double) => { true };
    (@sort
        [$kind:ident $mem:ident $(#[$meta:meta])* $name:ident, [$($cap:ident : $cty:ty),*], [$($cp:ident : $cpt:ty),*], |$owner:ident, $state:ident, $base:ident| $body:block [$($cold:block)?] [$($guard:ident)?] $tagp:ident $tagl:tt]
        [$(($in:ident, $ii:expr, $if:ident))*] [$(($out:ident, $oi:expr, $of:ident))*] [$($acc:ident)*] [$($accum:tt)*] [$($tied:tt)*] ($arity:expr)
    ) => {
        $(#[$meta])*
        #[derive(Debug, Clone)]
        pub struct $name<$(const $cp: $cpt),*> {
            $(pub $cap: $cty,)*
            operands: ::smallvec::SmallVec<[usize; $crate::window::WINDOW]>,
            apart: $crate::window::windowed!(@apart $mem),
        }

        #[allow(dead_code, unused_variables, unused_mut, unused_assignments, unused_unsafe)]
        impl<$(const $cp: $cpt),*> $name<$($cp),*> {
            pub const ARITY: usize = $arity;
            const ACCESSES: &'static [$crate::window::Access] = &[$($crate::window::Access::$acc),*];
            const PINS: $crate::window::Pins = $crate::window::Pins { accumulated: &[$($accum),*], tied: &[$($tied),*] };
            const FITS: () = assert!(Self::ARITY <= $crate::window::WINDOW, "more operands than window registers");

            /// `operands`: the operands' stack slots, in window order.
            pub fn new($($cap: $cty,)* operands: &[usize]) -> Self {
                let () = Self::FITS;
                assert_eq!(operands.len(), Self::ARITY, "{}: wrong number of operands", stringify!($name));
                $crate::window::check_operands(stringify!($name), operands, Self::ACCESSES);
                Self { $($cap,)* operands: operands.into(), apart: Default::default() }
            }

            /// The body, shared by the interpreter and the stencil: its exit, or
            /// `TO_COLD`. See Note [Window exits].
            #[inline(always)]
            unsafe fn __run<'a, 'b, 'src, 'intern>(
                $($cap: $cty,)*
                __owner: &'a mut $crate::Owner,
                $state: &'b mut $crate::vm::RunState<'src, 'intern>,
                $base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                $tagp: u64,
                $($in: $crate::window::windowed!(@ty $if, 'src, 'intern),)*
                $($out: &mut $crate::window::windowed!(@ty $of, 'src, 'intern),)*
            ) -> usize {
                let $crate::window::windowed!(@tag_pattern $tagl): u64 = $tagp;
                let $owner = $crate::window::windowed!(@owner $mem, __owner);
                $crate::window::windowed!(@run [$($guard)?] $body $(, $cold)?)
            }

            /// The cold path's body, shared by the interpreter and the cold
            /// stencil: its exit. Exit 0 for an op with no cold path, which
            /// never runs it.
            #[inline(always)]
            unsafe fn __run_cold<'a, 'b, 'src, 'intern>(
                $($cap: $cty,)*
                __owner: &'a mut $crate::Owner,
                $state: &'b mut $crate::vm::RunState<'src, 'intern>,
                $base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                $tagp: u64,
                $($in: $crate::window::windowed!(@ty $if, 'src, 'intern),)*
                $($out: &mut $crate::window::windowed!(@ty $of, 'src, 'intern),)*
            ) -> usize {
                let $crate::window::windowed!(@tag_pattern $tagl): u64 = $tagp;
                let $owner = $crate::window::windowed!(@owner $mem, __owner);
                unsafe { $crate::window::windowed!(@cold_body [$($cold)?]) }
            }

            $crate::window::windowed!(@if_cold [$($cold)?]
                /// The body of an op with a cold path, as `__run` but whether it
                /// takes the cold path: what its stencil branches on.
                #[inline(always)]
                unsafe fn __run_taken<'a, 'b, 'src, 'intern>(
                    $($cap: $cty,)*
                    __owner: &'a mut $crate::Owner,
                    $state: &'b mut $crate::vm::RunState<'src, 'intern>,
                    $base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                    $tagp: u64,
                    $($in: $crate::window::windowed!(@ty $if, 'src, 'intern),)*
                    $($out: &mut $crate::window::windowed!(@ty $of, 'src, 'intern),)*
                ) -> bool {
                    let $crate::window::windowed!(@tag_pattern $tagl): u64 = $tagp;
                    let $owner = $crate::window::windowed!(@owner $mem, __owner);
                    unsafe { $body }
                }

                /// Run `__run_taken` on the window `w` at `skip`, as `__window`
                /// runs the body.
                #[inline(always)]
                unsafe fn __window_taken<'a, 'b, 'src, 'intern>(
                    $($cap: $cty,)*
                    owner: &'a mut $crate::Owner,
                    state: &'b mut $crate::vm::RunState<'src, 'intern>,
                    base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                    tag: u64,
                    w: &mut [$crate::lboxed::LBoxed<'src, 'intern>; $crate::window::WINDOW],
                    x: &mut [f64; $crate::window::WINDOW],
                    skip: usize,
                ) -> bool {
                    $( let $in = $crate::window::windowed!(@get $if, w, x, Self::PINS.register(skip, $ii)); )*
                    $( let mut $out = $crate::window::windowed!(@get $of, w, x, Self::PINS.register(skip, $oi)); )*
                    let taken = unsafe { Self::__run_taken($($cap,)* owner, state, base, tag, $($in,)* $(&mut $out,)*) };
                    $( $crate::window::windowed!(@put $of, w, x, Self::PINS.register(skip, $oi), $out); )*
                    taken
                }
            );

            /// Run the cold path's body on the window `w` at `skip`, as
            /// `__window` runs the body: its exit.
            #[inline(always)]
            unsafe fn __window_cold<'a, 'b, 'src, 'intern>(
                $($cap: $cty,)*
                owner: &'a mut $crate::Owner,
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
                base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                tag: u64,
                w: &mut [$crate::lboxed::LBoxed<'src, 'intern>; $crate::window::WINDOW],
                x: &mut [f64; $crate::window::WINDOW],
                skip: usize,
            ) -> usize {
                $( let $in = $crate::window::windowed!(@get $if, w, x, Self::PINS.register(skip, $ii)); )*
                $( let mut $out = $crate::window::windowed!(@get $of, w, x, Self::PINS.register(skip, $oi)); )*
                let exit = unsafe { Self::__run_cold($($cap,)* owner, state, base, tag, $($in,)* $(&mut $out,)*) };
                $( $crate::window::windowed!(@put $of, w, x, Self::PINS.register(skip, $oi), $out); )*
                exit
            }

            /// Run the body on the window `w` at `skip`: read the inputs, write
            /// back only the outputs.
            #[inline(always)]
            unsafe fn __window<'a, 'b, 'src, 'intern>(
                $($cap: $cty,)*
                owner: &'a mut $crate::Owner,
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
                base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                tag: u64,
                w: &mut [$crate::lboxed::LBoxed<'src, 'intern>; $crate::window::WINDOW],
                x: &mut [f64; $crate::window::WINDOW],
                skip: usize,
            ) -> usize {
                $( let $in = $crate::window::windowed!(@get $if, w, x, Self::PINS.register(skip, $ii)); )*
                $( let mut $out = $crate::window::windowed!(@get $of, w, x, Self::PINS.register(skip, $oi)); )*
                let exit = unsafe { Self::__run($($cap,)* owner, state, base, tag, $($in,)* $(&mut $out,)*) };
                $( $crate::window::windowed!(@put $of, w, x, Self::PINS.register(skip, $oi), $out); )*
                exit
            }

            $crate::window::windowed!(@stencil $kind, [$($cap : $cty),*] [$($cold)?] [$($guard)?]);
        }

        impl<$(const $cp: $cpt),*> $crate::window::Window for $name<$($cp),*> {
            fn name(&self) -> &'static str { stringify!($name) }
            fn operands(&self) -> &[usize] { &self.operands }
            fn accesses(&self) -> &'static [$crate::window::Access] { Self::ACCESSES }
            fn pins(&self) -> $crate::window::Pins { Self::PINS }
            fn copies(&self) -> bool { $crate::window::windowed!(@copies $mem) }
            fn closure(&self) -> bool { $crate::window::windowed!(@closure $mem) }
            fn cells(&self) -> Option<$crate::window::Cells<'_>> { $crate::window::windowed!(@cells $mem, self) }
            fn with_apart(&self, apart: $crate::window::Slots) -> std::rc::Rc<dyn $crate::window::Window> {
                let _ = &apart;
                $crate::window::windowed!(@with_apart $mem, self, apart)
            }
            fn with_operands(&self, operands: &[usize]) -> std::rc::Rc<dyn $crate::window::Window> {
                $crate::window::check_operands(stringify!($name), operands, Self::ACCESSES);
                std::rc::Rc::new(Self { operands: operands.into(), ..self.clone() })
            }
            fn captures(&self) -> $crate::window::Captures {
                ::smallvec::smallvec![$($crate::window::Capture::to_bits(self.$cap)),*]
            }
            fn arity(&self) -> usize { Self::ARITY }
            fn doubles(&self) -> $crate::bitset::BitSet {
                let mut doubles = $crate::bitset::BitSet::default();
                $(doubles.set($ii, $crate::window::windowed!(@double $if));)*
                $(doubles.set($oi, $crate::window::windowed!(@double $of));)*
                doubles
            }
            fn twin(&self) -> Option<std::rc::Rc<dyn $crate::window::Window>> { <Self as $crate::window::Twin>::twin(self) }
            fn stencil(&self, skip: usize) -> usize {
                assert!(Self::PINS.fits(Self::ARITY, skip), "{} at {skip} overruns the window", stringify!($name));
                Self::__stencil_at(skip)
            }
            fn next(&self) -> usize { Self::__next as *const () as usize }
            $crate::window::windowed!(@if_exit1 [$($guard)?]
                fn exit1(&self) -> Option<usize> { Some(Self::__exit1 as *const () as usize) }
            );
            $crate::window::windowed!(@if_selects [$($cold)?] [$($guard)?]
                fn selects(&self) -> bool { true }
            );
            $crate::window::windowed!(@if_cold [$($cold)?]
                fn cold(&self, skip: usize) -> Option<usize> {
                    assert!(Self::PINS.fits(Self::ARITY, skip), "{} at {skip} overruns the window", stringify!($name));
                    Some(Self::__cold_at(skip))
                }
                fn to_cold(&self) -> Option<usize> { Some(Self::__to_cold as *const () as usize) }
            );
            unsafe fn run<'src, 'intern>(
                &self,
                owner: &mut $crate::Owner,
                state: &mut $crate::vm::RunState<'src, 'intern>,
                base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                w: &mut $crate::window::Regs<'src, 'intern>,
                skip: usize,
            ) {
                assert!(Self::PINS.fits(Self::ARITY, skip), "{} at {skip} overruns the window", stringify!($name));
                // The window is boxed: unboxed inputs from it, and outputs back.
                let mut x = [0.0f64; $crate::window::WINDOW];
                $( $crate::window::windowed!(@unbox $if, w, x, Self::PINS.register(skip, $ii)); )*
                let exit = unsafe { Self::__window($(self.$cap,)* owner, state, base, $crate::lboxed::LBoxed::NUMBER_TAG, w, &mut x, skip) };
                // The cold path's exit, if it takes it.
                let exit = if exit == $crate::window::TO_COLD {
                    unsafe { Self::__window_cold($(self.$cap,)* owner, state, base, $crate::lboxed::LBoxed::NUMBER_TAG, w, &mut x, skip) }
                } else {
                    exit
                };
                $( w[Self::PINS.register(skip, $oi)] = $crate::window::windowed!(@to_stack $of, $crate::window::windowed!(@get $of, w, x, Self::PINS.register(skip, $oi))); )*
                // An op that selects selects its exit; any other has only exit 0. See
                // Note [Window exits].
                let _ = exit;
                $crate::window::windowed!(@if_selects [$($cold)?] [$($guard)?] state.select = exit;);
            }
            fn on_stack<'src, 'intern>(
                &self,
                owner: &mut $crate::Owner,
                state: &mut $crate::vm::RunState<'src, 'intern>,
            ) {
                let at = state.base;
                let base = unsafe { state.vals.stack_ptr.as_non_null_ptr().add(at).as_ptr() };
                $( let $in = $crate::window::windowed!(@from_stack $if, state.vals[at.wrapping_add(self.operands[$ii])]); )*
                $( let mut $out = $crate::window::windowed!(@out_from_stack $of, state.vals[at.wrapping_add(self.operands[$oi])]); )*
                let exit = unsafe { Self::__run($(self.$cap,)* owner, state, base, $crate::lboxed::LBoxed::NUMBER_TAG, $($in,)* $(&mut $out,)*) };
                $( state.vals[at.wrapping_add(self.operands[$oi])] = $crate::window::windowed!(@to_stack $of, $out); )*
                // The cold path's exit, if it takes it.
                let exit = if exit == $crate::window::TO_COLD {
                    $( let $in = $crate::window::windowed!(@from_stack $if, state.vals[at.wrapping_add(self.operands[$ii])]); )*
                    $( let mut $out = $crate::window::windowed!(@out_from_stack $of, state.vals[at.wrapping_add(self.operands[$oi])]); )*
                    let exit = unsafe { Self::__run_cold($(self.$cap,)* owner, state, base, $crate::lboxed::LBoxed::NUMBER_TAG, $($in,)* $(&mut $out,)*) };
                    $( state.vals[at.wrapping_add(self.operands[$oi])] = $crate::window::windowed!(@to_stack $of, $out); )*
                    exit
                } else {
                    exit
                };
                // An op that selects selects its exit; any other has only exit 0. See
                // Note [Window exits].
                let _ = exit;
                $crate::window::windowed!(@if_selects [$($cold)?] [$($guard)?] state.select = exit;);
            }
        }
    };
    (@stencil window, [$($cap:ident : $cty:ty),*] [$($cold:block)?] [$($guard:ident)?]) => {
            /// The stencil running at `skip`.
            fn __stencil_at(skip: usize) -> usize {
                match skip {
                    0 => Self::__stencil::<0> as *const () as usize,
                    1 => Self::__stencil::<1> as *const () as usize,
                    2 => Self::__stencil::<2> as *const () as usize,
                    3 => Self::__stencil::<3> as *const () as usize,
                    4 => Self::__stencil::<4> as *const () as usize,
                    5 => Self::__stencil::<5> as *const () as usize,
                    6 => Self::__stencil::<6> as *const () as usize,
                    7 => Self::__stencil::<7> as *const () as usize,
                    _ => unreachable!(),
                }
            }

            /// The stencil running at `SKIP`.
            pub extern "rust-preserve-none" fn __stencil<'b, 'src, 'intern, const SKIP: usize>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
                base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                tag: u64,
                w0: $crate::lboxed::LBoxed<'src, 'intern>,
                w1: $crate::lboxed::LBoxed<'src, 'intern>,
                w2: $crate::lboxed::LBoxed<'src, 'intern>,
                w3: $crate::lboxed::LBoxed<'src, 'intern>,
                w4: $crate::lboxed::LBoxed<'src, 'intern>,
                w5: $crate::lboxed::LBoxed<'src, 'intern>,
                w6: $crate::lboxed::LBoxed<'src, 'intern>,
                w7: $crate::lboxed::LBoxed<'src, 'intern>,
                x0: f64,
                x1: f64,
                x2: f64,
                x3: f64,
                x4: f64,
                x5: f64,
                x6: f64,
                x7: f64,
            ) {
                if !Self::PINS.fits(Self::ARITY, SKIP) {
                    // Never used: `stencil(skip)` rejects such `skip`.
                    unsafe { core::hint::unreachable_unchecked() }
                }
                let mut w = [w0, w1, w2, w3, w4, w5, w6, w7];
                let mut x = [x0, x1, x2, x3, x4, x5, x6, x7];
                $crate::window::bind_holes!(0; $($cap : $cty),*);
                // The JIT lends this code the thread's owner. See `crate::forge_owner`.
                // An op with a cold path branches on its body's `bool`, which the
                // compiler makes a conditional jump into the cold path, the window
                // where it is: the continuation the copy points at the way into the
                // cold stencil. See Note [Cold stencils].
                $crate::window::windowed!(@if_cold [$($cold)?]
                    let taken = unsafe { Self::__window_taken($($cap,)* $crate::forge_owner(), &mut *state, base, tag, &mut w, &mut x, SKIP) };
                    if taken {
                        become Self::__to_cold(state, base, tag, w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7])
                    }
                );
                // Any other on its exit. See Note [Window exits].
                $crate::window::windowed!(@if_not_cold [$($cold)?]
                    let exit = unsafe { Self::__window($($cap,)* $crate::forge_owner(), &mut *state, base, tag, &mut w, &mut x, SKIP) };
                    $crate::window::windowed!(@if_exit1 [$($guard)?]
                        if exit == 1 {
                            become Self::__exit1(state, base, tag, w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7])
                        }
                    );
                    let _ = exit;
                );
                become Self::__next(state, base, tag, w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7])
            }

            $crate::window::windowed!(@if_exit1 [$($guard)?]
                /// The continuation of its second exit, as `__next` is of its
                /// first: the copier points jumps to it where the JIT has exit 1
                /// go. See Note [Window exits].
                #[inline(never)]
                extern "rust-preserve-none" fn __exit1<'b, 'src, 'intern>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
                base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                tag: u64,
                w0: $crate::lboxed::LBoxed<'src, 'intern>,
                w1: $crate::lboxed::LBoxed<'src, 'intern>,
                w2: $crate::lboxed::LBoxed<'src, 'intern>,
                w3: $crate::lboxed::LBoxed<'src, 'intern>,
                w4: $crate::lboxed::LBoxed<'src, 'intern>,
                w5: $crate::lboxed::LBoxed<'src, 'intern>,
                w6: $crate::lboxed::LBoxed<'src, 'intern>,
                w7: $crate::lboxed::LBoxed<'src, 'intern>,
                x0: f64,
                x1: f64,
                x2: f64,
                x3: f64,
                x4: f64,
                x5: f64,
                x6: f64,
                x7: f64,
                ) {
                    // Unlike `__next`'s body, or LLVM merges the two, and the
                    // guard's branch between them with them.
                    core::hint::black_box((state as *mut _, base, tag, w0, w1, w2, w3, w4, w5, w6, w7, x0, x1, x2, x3, x4, x5, x6, x7, 1u8));
                }
            );

            $crate::window::windowed!(@if_cold [$($cold)?]
                /// The second continuation of an op with a cold path, as `__next`
                /// is its first: the copier points jumps to it at the way into the
                /// cold stencil. See Note [Cold stencils].
                #[inline(never)]
                extern "rust-preserve-none" fn __to_cold<'b, 'src, 'intern>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
                base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                tag: u64,
                w0: $crate::lboxed::LBoxed<'src, 'intern>,
                w1: $crate::lboxed::LBoxed<'src, 'intern>,
                w2: $crate::lboxed::LBoxed<'src, 'intern>,
                w3: $crate::lboxed::LBoxed<'src, 'intern>,
                w4: $crate::lboxed::LBoxed<'src, 'intern>,
                w5: $crate::lboxed::LBoxed<'src, 'intern>,
                w6: $crate::lboxed::LBoxed<'src, 'intern>,
                w7: $crate::lboxed::LBoxed<'src, 'intern>,
                x0: f64,
                x1: f64,
                x2: f64,
                x3: f64,
                x4: f64,
                x5: f64,
                x6: f64,
                x7: f64,
                ) {
                    // Unlike `__next`'s body, or LLVM merges the two, and the
                    // branch between them with them.
                    core::hint::black_box((state as *mut _, base, tag, w0, w1, w2, w3, w4, w5, w6, w7, x0, x1, x2, x3, x4, x5, x6, x7, 2u8));
                }
            );

            $crate::window::windowed!(@if_cold [$($cold)?]
                /// The cold stencil at `skip`.
                fn __cold_at(skip: usize) -> usize {
                    match skip {
                        0 => Self::__cold::<0> as *const () as usize,
                        1 => Self::__cold::<1> as *const () as usize,
                        2 => Self::__cold::<2> as *const () as usize,
                        3 => Self::__cold::<3> as *const () as usize,
                        4 => Self::__cold::<4> as *const () as usize,
                        5 => Self::__cold::<5> as *const () as usize,
                        6 => Self::__cold::<6> as *const () as usize,
                        7 => Self::__cold::<7> as *const () as usize,
                        _ => unreachable!(),
                    }
                }

                /// The cold stencil at `SKIP`: the cold path of every copy of the
                /// stencil at `SKIP`, which jumps here with the window. Private,
                /// as `__next` is, so the stencil's jump to it is a direct `jmp
                /// rel32`, and never inlined into it, which would copy it. See
                /// Note [Cold stencils].
                #[inline(never)]
                extern "rust-preserve-none" fn __cold<'b, 'src, 'intern, const SKIP: usize>(
                    state: &'b mut $crate::vm::RunState<'src, 'intern>,
                    base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                tag: u64,
                w0: $crate::lboxed::LBoxed<'src, 'intern>,
                w1: $crate::lboxed::LBoxed<'src, 'intern>,
                w2: $crate::lboxed::LBoxed<'src, 'intern>,
                w3: $crate::lboxed::LBoxed<'src, 'intern>,
                w4: $crate::lboxed::LBoxed<'src, 'intern>,
                w5: $crate::lboxed::LBoxed<'src, 'intern>,
                w6: $crate::lboxed::LBoxed<'src, 'intern>,
                w7: $crate::lboxed::LBoxed<'src, 'intern>,
                x0: f64,
                x1: f64,
                x2: f64,
                x3: f64,
                x4: f64,
                x5: f64,
                x6: f64,
                x7: f64,
                ) {
                    if !Self::PINS.fits(Self::ARITY, SKIP) {
                        unsafe { core::hint::unreachable_unchecked() }
                    }
                    let mut w = [w0, w1, w2, w3, w4, w5, w6, w7];
                let mut x = [x0, x1, x2, x3, x4, x5, x6, x7];
                    // The site's record: where each of its exits goes, then where
                    // its captures are.
                    let site = state.cold_site;
                    $crate::window::bind_record!(site, 0; $($cap : $cty),*);
                    let exit = unsafe { Self::__window_cold($($cap,)* $crate::forge_owner(), &mut *state, base, tag, &mut w, &mut x, SKIP) };
                    // SAFETY: where the site's exit goes, in JIT code, which its
                    // copy's window continues to, at the stack it jumped from.
                    let fall: extern "rust-preserve-none" fn(
                        &'b mut $crate::vm::RunState<'src, 'intern>,
                        *mut $crate::lboxed::LBoxed<'src, 'intern>,
                        u64,
                        $crate::lboxed::LBoxed<'src, 'intern>, $crate::lboxed::LBoxed<'src, 'intern>, $crate::lboxed::LBoxed<'src, 'intern>, $crate::lboxed::LBoxed<'src, 'intern>,
                        $crate::lboxed::LBoxed<'src, 'intern>, $crate::lboxed::LBoxed<'src, 'intern>, $crate::lboxed::LBoxed<'src, 'intern>, $crate::lboxed::LBoxed<'src, 'intern>,
                        f64, f64, f64, f64, f64, f64, f64, f64,
                    ) = unsafe { core::mem::transmute(*site.add(exit)) };
                    become fall(state, base, tag, w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7])
                }
            );

            /// This op's `become` target; the `jmp` to it is sliced off when
            /// copying, so it never runs. Per-op and private (and generic over
            /// the op's const params) so it is monomorphized next to the stencil
            /// with internal linkage, which makes the tail a direct `jmp rel32`: a
            /// shared exported continuation is reached through the GOT
            /// (`jmp *[rip+got]`) from other codegen units. `inline(never)` keeps
            /// the tail a real jump, and the body must visibly consume the whole
            /// window: LLVM deletes a tail call to an empty internal callee, and
            /// with it every computation feeding the window.
            #[inline(never)]
            extern "rust-preserve-none" fn __next<'b, 'src, 'intern>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
                base: *mut $crate::lboxed::LBoxed<'src, 'intern>,
                tag: u64,
                w0: $crate::lboxed::LBoxed<'src, 'intern>,
                w1: $crate::lboxed::LBoxed<'src, 'intern>,
                w2: $crate::lboxed::LBoxed<'src, 'intern>,
                w3: $crate::lboxed::LBoxed<'src, 'intern>,
                w4: $crate::lboxed::LBoxed<'src, 'intern>,
                w5: $crate::lboxed::LBoxed<'src, 'intern>,
                w6: $crate::lboxed::LBoxed<'src, 'intern>,
                w7: $crate::lboxed::LBoxed<'src, 'intern>,
                x0: f64,
                x1: f64,
                x2: f64,
                x3: f64,
                x4: f64,
                x5: f64,
                x6: f64,
                x7: f64,
            ) {
                core::hint::black_box((state as *mut _, base, tag, w0, w1, w2, w3, w4, w5, w6, w7, x0, x1, x2, x3, x4, x5, x6, x7));
            }
    };
    (@stencil frame, [$($cap:ident : $cty:ty),*] [$cold:block] [rejoin]) => {
            /// The stencil, which only runs at `SKIP` 0.
            fn __stencil_at(skip: usize) -> usize {
                assert_eq!(skip, 0, "a frame op runs at SKIP 0");
                Self::__stencil::<0> as *const () as usize
            }

            /// The stencil, at `SKIP` 0 into an empty window, branching into its
            /// cold path as a window op's does: see `windowed!(frame ..)`, and
            /// Note [Cold stencils].
            pub extern "rust-preserve-none" fn __stencil<'b, 'src, 'intern, const SKIP: usize>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
            ) {
                let base = unsafe { state.vals.stack_ptr.as_non_null_ptr().add(state.base).as_ptr() };
                let mut w = [$crate::lboxed::LBoxed::NIL; $crate::window::WINDOW];
                $crate::window::bind_holes!(0; $($cap : $cty),*);
                // The JIT lends this code the thread's owner. See `crate::forge_owner`.
                let mut x = [0.0f64; $crate::window::WINDOW];
                let taken = unsafe { Self::__window_taken($($cap,)* $crate::forge_owner(), &mut *state, base, $crate::lboxed::LBoxed::NUMBER_TAG, &mut w, &mut x, SKIP) };
                if taken {
                    become Self::__to_cold(state)
                }
                become Self::__next(state)
            }

            /// The continuation into the cold path, as a window op's.
            #[inline(never)]
            extern "rust-preserve-none" fn __to_cold<'b, 'src, 'intern>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
            ) {
                // Unlike `__next`'s body, or LLVM merges the two.
                core::hint::black_box((state as *mut _, 2u8));
            }

            /// The cold stencil, which only runs at `SKIP` 0.
            fn __cold_at(skip: usize) -> usize {
                assert_eq!(skip, 0, "a frame op runs at SKIP 0");
                Self::__cold::<0> as *const () as usize
            }

            /// The cold stencil, shared by every copy, as a window op's: it takes
            /// its captures from the site's record, and goes on where the record
            /// has its exit go. See Note [Cold stencils].
            #[inline(never)]
            extern "rust-preserve-none" fn __cold<'b, 'src, 'intern, const SKIP: usize>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
            ) {
                let base = unsafe { state.vals.stack_ptr.as_non_null_ptr().add(state.base).as_ptr() };
                let mut w = [$crate::lboxed::LBoxed::NIL; $crate::window::WINDOW];
                let mut x = [0.0f64; $crate::window::WINDOW];
                let site = state.cold_site;
                $crate::window::bind_record!(site, 0; $($cap : $cty),*);
                let exit = unsafe { Self::__window_cold($($cap,)* $crate::forge_owner(), &mut *state, base, $crate::lboxed::LBoxed::NUMBER_TAG, &mut w, &mut x, SKIP) };
                // SAFETY: where the site's exit goes, in JIT code, which its copy
                // continues to with only `state`, at the stack it jumped from.
                let fall: extern "rust-preserve-none" fn(&'b mut $crate::vm::RunState<'src, 'intern>) = unsafe { core::mem::transmute(*site.add(exit)) };
                become fall(state)
            }

            /// This op's `become` target, as for a window op's.
            #[inline(never)]
            extern "rust-preserve-none" fn __next<'b, 'src, 'intern>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
            ) {
                core::hint::black_box(state as *mut _);
            }
    };
    (@stencil frame, [$($cap:ident : $cty:ty),*] [] []) => {
            /// The stencil, which only runs at `SKIP` 0.
            fn __stencil_at(skip: usize) -> usize {
                assert_eq!(skip, 0, "a frame op runs at SKIP 0");
                Self::__stencil::<0> as *const () as usize
            }

            /// The stencil, at `SKIP` 0 into an empty window: see `windowed!(frame ..)`.
            pub extern "rust-preserve-none" fn __stencil<'b, 'src, 'intern, const SKIP: usize>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
            ) {
                let base = unsafe { state.vals.stack_ptr.as_non_null_ptr().add(state.base).as_ptr() };
                let mut w = [$crate::lboxed::LBoxed::NIL; $crate::window::WINDOW];
                $crate::window::bind_holes!(0; $($cap : $cty),*);
                // The JIT lends this code the thread's owner. See `crate::forge_owner`.
                let mut x = [0.0f64; $crate::window::WINDOW];
                let _ = unsafe { Self::__window($($cap,)* $crate::forge_owner(), &mut *state, base, $crate::lboxed::LBoxed::NUMBER_TAG, &mut w, &mut x, SKIP) };
                become Self::__next(state)
            }

            /// This op's `become` target, as for a window op's.
            #[inline(never)]
            extern "rust-preserve-none" fn __next<'b, 'src, 'intern>(
                state: &'b mut $crate::vm::RunState<'src, 'intern>,
            ) {
                core::hint::black_box(state as *mut _);
            }
    };
    (@mem $($rest:tt)*) => {
        compile_error!("windowed!: no form matches");
    };
    ($($rest:tt)*) => {
        $crate::window::windowed!(@mem none $($rest)*);
    };
}
pub(crate) use windowed;

// ---- copy&patch -----------------------------------------------------------

/// Why a stencil can't be copied — the JIT then calls the op's body instead of
/// splatting it — or why copying failed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StencilError {
    /// This build copies no stencils (debug assertions, or `immediate_jit`).
    Disabled,
    /// Reading or parsing this executable's own ELF image failed.
    Image(String),
    /// The stencil isn't a function in the symbol table.
    NotInSymtab { op: &'static str },
    /// The stencil doesn't decode (to instructions ending exactly at its end).
    Undecodable { op: &'static str, at: usize },
    /// A RIP displacement isn't where the instruction's layout puts it.
    Displacement { op: &'static str, at: usize },
    /// The stencil has no `become`: no jump to the continuation.
    NoBecome { op: &'static str },
    /// A jump leaves the stencil without being a `become` (e.g. a sibling tail
    /// call), so it would skip the rest of the chain.
    JumpsOut { op: &'static str, at: usize, target: usize },
    /// An indirect jump that isn't a `become` (e.g. through a jump table, whose
    /// entries lead back into the original function).
    IndirectJump { op: &'static str, at: usize },
    /// A reference is out of rel32 range of where the copy landed.
    OutOfRange { target: usize, base: usize },
    /// A load of part of a hole's GOT slot, which the copy can't point at the
    /// hole (see `hole`).
    PartialHole { op: &'static str, at: usize },
    /// A load of the site hole other than a whole register's, which the copy
    /// can't make the record's address (see Note [Cold stencils]).
    SiteLoad { op: &'static str, at: usize },
    /// No executable mapping within rel32 range of the binary.
    Map(String),
}

impl std::fmt::Display for StencilError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Disabled => write!(f, "this build copies no stencils"),
            Self::Image(e) => write!(f, "can't read this executable's ELF image: {e}"),
            Self::NotInSymtab { op } => write!(f, "{op} stencil isn't in the symbol table"),
            Self::Undecodable { op, at } => write!(f, "{op} stencil doesn't decode at +{at:#x}"),
            Self::Displacement { op, at } => {
                write!(f, "{op} stencil: RIP displacement not where expected at +{at:#x}")
            }
            Self::NoBecome { op } => {
                write!(f, "{op} stencil has no `become` to its continuation")
            }
            Self::JumpsOut { op, at, target } => {
                write!(f, "{op} stencil jumps out to {target:#x} at +{at:#x}")
            }
            Self::IndirectJump { op, at } => {
                write!(f, "{op} stencil has an indirect jump (jump table?) at +{at:#x}")
            }
            Self::OutOfRange { target, base } => {
                write!(f, "{target:#x} is out of rel32 range of the copy at {base:#x}")
            }
            Self::PartialHole { op, at } => {
                write!(f, "{op} stencil loads part of a hole's GOT slot at +{at:#x}")
            }
            Self::SiteLoad { op, at } => {
                write!(f, "{op} stencil loads its site hole other than into a whole register at +{at:#x}")
            }
            Self::Map(e) => write!(f, "no executable mapping near the binary: {e}"),
        }
    }
}

impl std::error::Error for StencilError {}

/// What the copier needs from this executable's own ELF image: each hole's GOT
/// slots and each function's size (to find the trailing `become`), at runtime
/// addresses.
pub struct Image {
    /// Each slot a hole is read from, and the hole's index, the site hole's
    /// `SITE_HOLE`: a hole can have several, one for each codegen unit reading it.
    holes: Vec<(usize, usize)>,
    sizes: HashMap<usize, usize>,
}

impl Image {
    pub fn load() -> Result<Self, StencilError> {
        let err = |e: &dyn std::fmt::Display| StencilError::Image(e.to_string());
        // Mapped, not read: goblin parses in place, so only the pages of the
        // headers and symbol tables are faulted in, not the debug info.
        let file = std::fs::File::open("/proc/self/exe").map_err(|e| err(&e))?;
        // SAFETY: nothing writes our own executable while it runs.
        let bytes = unsafe { memmap2::Mmap::map(&file) }.map_err(|e| err(&e))?;
        let elf = goblin::elf::Elf::parse(&bytes).map_err(|e| err(&e))?;

        let anchor = elf
            .syms
            .iter()
            .find(|s| elf.strtab.get_at(s.st_name) == Some("__lunacy_window_anchor"))
            .ok_or_else(|| err(&"no __lunacy_window_anchor in the symbol table"))?
            .st_value;
        let bias = (__lunacy_window_anchor as *const () as usize).wrapping_sub(anchor as usize);

        let hole_index = |name: &str| match name {
            "__lunacy_hole0" => Some(0),
            "__lunacy_hole1" => Some(1),
            "__lunacy_hole2" => Some(2),
            "__lunacy_hole3" => Some(3),
            "__lunacy_hole4" => Some(4),
            "__lunacy_site" => Some(SITE_HOLE),
            _ => None,
        };
        let mut holes = Vec::new();
        // Each relocation of a weak hole gives a slot it is read from.
        for r in elf.dynrelas.iter() {
            let name = elf
                .dynsyms
                .get(r.r_sym)
                .and_then(|s| elf.dynstrtab.get_at(s.st_name))
                .unwrap_or("");
            if let Some(i) = hole_index(name) {
                holes.push((bias.wrapping_add(r.r_offset as usize), i));
            }
        }

        let sizes = elf
            .syms
            .iter()
            .filter(|s| s.is_function() && s.st_size != 0)
            .map(|s| (bias.wrapping_add(s.st_value as usize), s.st_size as usize))
            .collect();
        Ok(Image { holes, sizes })
    }
}

/// A RIP-relative reference in a stencil body: the 4-byte displacement at
/// `field` is measured from the end of its instruction, `end`, and reaches the
/// absolute address `target`. Wherever the body is placed, rewrite the field so
/// it still reaches `target` (or, for a hole, its pool slot).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RipRel {
    pub field: usize,
    pub end: usize,
    pub target: usize,
}

impl RipRel {
    /// Point this reference at `target`, with the body placed at `base`.
    fn patch(&self, code: &mut [u8], base: usize, target: usize) -> Result<(), StencilError> {
        let disp = (target as i64).wrapping_sub((base + self.end) as i64);
        let disp: i32 = disp.try_into().map_err(|_| StencilError::OutOfRange { target, base })?;
        code[self.field..self.field + 4].copy_from_slice(&disp.to_le_bytes());
        Ok(())
    }
}

/// A stencil's code with its trailing `become` sliced off, and every
/// RIP-relative reference in it.
pub struct Body {
    pub code: Vec<u8>,
    /// Hole loads (RIP-relative operands of a hole's GOT slot), with the hole
    /// index: repointed at the op's capture values in the shared pool.
    pub holes: SmallVec<[(RipRel, usize); MAX_HOLES]>,
    /// Every other RIP-relative reference: memory operands (GOT slots, rodata,
    /// ...) and relative calls leaving the body. They must keep reaching their
    /// absolute `target` wherever the body is copied; the JIT hands them to
    /// dynasm as relocations patched in `finalize` along with the hole pool (JIT
    /// memory is mapped within ±2GiB of the binary, so rel32 still reaches).
    pub relocs: Vec<RipRel>,
    /// References to its exit 0's continuation `__next` besides a sliced
    /// trailing `become` — e.g. a tail the compiler duplicated onto another
    /// path. Each must reach where exit 0 goes: the copy's fall-through point
    /// (`fall`) if it falls through to exit 0; the JIT relocates them against a
    /// label there.
    pub nexts: Vec<NextRef>,
    /// Where in `code` its fall-through is: its end, or the `add rsp, 8`
    /// before it in a body that restores the stack. See Note [Stencil
    /// alignment].
    pub fall: usize,
    /// The exit it falls through to; jumps to its continuation go to `fall`.
    /// See Note [Exit stencils].
    pub fall_exit: usize,
    /// Its jumps to its second exit's continuation, re-targeted where the JIT
    /// has exit 1 go. See Note [Window exits].
    pub exit1s: Vec<RipRel>,
    /// Whether it's copied between `sub rsp, 8` and `add rsp, 8`: a jump out
    /// of its middle must first undo the `sub`. See Note [Stencil alignment].
    pub aligned: bool,
    /// Its jumps to its second continuation off its hot path, re-targeted at
    /// the way into its cold stencil, `cold`. See Note [Cold stencils].
    pub colds: Vec<RipRel>,
    pub cold: Option<usize>,
}

/// A reference to the continuation inside a stencil body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NextRef {
    /// A `jmp rel32` to it (or a `lea` of its address): re-target at the
    /// fall-through point itself.
    Direct(RipRel),
    /// A load from a GOT slot holding it (`mov reg, [rip+got]` feeding a
    /// `jmp *reg`, or `jmp *[rip+got]`): repoint at a pool slot holding the
    /// fall-through point's address.
    Indirect(RipRel),
}

impl Body {
    /// The non-hole RIP-relative references to re-target when this body is
    /// placed somewhere else.
    pub fn relocations(&self) -> &[RipRel] {
        &self.relocs
    }
}

/// Opcodes whose first operand is a relative branch target (mirrors
/// yaxpeax-x86's private `RELATIVE_BRANCHES`).
pub(crate) const RELATIVE_BRANCHES: [yaxpeax_x86::long_mode::Opcode; 23] = {
    use yaxpeax_x86::long_mode::Opcode::*;
    [
        JMP, CALL, JRCXZ, JECXZ, LOOP, LOOPZ, LOOPNZ, JO, JNO, JB, JNB, JZ, JNZ, JNA, JA, JS, JNS,
        JP, JNP, JL, JGE, JLE, JG,
    ]
};

/// Copy `op`'s stencil running at `skip`.
///
/// Every exit of a well-formed stencil is its `become`: a tail jump to the op's
/// continuation, which the copy redirects to its end, where the next stencil
/// falls through. When the `become` is the last instruction it is sliced off;
/// otherwise the compiler laid cold code after it (e.g. a panic path, ending in
/// a call that never returns), and the whole body is copied with a trap after it
/// so that nothing can fall off its end. The body is decoded to find every
/// RIP-relative reference: loads of a hole's GOT slot are holes, the rest are
/// relocations. Branches that stay within the body need no fixup (one to the
/// sliced tail becomes a fall-through into the next stencil, as it should). A
/// stencil that can't be copied this way is an error, not a panic, so the JIT
/// can call the op's body instead.
pub unsafe fn stencil_body(image: &Image, op: &dyn Window, skip: usize, fall_exit: usize) -> Result<Body, StencilError> {
    use yaxpeax_arch::LengthedInstruction;
    use yaxpeax_x86::long_mode::{InstDecoder, Instruction, Opcode, Operand, RegSpec};

    let name = op.name();
    let addr = op.stencil(skip);
    // Its cold stencil, which it may jump to. See Note [Cold stencils].
    let cold = op.cold(skip);
    // The continuation into it. See Note [Cold stencils].
    let to_cold = op.to_cold();
    // Its second exit's continuation. See Note [Window exits].
    let exit1 = op.exit1();
    let &size = image.sizes.get(&addr).ok_or(StencilError::NotInSymtab { op: name })?;
    let code = unsafe { core::slice::from_raw_parts(addr as *const u8, size) };

    // Decode the whole stencil: (offset, end, instruction).
    let decoder = InstDecoder::default();
    let mut insts: Vec<(usize, usize, Instruction)> = Vec::new();
    let mut off = 0;
    while off < size {
        let inst = decoder
            .decode_slice(&code[off..])
            .map_err(|_| StencilError::Undecodable { op: name, at: off })?;
        let end = off + inst.len().to_const() as usize;
        insts.push((off, end, inst));
        off = end;
    }
    if off != size || insts.is_empty() {
        return Err(StencilError::Undecodable { op: name, at: off });
    }

    // An instruction's RIP-relative memory operand, as (disp field offset,
    // absolute target). The displacement is followed only by the instruction's
    // immediate (if any), so it sits just before it.
    let rip_operand = |off: usize, end: usize, inst: &Instruction| -> Result<Option<(usize, usize)>, StencilError> {
        let mut imm_bytes = 0;
        let mut disp = None;
        for i in 0..inst.operand_count() {
            match inst.operand(i) {
                Operand::ImmediateI8 { .. } | Operand::ImmediateU8 { .. } => imm_bytes += 1,
                Operand::ImmediateI16 { .. } | Operand::ImmediateU16 { .. } => imm_bytes += 2,
                Operand::ImmediateI32 { .. } | Operand::ImmediateU32 { .. } => imm_bytes += 4,
                Operand::Disp { base, disp: d } | Operand::DispMasked { base, disp: d, .. }
                    if base == RegSpec::RIP =>
                {
                    disp = Some(d)
                }
                _ => {}
            }
        }
        let Some(disp) = disp else { return Ok(None) };
        let field = end - imm_bytes - 4;
        if i32::from_le_bytes(code[field..field + 4].try_into().unwrap()) != disp {
            return Err(StencilError::Displacement { op: name, at: off });
        }
        Ok(Some((field, (addr + end).wrapping_add(disp as isize as usize))))
    };

    // Whether instruction `i` jumps to the continuation. rustc builds with
    // `-Z plt=no`, so depending on whether the continuation is known to be local
    // that's `jmp rel32`, `jmp *[rip+got]`, or `jmp *reg` with `reg` loaded from
    // the GOT slot earlier, maybe into another register first (LLVM hoists that
    // load above the epilogue, and may move it into rax for the jump). A GOT slot
    // holds the loader-relocated address, so read it to check.
    let next = op.next();
    let got = |slot: usize| unsafe { core::ptr::read_unaligned(slot as *const usize) };
    // Where the jump at `i` goes, as far as the body says: a direct jump's
    // target, or the value in the GOT slot an indirect one's target is loaded
    // from.
    let jump_target = |i: usize| -> Result<Option<usize>, StencilError> {
        let (off, end, inst) = &insts[i];
        if inst.opcode() != Opcode::JMP {
            return Ok(None);
        }
        Ok(match inst.operand(0) {
            Operand::ImmediateI32 { imm } => Some((addr + end).wrapping_add(imm as isize as usize)),
            Operand::Register { reg } => {
                // The register's last writer, back through register-to-register
                // moves, is the GOT load.
                let (mut reg, mut before) = (reg, i);
                loop {
                    let feeder = insts[..before]
                        .iter()
                        .enumerate()
                        .rev()
                        .take_while(|(_, (_, _, i))| i.opcode() != Opcode::CALL)
                        .find(|(_, (_, _, i))| {
                            i.operand_count() > 0 && matches!(i.operand(0), Operand::Register { reg: r } if r == reg)
                        });
                    match feeder {
                        Some((j, (o, e, i))) if i.opcode() == Opcode::MOV => match i.operand(1) {
                            Operand::Register { reg: from } => (reg, before) = (from, j),
                            _ => break rip_operand(*o, *e, i)?.map(|(_, t)| got(t)),
                        },
                        _ => break None,
                    }
                }
            }
            _ => rip_operand(*off, *end, inst)?.map(|(_, t)| got(t)),
        })
    };
    let jumps_to_next = |i: usize| -> Result<bool, StencilError> { Ok(jump_target(i)? == Some(next)) };
    // The continuation the copy falls through to: exit `fall_exit`'s. See Note
    // [Exit stencils].
    let fall_to = match fall_exit {
        0 => next,
        _ => exit1.expect("a copy falling through to exit 1 of an op with one"),
    };

    // A body ending in a `jcc` to the continuation it falls through to, then a
    // `jmp` to another (`__next`, `__exit1` or `__to_cold`), is copied ending in
    // the inverted `jcc` to that other, falling through (see Notes [Exit
    // stencils] and [Cold stencils]): the index of that `jcc`, a two-byte `0F 8x`
    // with a rel32, and that continuation.
    let last = insts.len() - 1;
    let second = match jump_target(last)? {
        Some(target) if last > 0 && target != fall_to && (target == next || Some(target) == exit1 || Some(target) == to_cold) => Some(target),
        _ => None,
    };
    let inverted = second.and(Some(last - 1)).filter(|&i| {
        let (off, end, inst) = &insts[i];
        inst.opcode() != Opcode::JMP
            && RELATIVE_BRANCHES.contains(&inst.opcode())
            && end - off == 6
            && code[*off] == 0x0f
            && code[off + 1] & 0xf0 == 0x80
            && matches!(inst.operand(0), Operand::ImmediateI32 { imm } if (addr + end).wrapping_add(imm as isize as usize) == fall_to)
    });

    // A final jump to the continuation it falls through to is sliced off, and a
    // final jump to another it inverts into its `jcc`; otherwise the whole body
    // is kept.
    let sliced = inverted.is_some() || jump_target(last)? == Some(fall_to);
    let kept = if sliced { insts.len() - 1 } else { insts.len() };
    let body_len = if sliced { insts[kept].0 } else { size };

    let mut holes: SmallVec<[(RipRel, usize); MAX_HOLES]> = SmallVec::new();
    let mut relocs: Vec<RipRel> = Vec::new();
    let mut nexts: Vec<NextRef> = Vec::new();
    let mut exit1s: Vec<RipRel> = Vec::new();
    let mut colds: Vec<RipRel> = Vec::new();
    // The opcode bytes of its site hole loads, to make `lea`s.
    let mut leas: SmallVec<[usize; 1]> = SmallVec::new();
    for (i, (off, end, inst)) in insts[..kept].iter().enumerate() {
        let (off, end) = (*off, *end);
        // Relative branches: operand 0 is the displacement from `end`.
        let rel = match inst.operand(0) {
            Operand::ImmediateI8 { imm } => Some((imm as i64, 1)),
            Operand::ImmediateI32 { imm } => Some((imm as i64, 4)),
            _ => None,
        };
        match rel {
            Some((rel, width)) if RELATIVE_BRANCHES.contains(&inst.opcode()) => {
                let target = (addr + end).wrapping_add(rel as isize as usize);
                if !(addr..=addr + body_len).contains(&target) {
                    let rel = RipRel { field: end - 4, end, target };
                    if Some(i) == inverted {
                        match second {
                            Some(t) if t == next => nexts.push(NextRef::Direct(rel)),
                            t if t == exit1 => exit1s.push(rel),
                            _ => colds.push(rel),
                        }
                    } else if width == 4 && target == next {
                        // Another `become` (e.g. a duplicated tail).
                        nexts.push(NextRef::Direct(rel));
                    } else if width == 4 && Some(target) == exit1 && inst.opcode() != Opcode::CALL {
                        exit1s.push(rel);
                    } else if width == 4 && Some(target) == to_cold && inst.opcode() != Opcode::CALL {
                        colds.push(rel);
                    } else if width == 4 && inst.opcode() == Opcode::CALL {
                        relocs.push(rel);
                    } else {
                        // A jump out that isn't a `become` never falls through
                        // to the next stencil (e.g. a sibling tail call).
                        return Err(StencilError::JumpsOut { op: name, at: off, target });
                    }
                }
            }
            // An indirect jump that isn't a `become` (e.g. through a jump table,
            // whose entries lead back into the original function) can't be
            // followed, so the copy would leave the chain.
            _ if inst.opcode() == Opcode::JMP && !jumps_to_next(i)? => {
                return Err(StencilError::IndirectJump { op: name, at: off });
            }
            _ => {}
        }
        // RIP-relative memory operands: a hole's GOT slot, the continuation (its
        // address, or a slot holding it), or anything else.
        if let Some((field, target)) = rip_operand(off, end, inst)? {
            let rel = RipRel { field, end, target };
            if let Some(&(_, i)) = image.holes.iter().find(|(slot, _)| *slot == target) {
                if i == SITE_HOLE {
                    // `mov r64, [rip+slot]` (REX.W 8B /r), made `lea r64,
                    // [rip+record]` (REX.W 8D /r). See Note [Cold stencils].
                    let whole = inst.opcode() == Opcode::MOV
                        && matches!(inst.operand(0), Operand::Register { reg } if reg.width() == 8)
                        && field >= 3
                        && code[field - 2] == 0x8b
                        && code[field - 3] & 0xf8 == 0x48;
                    if !whole {
                        return Err(StencilError::SiteLoad { op: name, at: off });
                    }
                    leas.push(field - 2);
                }
                holes.push((rel, i));
            } else if image.holes.iter().any(|&(slot, _)| slot < target && target < slot + 8) {
                return Err(StencilError::PartialHole { op: name, at: off });
            } else if inst.opcode() == Opcode::LEA && target == next {
                nexts.push(NextRef::Direct(rel));
            } else if inst.opcode() != Opcode::LEA && got(target) == next {
                nexts.push(NextRef::Indirect(rel));
            } else {
                relocs.push(rel);
            }
        }
    }
    if !sliced && nexts.is_empty() {
        return Err(StencilError::NoBecome { op: name });
    }
    // Between `sub rsp, 8` and `add rsp, 8` if it uses the stack, or jumps to
    // a cold stencil that does, which starts where it jumps from. See Notes
    // [Stencil alignment] and [Cold stencils].
    let cold = cold.filter(|_| !colds.is_empty());
    let cold_uses_stack = match cold {
        Some(cold) => unsafe { stencil_uses_stack(image, cold, name)? },
        None => false,
    };
    let aligned = cold_uses_stack || insts[..kept].iter().any(|(_, _, inst)| uses_stack(inst));
    let prefix: &[u8] = if aligned { &SUB_RSP_8 } else { &[] };
    let shift = |r: RipRel| RipRel { field: r.field + prefix.len(), end: r.end + prefix.len(), ..r };
    let holes = holes.into_iter().map(|(r, i)| (shift(r), i)).collect();
    let relocs = relocs.into_iter().map(shift).collect();
    let exit1s = exit1s.into_iter().map(shift).collect();
    let colds = colds.into_iter().map(shift).collect();
    let nexts = nexts
        .into_iter()
        .map(|n| match n {
            NextRef::Direct(r) => NextRef::Direct(shift(r)),
            NextRef::Indirect(r) => NextRef::Indirect(shift(r)),
        })
        .collect();
    let mut copy = prefix.to_vec();
    copy.extend_from_slice(&code[..body_len]);
    for at in leas {
        copy[prefix.len() + at] = 0x8d;
    }
    if let Some(i) = inverted {
        copy[prefix.len() + insts[i].0 + 1] ^= 1;
    }
    if !sliced {
        copy.extend_from_slice(&UD2);
    }
    let fall = copy.len();
    if aligned {
        copy.extend_from_slice(&ADD_RSP_8);
    }
    Ok(Body { code: copy, holes, relocs, nexts, fall, fall_exit, exit1s, aligned, colds, cold })
}

/// Whether the stencil at `addr` uses the stack anywhere (`uses_stack`).
unsafe fn stencil_uses_stack(image: &Image, addr: usize, op: &'static str) -> Result<bool, StencilError> {
    use yaxpeax_arch::LengthedInstruction;
    use yaxpeax_x86::long_mode::InstDecoder;
    let &size = image.sizes.get(&addr).ok_or(StencilError::NotInSymtab { op })?;
    let code = unsafe { core::slice::from_raw_parts(addr as *const u8, size) };
    let decoder = InstDecoder::default();
    let mut off = 0;
    while off < size {
        let inst = decoder.decode_slice(&code[off..]).map_err(|_| StencilError::Undecodable { op, at: off })?;
        if uses_stack(&inst) {
            return Ok(true);
        }
        off += inst.len().to_const() as usize;
    }
    Ok(false)
}

/// The way into a cold stencil from its copy, with the copy's window and stack
/// (Note [Cold stencils]): `lea rax, [rip + record]`, `mov [r12 + cold_site],
/// rax` (r12 the stencils' `state`), `jmp rel32 cold`, the displacements zero for
/// the caller to fill: the record's at 3, the cold stencil's at 16.
fn cold_entry() -> [u8; 20] {
    let site = u32::try_from(core::mem::offset_of!(crate::vm::RunState<'static, 'static>, cold_site)).unwrap().to_le_bytes();
    let mut code = [0; 20];
    code[..3].copy_from_slice(&[0x48, 0x8d, 0x05]);
    code[7..11].copy_from_slice(&[0x49, 0x89, 0x84, 0x24]);
    code[11..15].copy_from_slice(&site);
    code[15] = 0xe9;
    code
}

/// `ud2`, which traps: placed after a copied body that doesn't end in its
/// `become`, which must never be reached.
const UD2: [u8; 2] = [0x0f, 0x0b];

// Note [Pinned tag]
// ~~~~~~~~~~~~~~~~~
// Boxing and unboxing a double adds `NUMBER_TAG`, a 64-bit constant, and boxing
// an integer ors it in, which a stencil would otherwise materialize in each copy
// that does it. Through JIT
// code, r14 holds it instead, as JavaScriptCore's JIT pins its NumberTag: it is
// every window stencil's third fixed param, `tag`, which each passes on as it
// passes on `state` and `base`. The JIT loads it on entering a region, and again
// after a frame op, whose stencil keeps no window; a call out of JIT code
// preserves it, as r14 is callee-saved in the System V ABI.
//
// A window op uses it by naming it in its header (`|owner, state, base,
// tag|`) and boxing and unboxing with it (`LBoxed::from_arith_tagged`,
// `as_double_tagged`, `from_int_tagged`). LLVM knows nothing of its value, so it
// uses the register: told the value, it would fold the register back into the
// constant. Run on the stack the op gets the constant. The JIT's own tests of a
// value's encoding compare it with r14 too.

// Note [Cold stencils]
// ~~~~~~~~~~~~~~~~~~~~
// A window op with a cold path (`windowed!`'s `cold` block) has a second
// stencil per `SKIP`, `__cold::<SKIP>`, with the same parameters, which runs the
// cold block where the hot path leaves the window: the hot path needs no call,
// and so saves nothing around one and moves no arguments into place.
//
// Its stencils, taking the cold path, end in a continuation of their own,
// `__to_cold`, as for a second exit (Note [Exit stencils]), so the body branches to
// it, a single `jcc` (or one inverted, for a body ending `jcc __next; jmp
// __to_cold`), and falls through on its hot path. The copier points that branch
// at the way into the cold stencil, which the JIT lays out after the region's
// blocks, off every hot path.
//
// The cold stencil isn't copied: every copy of the op at that `SKIP` shares the
// one in this executable. What differs between copies, their captures and where
// each continues, is the site's record, `[exit 0's address, exit 1's address,
// displacement to each capture's value (i32)...]`, which the JIT lays in the
// region's pool, whose
// values the copy loads its captures from too. The way into the cold stencil
// stores the record's address to `RunState::cold_site` (`become` wants the
// callee's signature to be the caller's, so it can't be an argument), then
// jumps to it. The cold stencil binds the captures from the record, runs the
// cold block, and ends in a tail jump to where the record has the cold block's
// exit go, the window where the cold block left it: as the copy's exit does
// (Note [Window exits]).
//
// A cold path that rejoins (`rejoin`) always goes on at exit 0, as the op's
// hot path does: the op has one exit, which both of its record's addresses
// are, and selects nothing. A slow path the op only sometimes takes (a call
// to refill a cache, or a write barrier in a collection cycle) is one, kept
// out of every copy.
//
// A site costs its record and its way in, and no more of the pool: its capture
// values are the pool's, shared with every copy capturing the same.
//
// The cold stencil starts where its copy jumped from, so at the copied body's
// stack: a body that jumps to a cold stencil that uses the stack (for a call
// out of line, or an aligned spill) is copied between `sub rsp, 8` and `add
// rsp, 8` (Note [Stencil alignment]), which leaves the stack as a call would,
// and its fall-through point is the `add rsp, 8`. One whose cold stencil
// doesn't use the stack needs neither.
//
// Run by the interpreter, an op with a cold path selects 1 if it takes it and 0
// if not, which its cold path may change; its stencils select nothing they don't
// themselves, as JIT code taking the way on after an optimistic op needs no
// `select` (Note [Optimistic ops]).

// Note [Exit stencils]
// ~~~~~~~~~~~~~~~~~~~~
// A stencil of an op with a second exit ends in `__exit1` when it takes it, and in
// `__next` when it takes exit 0 (Note [Window exits]): the choice is a branch on what
// the body computed, and the copy's jump to `__exit1` goes straight to where the JIT
// has exit 1 go, rather than the JIT code testing `select` in memory after it. A body
// ending `jcc __next; jmp __exit1` is copied ending in the inverted `jcc` to exit 1's
// way, falling through where its `become` would go. A copy between `sub rsp, 8` and
// `add rsp, 8` takes exit 1 through an `add rsp, 8` of its own (Note [Stencil
// alignment]).

// Note [Stencil alignment]
// ~~~~~~~~~~~~~~~~~~~~~~~~
// A stencil is compiled as a function, so its code assumes it was called: the
// stack is 8 past 16-aligned when it starts, a return address below it, and
// its own pushes and stack adjustments align it from there for the calls it
// makes (a cold path's out-of-line helper) and its aligned spills. Copied into
// JIT code, it starts where the stack is 16-aligned, and no call pushes a
// return address. So a body that uses the stack (`uses_stack`: it names `rsp`,
// or pushes, pops or calls) is copied between `sub rsp, 8` and `add rsp, 8`,
// which recreate the alignment it assumes; its `become`s go to the `add rsp, 8`
// (`Body::fall`). A body that doesn't use the stack doesn't depend on its
// alignment, and is copied as it is.

/// `sub rsp, 8` and `add rsp, 8`, around a body that uses the stack. See Note
/// [Stencil alignment].
const SUB_RSP_8: [u8; 4] = [0x48, 0x83, 0xec, 0x08];
const ADD_RSP_8: [u8; 4] = [0x48, 0x83, 0xc4, 0x08];

/// Whether `inst` uses the stack: names `rsp` (as a register or a memory
/// operand's base, as it can't be an index), or pushes, pops or calls. See Note
/// [Stencil alignment].
fn uses_stack(inst: &yaxpeax_x86::long_mode::Instruction) -> bool {
    use yaxpeax_x86::long_mode::{Opcode::*, Operand, RegSpec};
    if matches!(inst.opcode(), PUSH | POP | PUSHF | POPF | CALL | CALLF | ENTER | LEAVE | RETURN | RETF | IRET) {
        return true;
    }
    let sp = |r: RegSpec| [RegSpec::rsp(), RegSpec::esp(), RegSpec::sp(), RegSpec::spl()].contains(&r);
    (0..inst.operand_count()).any(|i| match inst.operand(i) {
        Operand::Register { reg } => sp(reg),
        Operand::MemDeref { base }
        | Operand::Disp { base, .. }
        | Operand::MemBaseIndexScale { base, .. }
        | Operand::MemBaseIndexScaleDisp { base, .. }
        | Operand::MemDerefMasked { base, .. }
        | Operand::DispMasked { base, .. }
        | Operand::MemBaseIndexScaleMasked { base, .. }
        | Operand::MemBaseIndexScaleDispMasked { base, .. } => sp(base),
        _ => false,
    })
}

/// A buffer of `len` bytes within ±2GiB of this binary, so rel32 references in
/// copied stencils still reach their targets (the same placement the JIT's code
/// buffer uses). The mapping hint is advisory, and another thread can take the
/// gap between reading the maps and mapping, so a buffer placed out of range is
/// retried with a fresh hint.
fn map_near(len: usize) -> Result<MutableBuffer, StencilError> {
    const ATTEMPTS: usize = 8;
    let target = __lunacy_window_anchor as *const () as usize;
    for _ in 0..ATTEMPTS {
        let buf = MutableBuffer::new_with_hint(len, near_hint(len)?).map_err(|e| StencilError::Map(e.to_string()))?;
        if target.abs_diff(buf.as_ptr() as usize) + len < 1 << 31 {
            return Ok(buf);
        }
    }
    Err(StencilError::Map(format!("{ATTEMPTS} mappings placed out of rel32 range")))
}

/// A mapping hint within ±2GiB of this binary with room for `len` bytes.
fn near_hint(len: usize) -> Result<*mut core::ffi::c_void, StencilError> {
    let target = __lunacy_window_anchor as *const () as usize;
    let len = len.next_multiple_of(4096);
    let max = 1usize << 31;
    rsprocmaps::from_path("/proc/self/maps")
        .map_err(|e| StencilError::Map(e.to_string()))?
        .map_windows(|[first, second]| {
            let (Ok(first), Ok(second)) = (first, second) else { return None };
            let start = first.address_range.end as usize;
            let gap = (second.address_range.begin as usize).saturating_sub(start);
            (gap >= len && target.abs_diff(start) + len < max).then_some(start)
        })
        .flatten()
        .next()
        .map(|start| start as *mut _)
        .ok_or_else(|| StencilError::Map("no free gap within rel32 range".into()))
}

/// Copy&patch the stencils of `ops` (each with its `SKIP`) into one executable
/// buffer near the binary: bodies concatenated (so the
/// register window falls through), then `tail`, then the shared pool of hole
/// values. Every hole is repointed at its pool slot, every reference to an op's
/// continuation at that copy's fall-through point (the next stencil), and every
/// other RIP-relative reference is re-targeted at its original absolute address.
/// The buffer is called (`enter`), so the bodies are between `sub rsp, 8` and
/// `add rsp, 8`: they start where the stack is 16-aligned, as copies in JIT code
/// do. See Note [Stencil alignment].
pub unsafe fn assemble(
    image: &Image,
    ops: &[(&dyn Window, usize)],
    tail: &[u8],
) -> Result<ExecutableBuffer, StencilError> {
    let mut code = Vec::from(SUB_RSP_8);
    let mut holes: Vec<(RipRel, u64)> = Vec::new();
    let mut relocs: Vec<RipRel> = Vec::new();
    // Each continuation reference, with its copy's fall-through offset.
    let mut nexts: Vec<(NextRef, usize)> = Vec::new();
    // Each site's record's fall-through offset and captures, and each site
    // hole's `lea` of its record. See Note [Cold stencils].
    let mut records: Vec<(usize, Captures)> = Vec::new();
    let mut record_refs: Vec<(RipRel, usize)> = Vec::new();
    // Each copy's jumps into its cold stencil, with the stencil and the record,
    // for the way into it after the tail.
    let mut colds: Vec<(Vec<RipRel>, usize, usize)> = Vec::new();
    for &(op, skip) in ops {
        let body = unsafe { stencil_body(image, op, skip, 0) }?;
        let captures = op.captures();
        let at = code.len();
        let shift = |r: RipRel| RipRel { field: r.field + at, end: r.end + at, ..r };
        code.extend_from_slice(&body.code);
        let fall = at + body.fall;
        for &(r, i) in &body.holes {
            match i {
                SITE_HOLE => record_refs.push((shift(r), records.len())),
                i => holes.push((shift(r), captures[i])),
            }
        }
        if let Some(cold) = body.cold {
            colds.push((body.colds.iter().map(|&r| shift(r)).collect(), cold, records.len()));
            records.push((fall, captures));
        }
        relocs.extend(body.relocs.iter().map(|&r| shift(r)));
        nexts.extend(body.nexts.iter().map(|n| match *n {
            NextRef::Direct(r) => (NextRef::Direct(shift(r)), fall),
            NextRef::Indirect(r) => (NextRef::Indirect(shift(r)), fall),
        }));
        // Whichever exit it takes, the checked code continues.
        nexts.extend(body.exit1s.iter().map(|&r| (NextRef::Direct(shift(r)), fall)));
    }
    code.extend_from_slice(&ADD_RSP_8);
    code.extend_from_slice(tail);
    // Each way into a cold stencil: the record's address into `cold_site`, then
    // the jump. See Note [Cold stencils].
    for (jumps, cold, record) in colds {
        let stub = code.len();
        for r in jumps {
            nexts.push((NextRef::Direct(r), stub));
        }
        code.extend_from_slice(&cold_entry());
        record_refs.push((RipRel { field: stub + 3, end: stub + 7, target: 0 }, record));
        relocs.push(RipRel { field: stub + 16, end: stub + 20, target: cold });
    }
    while code.len() % 8 != 0 {
        code.push(0xcc);
    }
    // The pool: hole values, then one slot per indirect continuation reference
    // (filled with its fall-through address once the buffer's address is known).
    let pool = code.len();
    for &(_, val) in &holes {
        code.extend_from_slice(&val.to_le_bytes());
    }
    let indirect = nexts.iter().filter(|(n, _)| matches!(n, NextRef::Indirect(_))).count();
    code.resize(code.len() + indirect * 8, 0);
    // Then the records, each followed by its captures' values.
    let mut record_at = Vec::with_capacity(records.len());
    for (_, captures) in &records {
        record_at.push(code.len());
        let displacements = (4 * captures.len()).next_multiple_of(8);
        code.resize(code.len() + 8 * EXITS + displacements + 8 * captures.len(), 0);
    }

    let map_err = |e: std::io::Error| StencilError::Map(e.to_string());
    let mut buf = map_near(code.len())?;
    buf.set_len(code.len());
    let base = buf.as_mut_ptr() as usize;
    for (i, (r, _)) in holes.iter().enumerate() {
        r.patch(&mut code, base, base + pool + i * 8)?;
    }
    let mut slot = pool + holes.len() * 8;
    for &(n, fall) in &nexts {
        match n {
            NextRef::Direct(r) => r.patch(&mut code, base, base + fall)?,
            NextRef::Indirect(r) => {
                code[slot..slot + 8].copy_from_slice(&((base + fall) as u64).to_le_bytes());
                r.patch(&mut code, base, base + slot)?;
                slot += 8;
            }
        }
    }
    for r in &relocs {
        r.patch(&mut code, base, r.target)?;
    }
    for ((fall, captures), &at) in records.iter().zip(&record_at) {
        // Whichever exit the cold path takes, the checked code continues.
        for exit in 0..EXITS {
            code[at + 8 * exit..at + 8 * exit + 8].copy_from_slice(&((base + fall) as u64).to_le_bytes());
        }
        let displacements = at + 8 * EXITS;
        let values = displacements + (4 * captures.len()).next_multiple_of(8);
        for (i, value) in captures.iter().enumerate() {
            let slot = values + 8 * i;
            code[slot..slot + 8].copy_from_slice(&value.to_le_bytes());
            let displacement = i32::try_from(slot - at).unwrap();
            code[displacements + 4 * i..displacements + 4 * i + 4].copy_from_slice(&displacement.to_le_bytes());
        }
    }
    for &(r, record) in &record_refs {
        r.patch(&mut code, base, base + record_at[record])?;
    }
    unsafe { core::ptr::copy_nonoverlapping(code.as_ptr(), buf.as_mut_ptr(), code.len()) };
    buf.make_exec().map_err(map_err)
}

/// Call assembled window code (stencil ABI) with the window `w`.
#[cfg(any(test, feature = "check_windows"))]
unsafe fn enter<'src, 'intern>(
    exec: &ExecutableBuffer,
    state: *mut RunState<'src, 'intern>,
    base: *mut LBoxed<'src, 'intern>,
    w: Regs<'src, 'intern>,
    x: [f64; WINDOW],
) {
    type L<'s, 'i> = LBoxed<'s, 'i>;
    let entry: extern "rust-preserve-none" fn(
        *mut RunState<'src, 'intern>,
        *mut L<'src, 'intern>,
        u64,
        L<'src, 'intern>, L<'src, 'intern>, L<'src, 'intern>, L<'src, 'intern>,
        L<'src, 'intern>, L<'src, 'intern>, L<'src, 'intern>, L<'src, 'intern>,
        f64, f64, f64, f64, f64, f64, f64, f64,
    ) = unsafe { core::mem::transmute(exec.ptr(dynasmrt::AssemblyOffset(0))) };
    entry(state, base, LBoxed::NUMBER_TAG, w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]);
}

/// Operand slots for an op that reads the whole window (at `SKIP` 0). Its
/// stencil never touches the stack, so the slots are arbitrary.
#[cfg(any(test, feature = "check_windows"))]
fn whole_window() -> [usize; WINDOW] {
    core::array::from_fn(|i| i)
}

/// Differential check (feature `check_windows`): every window op the interpreter
/// runs is also copy&patched and run as native code on the same operands, and
/// the results must match bit for bit. This drives the ops the specializer
/// actually emits — declared at their emit sites, so no test can name them —
/// through the real copier. An op the copier declines is skipped (logged once),
/// just as the JIT leaves it to the interpreter. It re-executes the op, so an
/// op's effects outside its window must be safe to repeat (a table set stores
/// the same value again).
#[cfg(feature = "check_windows")]
mod check {
    use super::*;
    use std::cell::RefCell;

    // Writes the window to the address in its capture (a hole), so observing the
    // result doesn't depend on `base`, which the op under test may use.
    windowed!(CheckFlush, [out: u64], [], |owner, state, base| (w0, w1, w2, w3, w4, w5, w6, w7) {
        let out = out as *mut [u64; WINDOW];
        *out = [w0, w1, w2, w3, w4, w5, w6, w7].map(|w| w.bits());
    });
    // The same of the window's XMM halves, for an op giving its outputs
    // unboxed. See Note [Unboxed doubles].
    windowed!(CheckFlushX, [out: u64], [], |owner, state, base| (f64 x0, f64 x1, f64 x2, f64 x3, f64 x4, f64 x5, f64 x6, f64 x7) {
        let out = out as *mut [u64; WINDOW];
        *out = [x0, x1, x2, x3, x4, x5, x6, x7].map(f64::to_bits);
    });

    struct Checker {
        image: Image,
        out: *mut [u64; WINDOW],
        xout: *mut [u64; WINDOW],
        /// Assembled checks, or `None` for an op the copier declined.
        programs: HashMap<(usize, Captures), Option<ExecutableBuffer>>,
    }

    thread_local! {
        static CHECKER: RefCell<Option<Checker>> = const { RefCell::new(None) };
    }

    pub(super) fn check<'src, 'intern>(
        op: &dyn Window,
        owner: &mut Owner,
        state: &mut RunState<'src, 'intern>,
        base: *mut LBoxed<'src, 'intern>,
        before: [LBoxed<'src, 'intern>; WINDOW],
        after: &[LBoxed<'src, 'intern>; WINDOW],
    ) {
        CHECKER.with_borrow_mut(|c| {
            let c = c.get_or_insert_with(|| Checker {
                image: Image::load().expect("check_windows: load this executable's image"),
                out: Box::leak(Box::new([0u64; WINDOW])),
                xout: Box::leak(Box::new([0u64; WINDOW])),
                programs: HashMap::new(),
            });
            let flush = CheckFlush::new(c.out as u64, &whole_window());
            let flushx = CheckFlushX::new(c.xout as u64, &whole_window());
            let image = &c.image;
            let program = c.programs.entry((op.stencil(0), op.captures())).or_insert_with(|| {
                match unsafe { assemble(image, &[(op, 0), (&flush, 0), (&flushx, 0)], &[0xc3]) } {
                    Ok(exec) => Some(exec),
                    // Debug builds' stencils can keep what optimized ones fold
                    // away (e.g. a jump table for an unfolded `match OP`), but an
                    // optimized stencil the copier rejects is a bug to fix.
                    Err(e) if cfg!(debug_assertions) => {
                        crate::warn!("check_windows: not checked: {e}");
                        None
                    }
                    Err(e) => panic!("check_windows: {e}"),
                }
            });
            let Some(exec) = program else { return };
            // Each register's XMM half its value unboxed, as an unboxed input's is.
            let x = before.map(|v| f64::from_bits(v.bits().wrapping_add(LBoxed::NUMBER_TAG)));
            unsafe { enter(exec, state, base, before, x) };
            // An unboxed output, boxed as the JIT boxes it.
            let (boxed, unboxed) = unsafe { (*c.out, *c.xout) };
            let outputs = (0..op.arity()).filter(|&i| op.accesses()[i].writes() && op.doubles().contains(i)).fold(0u8, |m, i| m | 1 << op.pins().register(0, i));
            let native: [u64; WINDOW] = core::array::from_fn(|i| if outputs & 1 << i != 0 { unboxed[i].wrapping_sub(LBoxed::NUMBER_TAG) } else { boxed[i] });
            let interp: [u64; WINDOW] = core::array::from_fn(|i| after[i].bits());
            assert_eq!(native, interp, "{}: copy&patched stencil disagrees with the interpreter", op.name());
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Test-local window ops, declared exactly as an emit site would.
    windowed!(TAdd, [], [], |owner, state, base| (out d, a, b) {
        *d = LBoxed::from_number(crate::unchecked_unwrap(a.as_number()) + crate::unchecked_unwrap(b.as_number()));
    });
    windowed!(TMul, [], [], |owner, state, base| (out d, a, b) {
        *d = LBoxed::from_number(crate::unchecked_unwrap(a.as_number()) * crate::unchecked_unwrap(b.as_number()));
    });
    windowed!(TAddK, [k: f64], [], |owner, state, base| (out d, a) {
        *d = LBoxed::from_number(crate::unchecked_unwrap(a.as_number()) + k);
    });
    // Flush the whole window to `base[0..WINDOW]`, to observe the result.
    windowed!(Flush, [], [], |owner, state, base| (w0, w1, w2, w3, w4, w5, w6, w7) {
        *(base as *mut [LBoxed; WINDOW]) = [w0, w1, w2, w3, w4, w5, w6, w7];
    });

    // A stencil that calls out of line, as one using a table's hash part may. The
    // call is a non-hole RIP-relative reference the copier must re-target.
    #[inline(never)]
    extern "C" fn out_of_line(x: f64) -> f64 {
        core::hint::black_box(x * 3.0 + 1.0)
    }
    windowed!(TCall, [], [], |owner, state, base| (out d, a) {
        *d = LBoxed::from_number(out_of_line(crate::unchecked_unwrap(a.as_number())));
    });

    // A branchy stencil: one arm calls out, the other doesn't, which invites the
    // compiler to duplicate the `become` onto each path.
    windowed!(TBranch, [], [], |owner, state, base| (out d, a) {
        let x = crate::unchecked_unwrap(a.as_number());
        if x < 0.0 {
            *d = LBoxed::from_number(out_of_line(x));
        } else {
            *d = LBoxed::from_number(x + 100.0);
        }
    });


    /// Run `exec` on a window starting with `values`, flushed into `out`.
    fn run(exec: &ExecutableBuffer, values: &[f64], out: &mut [LBoxed<'static, 'static>; WINDOW]) {
        let mut w = [LBoxed::NIL; WINDOW];
        for (w, &v) in w.iter_mut().zip(values) {
            *w = LBoxed::from_number(v);
        }
        unsafe { enter(exec, core::ptr::null_mut(), out.as_mut_ptr(), w, [0.0; WINDOW]) };
    }

    /// Both arms of a branchy stencil fall through to the next stencil, however
    /// many `become`s the compiler left in it.
    #[test]
    fn copy_and_patch_branches() {
        let image = Image::load().unwrap();
        let branch = TBranch::new(&[0, 0]);
        let flush = Flush::new(&whole_window());
        let exec = unsafe { assemble(&image, &[(&branch, 0), (&flush, 0)], &[0xc3]) }.unwrap();
        for (x, want) in [(-2.0, -5.0), (2.0, 102.0)] {
            let mut out = [LBoxed::NIL; WINDOW];
            run(&exec, &[0.0, x], &mut out);
            assert_eq!([out[0].as_number(), out[1].as_number()], [Some(want), Some(x)], "input {x}");
        }
    }

    /// The out-of-line call shows up in `relocations()` (directly, or through
    /// the GOT slot it calls through), and the copy still calls it correctly.
    #[test]
    fn copy_and_patch_relocates_calls() {
        let image = Image::load().unwrap();
        let call = TCall::new(&[0, 0]);
        let flush = Flush::new(&whole_window());

        let helper = out_of_line as *const () as usize;
        let body = unsafe { stencil_body(&image, &call, 0, 0) }.unwrap();
        assert!(
            body.relocations().iter().any(|r| r.target == helper
                || unsafe { (r.target as *const usize).read_unaligned() } == helper),
            "call to the helper not among {:x?}",
            body.relocations()
        );

        let exec = unsafe { assemble(&image, &[(&call, 0), (&flush, 0)], &[0xc3]) }.unwrap();
        let mut out = [LBoxed::NIL; WINDOW];
        run(&exec, &[0.0, 2.0], &mut out);
        assert_eq!([out[0].as_number(), out[1].as_number()], [Some(7.0), Some(2.0)]);
    }

    /// Copy&patch a chain shifting along the window, as a stack evaluates
    /// `(w2 + w3) * w2`, and run it on (0, 0, 3, 4, nil..): Add at 1 (w1 = w2 +
    /// w3), Mul at 0 reading that result in place (w0 = w1 * w2), AddK at 2 (w2 =
    /// w3 + 0.5, a capture/hole), then Flush. Inputs are never written.
    #[test]
    fn copy_and_patch_chain() {
        let image = Image::load().unwrap();
        let add = TAdd::new(&[1, 2, 3]);
        let mul = TMul::new(&[0, 1, 2]);
        let addk = TAddK::new(0.5, &[2, 3]);
        let flush = Flush::new(&whole_window());
        let ops: [(&dyn Window, usize); 4] = [(&add, 1), (&mul, 0), (&addk, 2), (&flush, 0)];
        let exec = unsafe { assemble(&image, &ops, &[0xc3]) }.unwrap();

        let mut out = [LBoxed::NIL; WINDOW];
        run(&exec, &[0.0, 0.0, 3.0, 4.0], &mut out);
        let out = out.map(|v| v.as_number());
        assert_eq!(out[..4], [Some(21.0), Some(7.0), Some(4.5), Some(4.0)]);
        assert!(out[4..].iter().all(Option::is_none));
    }

    /// At every `SKIP`, a copied stencil writes only its output: every other
    /// window register, inputs included, keeps its value.
    #[test]
    fn copy_and_patch_preserves_window() {
        let image = Image::load().unwrap();
        let add = TAdd::new(&[0, 1, 2]);
        let flush = Flush::new(&whole_window());
        let values: [f64; WINDOW] = core::array::from_fn(|i| 10.0 + i as f64);
        for skip in 0..=WINDOW - 3 {
            let exec = unsafe { assemble(&image, &[(&add, skip), (&flush, 0)], &[0xc3]) }.unwrap();
            let mut out = [LBoxed::NIL; WINDOW];
            run(&exec, &values, &mut out);
            let mut want = values;
            want[skip] = values[skip + 1] + values[skip + 2];
            assert_eq!(out.map(|v| v.as_number()), want.map(Some), "Add at {skip}");
        }
    }

    #[test]
    #[should_panic(expected = "two outputs write slot 10")]
    fn operands_distinct_outputs() {
        windowed!(TSwap, [], [], |owner, state, base| (a, b, out c, out d) {
            *c = b;
            *d = a;
        });
        TSwap::new(&[10, 11, 10, 10]);
    }
}
