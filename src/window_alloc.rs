//! The window allocator: which values the window's registers hold before each window op, and the
//! code that moves them there. See Note [Register window].
//!
//! The allocator itself is not implemented: every function deciding what the window holds is a
//! `todo!`, and the JIT traces regions and leaves them to the interpreter (`jit_compile`). This
//! module is the interface code generation drives it through.

use smallvec::SmallVec;

use crate::bitset::BitSet;
use crate::emitted::Emitted;
use crate::trace::{HotPath, Region, Slots};
use crate::window::{Access, Window, WINDOW};

// Note [Unboxed doubles]
// ~~~~~~~~~~~~~~~~~~~~~~
// Each window register is a pair: its general register, which holds a value
// boxed, and the XMM register of the same index, which holds a double unboxed.
// A value in the window is in one of the two, its register's form. A window op
// takes and gives each operand in one form (`Window::doubles`): the allocator
// brings a value into the form its op wants as it moves it into the op's
// operand register, unboxing or boxing it on the way. Nothing outside the JIT
// knows a value is unboxed: on the stack, and to every residual, values are
// boxed, so every edge leaving the window (a store, a flush, a snapshot's
// stores) boxes what it stores.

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

/// A residual as the allocator sees it.
pub enum Step<'a> {
    /// A window op, and the `SKIP`s it can run at.
    Window(Framed<'a>, SmallVec<[usize; WINDOW]>),
    /// A window op copying its first operand to its second, and the `SKIP`s it can run at.
    Move(Framed<'a>, SmallVec<[usize; WINDOW]>),
    /// An emitted op. See Note [Emitted ops].
    Emitted(Framed<'a>),
    /// Any other residual.
    Other,
}

/// What the window's registers hold at a point of the code: the values in each register and their
/// forms, and which of them are dirty.
#[derive(Debug, Clone, Default)]
pub struct Cache;

impl std::fmt::Display for Cache {
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        todo!("the window allocator")
    }
}

impl Cache {
    /// The code that fills this window from the stack, for code entering it from the interpreter.
    pub fn loads(&self) -> SmallVec<[Emit; 16]> {
        todo!("the window allocator")
    }

    /// The stores that bring every dirty value's stack homes up to date. The window keeps its
    /// values.
    pub fn stores(&self) -> SmallVec<[Emit; WINDOW]> {
        todo!("the window allocator")
    }

    /// The code that leaves this window for code entered with `to`.
    pub fn transfer(&self, _to: &Cache) -> SmallVec<[Emit; 16]> {
        todo!("the window allocator")
    }

    /// The slots naming the values its registers hold.
    pub fn slots(&self) -> Slots {
        todo!("the window allocator")
    }

    /// The slots it has dirty.
    pub fn dirty(&self) -> Slots {
        todo!("the window allocator")
    }
}

/// The allocation of one block of a region.
pub struct BlockPlan;

impl BlockPlan {
    /// The window the block is entered with.
    pub fn entry_window(&self) -> Cache {
        todo!("the window allocator")
    }
}

/// Allocate the window of each block of `region`, whose residuals are `steps`, along `traces`,
/// which `hot` describes, the region entered with the window `entered`.
pub fn plan(_region: &Region, _traces: &[Vec<usize>], _hot: &HotPath, _steps: &[Vec<Step>], _entered: &Cache) -> Vec<BlockPlan> {
    todo!("the window allocator")
}

/// The code of one block's window as its plan allocates it, residual by residual.
pub struct WindowAlloc;

impl WindowAlloc {
    /// Start the block planned by `plan`, entered with `window`.
    pub fn entering(_plan: &BlockPlan, _window: Cache) -> Self {
        todo!("the window allocator")
    }

    /// What the window holds now.
    pub fn cache(&self) -> &Cache {
        todo!("the window allocator")
    }

    /// Go on to the block's residual `off`.
    pub fn at(&mut self, _off: usize) {
        todo!("the window allocator")
    }

    /// Whether no register holds a value.
    pub fn is_empty(&self) -> bool {
        todo!("the window allocator")
    }

    /// The current residual, a window op: the code moving its inputs into place and running it.
    pub fn op(&mut self, _op: &Framed) -> SmallVec<[Emit; 16]> {
        todo!("the window allocator")
    }

    /// The current residual, an emitted op: its operands' registers, and the code moving its
    /// inputs there and running it. See Note [Emitted ops].
    pub fn emitted(&mut self, _op: &Framed) -> (SmallVec<[usize; WINDOW]>, SmallVec<[Emit; 16]>) {
        todo!("the window allocator")
    }

    /// The register half holding `slot`'s current value, if any.
    pub fn register_of(&self, _slot: usize) -> Option<Loc> {
        todo!("the window allocator")
    }

    /// The stores that bring every dirty value's stack homes up to date, for a path leaving the
    /// window. The window keeps its values for the other paths.
    pub fn stores(&self) -> SmallVec<[Emit; WINDOW]> {
        todo!("the window allocator")
    }

    /// Store the dirty values of `slots`, which keep their registers, so that their stack homes
    /// are current for an op reading them there. See Note [Window memory].
    pub fn clean(&mut self, _slots: &Slots) -> SmallVec<[Emit; WINDOW]> {
        todo!("the window allocator")
    }

    /// Store every dirty value and empty the window, for a residual that may read or write any
    /// stack slot.
    pub fn flush(&mut self) -> SmallVec<[Emit; WINDOW]> {
        todo!("the window allocator")
    }
}
