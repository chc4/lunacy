#![allow(unused_variables, unused_assignments, unused)]

use std::borrow::Cow;
use std::collections::{HashMap, VecDeque};
use std::ops::{Coroutine, CoroutineState, Deref};
use std::pin::Pin;
use std::rc::Rc;
use std::cell::{Cell, RefCell};

use crate::vm::{CallstackEntry, HashWitness, NClosure, NativeFunc, Opcode, Location, Return, Upvalue};
use crate::classes::{ClassFact, Label, Loc, Root, Target};
use qcell::{LCell, LCellOwner};
use crate::{Owner, TLCell, TlcOwner};
use crate::vm::{Tc, Vm};
use crate::vm::{BlockId, HashRef, PackedHref, Place};
use crate::vm::{LClosure, LProto};
use crate::vm::{LValue, LType, Number, Table, FVec, LBoxed, LCanon, IStr};
use crate::lboxed::is_integer;
use crate::vm::{InstructionDecode, Unpacker};
use crate::vm::RunState;
use crate::vm::LConstant;
use crate::vm::InternedHasher;
use crate::chunk::Constant;
use crate::chunk::Instruction;
use crate::window::{windowed, Access, Window};
// The native code generator (`JitContext`) and its per-block `JitInfo` (dynasm
// buffer + hotness tiering) are only needed with the `jit` feature.
#[cfg(feature = "jit")]
use crate::jit::{JitInfo, JitContext};
use crate::gc::{Mark, Heap, GcCtx};

use crate::{debug, info, warn};
use smallvec::SmallVec;

use crate::generators::*;

impl<'src, 'intern> LValue<'src, 'intern> {
    /// Get the LType of an observed value
    pub fn typeof_(&self) -> LType {
        match self {
            LValue::Integer(_) => LType::Integer,
            LValue::Double(_) => LType::Double,
            LValue::InternedString(_) | LValue::OwnedString(_) => LType::String,
            LValue::Table(t) => LType::Table,
            LValue::LClosure(_) | LValue::NClosure(_) => LType::Closure,
            LValue::Nil => LType::Nil,
            LValue::Bool(_) => LType::Bool,
            LValue::Userdata(_) => LType::Userdata,
        }
    }

    /// Get the CType of an observed value: this may have more precise information, such as
    /// specialized call targets for functions.
    pub fn ctypeof_(&self, owner: &Owner) -> CType {
        match self {
            LValue::NClosure(c) => CType::NativeFunction(c.clone()),
            LValue::LClosure(c) => CType::LuaFunction(c.ro(owner).prototype.cast()),
            x => CType::Type(x.typeof_()),
        }

    }
}

#[derive(Debug)]
pub struct Block {
    pub instructions: Vec<Residual>,
    /// The bytecode PC the block starts at, or the PC a
    /// block starting inside an instruction belongs to.
    pub pc: Pc,
    /// Whether the block may have allocated since its last GC safepoint, which
    /// it then gets at its end. See Note [Block safepoints].
    allocates: bool,
    /// A version of a pc's context, which jumps to it enter. See Note [Version
    /// compatibility].
    context: Option<Rc<Context>>,
    /// The upvalue cells holding their upvalue's value whenever the block is entered, by
    /// `cell` index: every cell where its context isn't known. See Note [Upvalue cells].
    pub cells: u32,
    /// The promoted values its context has, which the JIT's notes show. See Note [Promoted values].
    pub promoted: SmallVec<[(Pc, i32); 2]>,
    /// The function whose code it is, which needn't be the running frame's: an inlined call's
    /// frame isn't made until something observes it. See Note [Inlined frames].
    pub proto: usize,
    #[cfg(feature = "jit")]
    pub jit_info: JitInfo,
    /// Times the interpreter entered the block, shown by `dump`.
    #[cfg(feature = "graph")]
    pub entered: u64,
}

// Note [Block safepoints]
// ~~~~~~~~~~~~~~~~~~~~~~~
// The collector steps only at safepoints (`Residual::GC`), so any code that allocates must reach
// one, or a loop allocating only there never collects. Emitter coroutines say an operation
// allocates with `YieldOp::CollectGarbage`; native calls are pessimistically considered to
// allocate as well. Known Lua call target aren't required to be considered allocations, because
// the target function will itself have ran its own safepoint before returning.
// Requiring GC doesn't immediately emit a safepoint but instead marks the block, which gets one
// safepoint before any exit. This allows multiple GC-requiring operations inside one block to only
// require a single safepoint, which is an optimization as each safepoint requires flushing the
// JIT's register window, and a block's allocations are few enough to wait for its end.

impl Block {
    fn new(pc: Pc) -> Self {
        Self {
            instructions: vec![],
            pc,
            allocates: false,
            context: None,
            cells: u32::MAX,
            promoted: SmallVec::new(),
            proto: 0,
            #[cfg(feature = "jit")]
            jit_info: JitInfo::new(),
            #[cfg(feature = "graph")]
            entered: 0,
        }
    }
}

// With feature `unreachable`, `unreachable!` is unchecked. Its message is unused.
#[cfg(feature = "unreachable")]
#[macro_export]
macro_rules! unreachable {
    ($($message:tt)*) => { unsafe { core::hint::unreachable_unchecked() } }
}

#[derive(Clone)]
pub struct ResidualExec {
    pub name: &'static str,
    pub body: Rc<dyn for <'a, 'b, 'src, 'intern> Fn(&mut Owner, &'b mut RunState<'src, 'intern>)>,
    pub template: Option<Rc<dyn Fn()->()>>,
    /// The slots it writes, if it says: else any. See Note [Fragile information].
    pub writes: Option<Vec<usize>>,
    /// Whether it reads the frame it runs in past its slots: its closure, the callstack, or the
    /// top. See Note [Inlined frames].
    pub frame: bool,
}

/// A residual as the graph and window dumps label it.
impl std::fmt::Display for Residual {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Residual::Guard { idx, expected } => write!(f, "guard({}, {})", idx, expected),
            Residual::NumericGuard { idx, expected } => write!(f, "numeric_guard({}, {})", idx, expected),
            Residual::NativeGuard { idx, ptr } => write!(f, "native_guard({}, {:p})", idx, *ptr),
            Residual::LuaGuard { idx, ptr } => write!(f, "lua_guard({}, {:p})", idx, *ptr),
            Residual::Exec(ResidualExec { name, .. }) => write!(f, "exec({})", name),
            Residual::ExecWindow(w) => write!(f, "window({})", window_label(&**w)),
            Residual::Emit(op) => write!(f, "emit({})", &**op),
            Residual::GuardDynamic(w) => write!(f, "guard_dynamic({})", window_label(&**w)),
            Residual::Jump(target) => write!(f, "jump({})", target.0),
            Residual::PatchableJump(target) => write!(f, "patchable_jump({})", target.0),
            Residual::Call { a, b, c } => write!(f, "call({}, {}, {})", a, b, c),
            Residual::Arrive { a, c } => write!(f, "arrive({}, {})", a, c),
            Residual::ReturnedFrom(from) => write!(f, "returned({}, {:#x})", from & UNKNOWN_RETURN as u64, (from & 0xffff_ffff) >> crate::vm::EFFECTS_SHIFT),
            Residual::Arrived { a, c, returned } => write!(f, "arrived({}, {}, {})", a, c, returned),
            Residual::NativeCall { nf, a, b, c } => write!(f, "ncall({:p}, {}, {}, {})", nf, a, b, c),
            Residual::LuaCall { entry: CallEntry::Block(block), a, b, c, .. } => write!(f, "lcall({}, {}, {}, {})", block.0, a, b, c),
            Residual::LuaCall { entry: CallEntry::Context(_), a, b, c, .. } => write!(f, "lcall(?, {}, {}, {})", a, b, c),
            Residual::TailCall { entry: CallEntry::Block(block), a, b, .. } => write!(f, "tcall({}, {}, {})", block.0, a, b),
            Residual::TailCall { entry: CallEntry::Context(_), a, b, .. } => write!(f, "tcall(?, {}, {})", a, b),
            Residual::HashGuard { tab, href, expected, .. } => write!(f, "hguard({}, {:?}, {})", tab, href, expected),
            Residual::GuardWitness { href, expected } => write!(f, "guard_witness({:?}, {})", href, expected),
            Residual::Thunk(_) => write!(f, "thunk"),
            Residual::Tripped(of) => write!(f, "tripped({of:?})"),
            Residual::Select(targets) => write!(f, "select"),
            Residual::Branch { .. } => write!(f, "branch"),
            Residual::Ret(..) => write!(f, "ret"),
            Residual::Inline { a, b, .. } => write!(f, "inline({}, {})", a, b),
            Residual::InlineReturn { a, b, .. } => write!(f, "inline_ret({}, {})", a, b),
            Residual::Uninline { entry, .. } => write!(f, "uninline({})", entry.0),
            Residual::Enter(by) => write!(f, "enter({by})"),
            Residual::Leave(by) => write!(f, "leave({by})"),
            Residual::GC => write!(f, "gc"),
        }
    }
}

/// A window op and its operands, as the dumps label it.
fn window_label(w: &dyn Window) -> String {
    let operands = w.operands().iter().zip(w.accesses()).map(|(slot, access)| match access {
        Access::Read => format!(", {}", *slot as isize),
        Access::Write => format!(", out {}", *slot as isize),
        Access::Update => format!(", inout {}", *slot as isize),
    });
    format!("{}{}", w.name(), operands.collect::<String>())
}

impl ResidualExec {
    pub fn new(name: &'static str, body: Rc<dyn for <'a, 'b, 'src, 'intern> Fn(&mut Owner, &'b mut RunState<'src, 'intern>)>) -> Self {
        Self { name, body, template: None, writes: None, frame: false }
    }

    /// One reading the frame it runs in past its slots. See `frame`.
    pub fn framed(name: &'static str, body: Rc<dyn for <'a, 'b, 'src, 'intern> Fn(&mut Owner, &'b mut RunState<'src, 'intern>)>) -> Self {
        Self { frame: true, ..Self::new(name, body) }
    }

    /// It, saying it writes only the slots `slots`.
    pub fn writing(mut self, slots: &[usize]) -> Self {
        self.writes = Some(slots.to_vec());
        self
    }
}

impl std::fmt::Debug for ResidualExec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "exec({}, {:p})", self.name, self.body.as_ref() as &_ as *const _ as *const ())
    }
}

#[derive(Clone, Debug)]
pub enum CallTarget {
    Dynamic(usize, usize, usize),
    Concrete(Pc),
}

/// A native's generator, of an opcode's generator's type, boxed: a native's call is compiled by
/// it as an opcode is by its own. See Note [Native generators].
pub trait NativeGen: Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Unpin {
    fn clone_box(&self) -> Box<dyn NativeGen>;
}

impl<C: Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin + 'static> NativeGen for C {
    fn clone_box(&self) -> Box<dyn NativeGen> {
        Box::new(self.clone())
    }
}

// For any lifetime, as a coroutine holding one across a yield needs.
impl<'a> Clone for Box<dyn NativeGen + 'a> {
    fn clone(&self) -> Self {
        (**self).clone_box()
    }
}

/// A native's generator for its call CALL A B C, given the native itself, for a call of it the
/// generator lays out as any native's (`YieldOp::NativeCall`).
pub type NativeGenerator = fn(crate::vm::NClosure, usize, usize, usize) -> Box<dyn NativeGen>;

#[derive(Clone, Debug)]
pub enum YieldOp {
    Typeof(usize), // Resumed with the type of STACK[idx]
    TypeofRk(usize), // Resumed with the type of STACK[idx] or CONSTANT[idx]
    TypeofK(usize), // Resumed with the type of CONSTANT[idx], for an index too wide for an rk
    IntegerK(usize), // Resumed with the value of CONSTANT[idx] as an Integer
    IntegralK(usize), // Resumed with Matched if CONSTANT[idx] is a number an i32 holds exactly,
                      // which a typed op may take as an integer. See Note [Integers]
    NumberK(usize), // Resumed with the value of CONSTANT[idx] as a Number
    BoxedK(usize), // Resumed with the value of CONSTANT[idx], as its Boxed bits
    GetBlock(Pc), // Resumed with the BlockId for calling the given PC with the current types
    GetBlockKeeping(Pc, usize), // As GetBlock, the jump keeping STACK[idx]'s type, which the
                                // instruction jumping wrote
    NativeWindowArgs(usize, usize, usize), // For CALL A B C: resumed with WindowArgs if STACK[A] is
                                           // a native with a window op for the call, else Failed.
                                           // See Note [Native windows]

    Guard(usize, LType), // Resumed with either Matched or Failed if STACK[idx] has the expected
                         // representation
    GuardRk(usize, LType), // Resumed with either Matched or Failed if STACK[idx] or CONSTANT[idx]
                           // has the expected representation
    GuardCType(usize, CType), // Resumed with either Matched or Failed if STACK[idx] or
                              // CONSTANT[idx] is of the expected CType
    GuardDynamic(Rc<dyn Window>), // Resumed with Matched or Failed as the test op passes or fails.
                                  // See Note [Dynamic guards]
    Promote(usize), // Resumed with Integer(v) where STACK[idx], an integer, is guarded equal to v,
                    // the path then promoting v, or Failed where it isn't. See Note [Promoted values]
    OptimisticExec(Rc<dyn Window>), // An op with a cold path, which selects 0 on its hot path and
                                    // 1 on its cold. Resumed with Matched on the hot path, and
                                    // Failed on the cold. See Note [Optimistic ops]
    OptimisticEmit(Rc<dyn crate::emitted::Emitted>), // `OptimisticExec` of an emitted op. See Note
                                                    // [Emitted ops]
    Decided(bool), // A guard whose outcome is known, emitting nothing: steps the SubPc as a guard
                   // with that outcome does, for a way meeting ones that take it. Resumed with
                   // Matched or Failed. See Note [Subblocks]

    Exec(ResidualExec), // Emit a residual operation that will be executed
    ExecWindow(Rc<dyn Window>), // Emit a copy&patch window op. See Note [Register window].
    Emit(Rc<dyn crate::emitted::Emitted>), // An op on the window whose code the JIT emits itself.
                                           // See Note [Emitted ops]
    Jump(BlockId), // Emit a jump to the given BlockId
    Call(CallTarget), // Call a block target.
    CallResume(CallTarget), // Call, and then resumed with Start, once the call's results arrive.
    Select(Vec<(&'static str, BlockId)>), // Emit a jump to one of several branches, based on
                                      // `state.select` at runtime

    SetTypes(Vec<(usize, LType)>), // Inform the executor that STACK[idx] = type for each entry
    SetCTypes(Vec<(usize, CType)>), // Inform the executor that STACK[idx] = type for each entry
    Narrow(usize), // Resumed with Matched if STACK[idx] is, or is narrowed to, an integer, else
                   // Failed. See Note [Narrowing]
    WidenConstant(usize), // STACK[idx] is widened to a double if a fact says it holds a
                          // whole constant, else left as it is. See Note [Widening]
    EncodeK(usize, usize), // STACK[idx] is about to be loaded with CONSTANT[k]: resumed with
                           // the double type to load a whole one as a double, Failed as an
                           // integer whose fact isn't introduced, else as an integer. See
                           // Note [Contraction]
    HoldsK(usize, usize), // STACK[idx] was just loaded with CONSTANT[k]. See Note [Widening]
    Versions, // Resumed with Integer, once the code runs: the most versions the running function
              // has at the point of a version the code is reached from. See `jit.versions` in
              // `library`
    Encoding(Fits), // An optimistic integer op is about to be laid out, whose result fits for the
                    // values its operands have if the test does: resumed, once the op first runs,
                    // with the double type to compute it in the double encoding instead, else with
                    // the integer one. See Note [Optimistic ops]
    Clobber(usize), // Inform the executor that every STACK[idx] from idx up is of unknown type
    NativeCall { nf: crate::vm::NClosure, a: usize, b: usize, c: usize }, // Emit a call of a native, its results from STACK[a] on of unknown type. See Note [Native generators].
    ArrayKind(usize), // Resumed with the kind of STACK[idx]'s array part as a Type if the context
                      // knows it, else Failed. See Note [Array kinds]
    IsElementOf(usize, usize), // Resumed with Matched if STACK[a] was loaded from STACK[b]'s array
                               // part, else Failed. See Note [Array kinds]
    ArrayType(usize, Root), // Inform the executor that STACK[a] was loaded from the array part
                            // of the table in a root (as `Subject` answered before the load): its
                            // type is the array's kind, if known. See Note [Array kinds]
    Subject(usize), // Resumed with Subject: the upvalue STACK[idx] holds the value of, if the
                    // context knows, else another place holding it, else the slot. See Note
                    // [Upvalue paths]
    FieldType(usize, HashRef), // Inform the executor that STACK[idx]'s type is the same as an HREF's field.
                               // See Note [Field types]
    LoadGlobal(usize, usize), // STACK[idx] was just loaded with global CONSTANT[k]. See Note [Field facts]
    LoadUpvalue(usize, usize), // Infrom the executor that STACK[idx]'s type is the same as an UPVALUE[b].
                               // See Note [Fragile information]
    CellHolds(usize, usize), // The upvalue cell CELL now holds what STACK[idx] does. See Note
                             // [Upvalue cells]
    Reach(Root), // Resumed with Reach, the most direct way to read what ROOT holds. See Note
                 // [Reaching values]
    UpvalueCell(usize), // Resumed with UPVALUE[idx]'s cell, and whether it holds the value, as
                        // Cell; else Failed, if it has none. See Note [Upvalue cells]
    Captures(usize, Vec<(Opcode, usize)>), // Inform the executor that the closure in STACK[a]
                                           // captured these upvalues, as CLOSURE's pseudo-
                                           // instructions name them. See Note [Upvalue paths]
    Close(usize), // Inform the executor that the upvalues open into STACK[a] and up are closed.
                  // See Note [Upvalue paths]
    UpvalueHolds(usize, usize), // Inform the executor that UpValue[a] holds STACK[b]'s value. See
                                // Note [Upvalue paths]
    Copy(usize, usize), // Inform the executor that STACK[a] holds STACK[b]'s value. See Note
                        // [Value classes]
    Effect(Effect), // An effect on fragile information the residuals yielded don't show. See
                    // Note [Fragile information]

    HashKey(usize, usize, bool), // Looks up or allocates an HREF for STACK[idx][key]; down its `__index` chain if true (a load). See Note [Table metatables]
                                 // A load of a table's field may be resumed with FieldLoad instead.
                                 // See Note [Single-use hash keys]
    FieldKey(usize, usize), // Resumed with Field: whether STACK[idx]'s table lacks constant string
                            // KEY's field when the load first runs. See Note [Single-use hash keys]
    HashKeyNamed(usize, LConstant<'static, 'static>, bool), // `HashKey` of a key known by its value
    MetaKey(usize, &'static [u8]), // Resumed with HashRef: the hash key of metamethod NAME in the
                                   // metatable of STACK[idx]'s table, and its field's type; else
                                   // Failed, the table has none. See Note [Arithmetic metamethods]
    Reserve(usize), // Resumed with Integer, once the code runs: the first of N slots past the running
                    // function's registers, holding nothing yet. See Note [Arithmetic metamethods]
    Release(usize), // The slots from STACK[idx] on, which `Reserve` gave, are no longer used
    HoldsValue(usize, usize), // Resumed with Matched if STACK[dest] holds STACK[src]'s value
                              // already, a move between them nothing
    Quotient(usize, usize, i32), // STACK[idx] was just computed as STACK[of] / by, of an integer by a
                                 // positive constant. See Note [Quotients]
    QuotientOf(usize), // Resumed with Quotient if STACK[idx] holds such a quotient of what a slot
                       // holds, else Failed. See Note [Quotients]
    Created(usize), // STACK[idx] holds a table just made, which nothing watches. See Note [Watched tables]
    Watching(usize, bool), // A watch site of STACK[idx]'s table, frozen first if the bool says so:
                           // resumed with Matched, the code after knowing which table it is,
                           // while it is watched, else Failed. See Note [Watched tables]
    FrozenElement(usize, usize), // The element of STACK[table] at RK(key), if the table is frozen and the
                                 // key known: resumed with Element, else Failed. See Note [Frozen tables]
    Discovered(usize, u64, CType, Option<i32>), // STACK[idx] holds the element `Element` resumed with.
                                                // See Note [Frozen tables]
    ValueOf(usize), // STACK[idx]'s value, if known: resumed with Boxed, else Failed
    KnownInteger(usize), // Resumed with Integer(v) if a fact says STACK[idx] holds the integer
                         // constant v, relying on it, else Failed. See Note [Widening]
    Trip(Option<usize>), // A store into STACK[idx]'s table, or with none the environment, is about
                         // to be laid out: resumed with Matched. See Note [Watched tables]
    Learn(usize), // Resumed with Keys: the string keys of STACK[idx]'s table, once the code runs. See
                  // `jit.learn` in `library`
    LearnKind(usize), // Resumed with Matched once the context knows STACK[idx]'s table's array
                      // part's kind, found out at runtime, if it is of one; else Failed
    IsMetamethod(usize), // Whether CONSTANT[k] is a metamethod's name (`METAMETHODS`): Matched, else Failed
    UpdateHashRef(HashRef, Option<LType>), // Update the type of HREF to a new type, if known
    GlobalCache(usize), // Resumed with a Cache for global CONSTANT[k]. See
                        // Note [Global caches]
    Hint(usize), // Resumed with Hint: the address of the specializer's Nth cell for the
                 // instruction's site, as long-lived as its blocks, for an op to keep what it
                 // found between its runs
    SetKeyHazards(usize), // SetHazards, for the hash keys of CONSTANT[k] only
    SetHazards(Option<usize>, Option<HashRef>), // Set optimization hazards, potentially
                                        // scoped to only information that may alias with an href,
                                        // and potentially keeping information about a specific
                                        // stack slot intact.
    CollectGarbage,
}

/// A set of slots, as bits: the first 64 inline, as a hash key is cloned with every context.
/// Sets with the same slots are equal, however many words they have.
#[derive(Debug, Clone, Default)]
pub struct SlotSet(SmallVec<[u64; 1]>);

impl SlotSet {
    /// The words up to the last one with a slot in it.
    fn words(&self) -> &[u64] {
        let len = self.0.iter().rposition(|&word| word != 0).map_or(0, |last| last + 1);
        &self.0[..len]
    }

    pub fn contains(&self, slot: usize) -> bool {
        self.0.get(slot / 64).is_some_and(|word| word & 1 << (slot % 64) != 0)
    }

    pub fn insert(&mut self, slot: usize) {
        if self.0.len() <= slot / 64 {
            self.0.resize(slot / 64 + 1, 0);
        }
        self.0[slot / 64] |= 1 << (slot % 64);
    }

    pub fn remove(&mut self, slot: usize) {
        if let Some(word) = self.0.get_mut(slot / 64) {
            *word &= !(1 << (slot % 64));
        }
    }

    pub fn clear(&mut self) {
        self.0.clear();
    }

    /// Keep only the slots `other` has too.
    pub fn intersect_with(&mut self, other: &SlotSet) {
        for (i, word) in self.0.iter_mut().enumerate() {
            *word &= other.0.get(i).copied().unwrap_or(0);
        }
    }

    /// Whether `other` has every slot this has.
    pub fn is_subset(&self, other: &SlotSet) -> bool {
        self.0.iter().enumerate().all(|(i, &word)| word & !other.0.get(i).copied().unwrap_or(0) == 0)
    }

    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(i, &word)| (0..64).filter(move |bit| word & 1 << bit != 0).map(move |bit| i * 64 + bit))
    }
}

impl FromIterator<usize> for SlotSet {
    fn from_iter<I: IntoIterator<Item = usize>>(slots: I) -> Self {
        let mut set = SlotSet::default();
        for slot in slots {
            set.insert(slot);
        }
        set
    }
}

impl PartialEq for SlotSet {
    fn eq(&self, other: &Self) -> bool {
        self.words() == other.words()
    }
}

impl Eq for SlotSet {}

impl std::hash::Hash for SlotSet {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.words().hash(state)
    }
}

#[cfg(test)]
mod slot_set_tests {
    use super::SlotSet;
    use std::hash::{BuildHasher, Hash};

    fn hash(set: &SlotSet) -> u64 {
        rustc_hash::FxBuildHasher.hash_one(set)
    }

    #[test]
    fn a_slot_set_is_its_slots() {
        let mut far: SlotSet = [3, 70, 130].into_iter().collect();
        assert!(far.contains(3) && far.contains(70) && far.contains(130) && !far.contains(4) && !far.contains(200));
        assert_eq!(far.iter().collect::<Vec<_>>(), vec![3, 70, 130]);
        far.remove(70);
        far.remove(130);
        let near: SlotSet = [3].into_iter().collect();
        assert_eq!(far, near, "emptied words count for nothing");
        assert_eq!(hash(&far), hash(&near));
        assert!(near.is_subset(&far) && SlotSet::default().is_subset(&near) && !near.is_subset(&SlotSet::default()));
        let mut both: SlotSet = [3, 9, 100].into_iter().collect();
        both.intersect_with(&[9, 100, 101].into_iter().collect());
        assert_eq!(both, [9, 100].into_iter().collect());
        both.clear();
        assert_eq!(both, SlotSet::default());
    }
}

#[derive(Debug, Clone)]
pub struct HashKey<'src, 'intern> {
    /// The slot of the table the key is in.
    pub idx: usize,
    pub key: LConstant<'src, 'intern>,
    /// Its field's type: a representation, `Number`, or `Unknown` if it isn't
    /// stable; `None` if the index is free. A shape or a function's identity
    /// describes a register, not a field. See Note [Field types].
    pub known_type: Option<CType>,
    /// The slots access through which is already checked for aliasing, so it needs no epoch
    /// check.
    pub hazards: SlotSet,
    /// Where the table its field is in comes from: `idx`'s register, or down
    /// that register's table's `__index` chain. See Note [Table metatables].
    pub place: Place,
    /// For a key its table lacks, or has nil, found down the table's `__index`
    /// chain: the hash key it's found at. See Note [Table metatables].
    pub chain: Option<HashRef>,
    /// Its table was found without the key. It has no witness, so it is checked by looking for
    /// the key again. See Note [Table metatables].
    pub missing: bool,
    /// The number of the hash key's creation, which the trace names its uses by. It isn't part of
    /// what a version knows.
    #[cfg(feature = "tracing")]
    pub origin: u64,
    /// Where an integer field type was found, which a store making the field a double
    /// contracts. See Note [Field types].
    pub origins: FieldOrigins,
    /// The accesses that made it, rebuilt as field loads if it is forgotten before any other
    /// access uses it. See Note [Single-use hash keys].
    pub made: FieldOrigins,
}

/// A hash key's integer type's origins, if any: where it came from, not what it says, so not
/// part of the hash key's equality. See Note [Contraction].
#[derive(Clone, Default)]
pub struct FieldOrigins(pub Option<Origins>);

impl std::fmt::Debug for FieldOrigins {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", if self.0.is_some() { "origins" } else { "-" })
    }
}

impl PartialEq for HashKey<'_, '_> {
    fn eq(&self, other: &Self) -> bool {
        (self.idx, &self.key, &self.known_type, &self.hazards, self.place, self.chain, self.missing)
            == (other.idx, &other.key, &other.known_type, &other.hazards, other.place, other.chain, other.missing)
    }
}

impl Eq for HashKey<'_, '_> {}

impl std::hash::Hash for HashKey<'_, '_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self.idx, &self.key, &self.known_type, &self.hazards, self.place, self.chain, self.missing).hash(state)
    }
}

/// The slot a hash key of a frame an inlined callee is inlined into is in, as the callee sees it:
/// past any of its own. See Note [Inlined calls].
const OUTER: usize = usize::MAX;

/// How many `__index` hops down a table's chain a hash key's field can be.
/// See Note [Table metatables].
const MAX_CHAIN: usize = 3;

impl<'src, 'intern> HashKey<'src, 'intern> {
    fn tostring(&self, owner: &Owner) -> String {
        if self.orphan() {
            return "free".to_string();
        }
        // A keyless one witnesses its table. See Note [Arithmetic metamethods].
        let name = match &self.key {
            crate::chunk::Constant::Nil => "table".to_string(),
            key => {
                let lv: LValue = key.into();
                String::from_utf8_lossy(lv.as_string_nolock().unwrap().as_slice()).replace("\0", "")
            },
        };
        // The slots accesses through which are checked, if any.
        let checked: Vec<String> = self.hazards.iter().map(|slot| slot.to_string()).collect();
        format!("hkey({}, {}{})",
            name,
            self.known_type.as_ref().map_or("free".to_string(), |t| t.to_string()),
            if checked.is_empty() { String::new() } else { format!(", checked {}", checked.join(" ")) })
    }

    /// A new hash key, its index reserved until its href thunk finds its type.
    fn new(idx: usize, key: LConstant<'src, 'intern>) -> Self {
        HashKey {
            idx, key, known_type: None, hazards: Default::default(), place: Place::Register, chain: None, missing: false, origins: FieldOrigins::default(), made: FieldOrigins::default(),
            #[cfg(feature = "tracing")]
            origin: 0,
        }
    }

    /// Whether access through slot `at` needs no epoch check.
    fn checked(&self, at: usize) -> bool {
        self.hazards.contains(at)
    }

    /// Record that access through slot `at` needs no epoch check.
    fn check(&mut self, at: usize) {
        self.hazards.insert(at);
    }

    /// Make every access check the epoch again.
    fn clear_checks(&mut self) {
        self.hazards.clear();
    }

    /// Whether this index is free for a new hash key. See Note [Field types].
    fn orphan(&self) -> bool {
        self.known_type.is_none()
    }

    /// A free index, as every free index is: what the hash key there was tells nothing. See
    /// Note [Version compatibility].
    fn free() -> Self {
        HashKey {
            idx: OUTER, key: crate::chunk::Constant::Nil, known_type: None, hazards: SlotSet::default(), place: Place::Register, chain: None, missing: false, origins: FieldOrigins::default(), made: FieldOrigins::default(),
            #[cfg(feature = "tracing")]
            origin: 0,
        }
    }

    /// Whether blocks compiled knowing `self` are correct for a context with
    /// `other` at the same index. See Note [Version compatibility].
    fn accepts(&self, other: &Self) -> bool {
        self.idx == other.idx
            && self.key == other.key
            && self.place == other.place
            && self.chain == other.chain
            && match (&self.known_type, &other.known_type) {
                (Some(mine), Some(theirs)) => mine.accepts(theirs),
                (mine, theirs) => mine == theirs,
            }
            && self.hazards.is_subset(&other.hazards)
    }
}


/// Settle what `ctx` knows, copying it only if a change left it unsettled. See Note [Value
/// classes].
fn settle(ctx: &mut Rc<Context>) {
    if ctx.values.unsettled() {
        Rc::make_mut(ctx).values.settle();
    }
}

/// Whether what a generator yielded only changes the context, or asks of a place, so its context
/// can stay unsettled. See Note [Value classes].
fn changes_only(state: &CoroutineState<YieldOp, ResumeArg>) -> bool {
    match state {
        CoroutineState::Yielded(YieldOp::Exec(func)) => !func.frame,
        CoroutineState::Yielded(YieldOp::ExecWindow(w)) => !w.closure(),
        CoroutineState::Yielded(op) => matches!(op, YieldOp::Emit(_) | YieldOp::Effect(_) | YieldOp::SetTypes(_)
            | YieldOp::SetCTypes(_) | YieldOp::Copy(..) | YieldOp::Clobber(_) | YieldOp::Created(_) | YieldOp::Quotient(..)),
        CoroutineState::Complete(_) => false,
    }
}

/// Where compiling an instruction went on to, if it went on: the next instruction, in what context,
/// what its generator returned, and the block it goes on in.
pub type Compiled = Option<(Pc, Rc<Context>, ResumeArg, BlockId)>;

/// Whether an integer op's result fits the integer encoding for the values its operands have.
/// See Note [Optimistic ops].
#[derive(Clone)]
pub struct Fits(pub Rc<dyn Fn(&RunState) -> bool>);

impl std::fmt::Debug for Fits {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("fits")
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum ResumeArg {
    Subject(Root),
    Start,
    Matched,
    MatchedConst(usize),
    Failed,
    Type(CType),
    BlockId(BlockId),
    HashRef(HashRef, CType),
    Integer(i32),
    Number(f64),
    Boxed(u64),
    /// A frozen table's element: boxed, its type, and its value if an integer. See Note [Frozen
    /// tables].
    Element(u64, CType, Option<i32>),
    /// See Note [Global caches].
    Cache(*const GlobalCache),
    Hint(*const Cell<usize>),
    /// The end of a call's arguments, and the type its native's window op
    /// assumes they have.
    WindowArgs(usize, CType),
    /// An upvalue's cell, and whether it holds the upvalue's value. See Note [Upvalue cells].
    Cell(usize, bool),
    /// A table's string keys. See `jit.learn` in `library`.
    Keys(Rc<[LConstant<'static, 'static>]>),
    /// The slot holding the integer a value is the quotient of, and the constant. See Note
    /// [Quotients].
    Quotient(usize, i32),
    /// See Note [Reaching values].
    Reach(Reach),
    /// A load of a field with no hash key: whether its table lacked the key when it was laid out,
    /// and the key's bits and hash. See Note [Single-use hash keys].
    Field(bool, u64, u64),
    /// How a contraction rebuilt a load: as a field load with no hash key. See Note [Single-use
    /// hash keys].
    FieldLoad,
}

// Note [Reaching values]
// ~~~~~~~~~~~~~~~~~~~~~~
// A value the context knows of may have many names: the places of its eclass, and the fields of
// other values that hold it. Code reads it by the most direct name the context knows. A slot is
// best, of the frame or of one it is inlined into, since the window keeps slots in registers. A
// native the value is known to be comes next, as a constant. Then comes the code's own upvalue,
// from its cell where that holds it, else through the running closure. An inlined call's frame not
// made has no running closure, so there it is read through the callee's closure in the slot below
// the frame. Last is a field of another closure a slot holds.

/// The most direct way code reads a value. See Note [Reaching values].
#[derive(Debug, Clone, PartialEq)]
pub enum Reach {
    /// A slot holding it: of the frame, or, below its base, of a frame it is inlined into.
    Slot(isize),
    /// The native it is, boxed.
    Native(u64),
    /// The code's own upvalue `index`, from its cell. See Note [Upvalue cells].
    Cell { index: usize, cell: usize },
    /// Upvalue `index` of the closure slot `slot` holds.
    Closure { slot: isize, index: usize },
    /// The code's own upvalue `index`, through the running closure, stored into its cell if it
    /// has one.
    Upvalue { index: usize, cell: Option<usize> },
    /// Nothing the context knows reaches it.
    Unknown,
}

impl Reach {
    /// What it reaches, in the frame `state` runs, if it is a slot or an upvalue.
    fn value<'src, 'intern>(&self, owner: &Owner, state: &RunState<'src, 'intern>) -> Option<LBoxed<'src, 'intern>> {
        let slot = |slot: isize| state.vals[state.base.wrapping_add(slot as usize)];
        match *self {
            Reach::Slot(at) => Some(slot(at)),
            Reach::Cell { index, .. } | Reach::Upvalue { index, .. } => Some(state.upvalue(owner, index)),
            Reach::Closure { slot: at, index } => {
                let LValue::LClosure(clos) = slot(at).unbox() else { unreachable!("an upvalue of a closure not in its slot") };
                Some(state.upvalue_of(owner, &clos, index))
            }
            Reach::Native(_) | Reach::Unknown => None,
        }
    }
}

// Initialize hash key `at`'s witness for the table in the register. The hot path finds `key` at
// the index `at` expects, with room for the witness already made. The cold path finds the key
// wherever it is. Exit 0 if the table has the key and 1 if not. The field's type is guarded after
// exit 0 (`GuardWitness`). See Notes [Hash witnesses] and [Field types].
windowed!(writes HrefInit, [at: PackedHref, key: u64], [], |owner, state, base| (table) {
    let index = at.index();
    let hidx = state.witness_base + at.href().0 as usize;
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    let address = tab.0.to_addr();
    let hit = {
        let tab = tab.rw(owner);
        let epoch = tab.epoch;
        match tab.hash.get_index_mut(index) {
            Some((k, value)) if k.boxed().bits() == key => Some((epoch, value as *mut LBoxed<'_, '_>)),
            _ => None,
        }
    };
    match hit {
        Some((epoch, value)) if hidx < state.hash_witnesses.len() => {
            state.witness_top = state.witness_top.max(hidx + 1);
            state.hash_witnesses[hidx] = HashWitness { epoch, index, value: value.cast(), table: address };
            false
        },
        _ => true,
    }
} cold {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    href_init_slow(owner, state, tab, at, key)
});

// The witness of hash key `href` of its register's table, with no key: the table and its epoch,
// which a hash key in the table's metatable is found through. It can't fail. See Note [Arithmetic
// metamethods].
// Its cold path makes the witness's place first.
windowed!(writes HrefTable, [href: u8], [], |owner, state, base| (table) {
    let hidx = state.witness_base + href as usize;
    let placed = hidx < state.hash_witnesses.len();
    if placed {
        witness_table(owner, state, table, hidx);
    }
    !placed
} rejoin {
    let hidx = state.witness_base + href as usize;
    state.hash_witnesses.grow(hidx + 1);
    witness_table(owner, state, table, hidx);
});

/// Make witness `hidx`, of the table `table`, with no key: `HrefTable`'s.
#[inline(always)]
fn witness_table<'src, 'intern>(owner: &Owner, state: &mut RunState<'src, 'intern>, table: LBoxed<'src, 'intern>, hidx: usize) {
    let LValue::Table(tab) = table.unbox() else { unreachable!("a metatable's table") };
    state.witness_top = state.witness_top.max(hidx + 1);
    state.hash_witnesses[hidx] = HashWitness { epoch: tab.ro(owner).epoch, index: 0, value: core::ptr::null_mut(), table: tab.0.to_addr() };
}

// `HrefInit` for a hash key of a userdata, in its `__index` table, or with `META` its metatable:
// exit 0 if that has the key, populating the witness, and 1 if not, or if there is no such table.
// See Notes [Userdata fields] and [Arithmetic metamethods].
windowed!(writes select HrefInitIndex, [at: PackedHref, key: u64], [META: bool], |owner, state, base| (userdata) {
    let LValue::Userdata(u) = userdata.unbox() else { unreachable!() };
    let tab = if META { u.ro(owner).metatable().cloned() } else { u.ro(owner).index_table(owner, &state.index_key) };
    match tab {
        Some(tab) => href_init_slow(owner, state, tab, at, key),
        None => 1,
    }
});

/// Where running code finds a hash key's table. It is the hash key's `Place`, resolved against its
/// register's type and the hash keys before it. See Note [Table metatables].
#[derive(Debug, Clone, Copy, PartialEq, Eq, core::marker::ConstParamTy)]
pub enum TableAt {
    /// A table's own.
    Table,
    /// A table's metatable.
    TableMetatable,
    /// A userdata's `__index` table. See Note [Userdata fields].
    UserdataIndex,
    /// The metatable of a userdata's `__index` table.
    UserdataIndexMetatable,
    /// A userdata's own metatable.
    UserdataMetatable,
    /// The table in an `__index` hash key's field, found through its witness.
    Index,
    /// That table's metatable.
    IndexMetatable,
}

/// Call `$f` with its `TableAt` parameter set to the value of `$at`.
macro_rules! with_at {
    ($at:expr, $f:ident($($arg:expr),*)) => {
        match $at {
            TableAt::Table => $f::<{ TableAt::Table }>($($arg),*),
            TableAt::TableMetatable => $f::<{ TableAt::TableMetatable }>($($arg),*),
            TableAt::UserdataIndex => $f::<{ TableAt::UserdataIndex }>($($arg),*),
            TableAt::UserdataIndexMetatable => $f::<{ TableAt::UserdataIndexMetatable }>($($arg),*),
            TableAt::UserdataMetatable => $f::<{ TableAt::UserdataMetatable }>($($arg),*),
            TableAt::Index => $f::<{ TableAt::Index }>($($arg),*),
            TableAt::IndexMetatable => $f::<{ TableAt::IndexMetatable }>($($arg),*),
        }
    };
}

/// The table at `at`, found from the register's value `of`.
#[inline(always)]
fn register_table<'src, 'intern>(owner: &Owner, state: &RunState<'src, 'intern>, at: TableAt, of: LBoxed<'src, 'intern>) -> Option<Tc<Table<'src, 'intern>>> {
    let table = || {
        let LValue::Table(tab) = of.unbox() else { unreachable!() };
        tab
    };
    let userdata = || {
        let LValue::Userdata(u) = of.unbox() else { unreachable!() };
        u
    };
    match at {
        TableAt::Table => Some(table()),
        TableAt::TableMetatable => table().ro(owner).metatable.clone(),
        TableAt::UserdataIndex => userdata().ro(owner).index_table(owner, &state.index_key),
        TableAt::UserdataIndexMetatable => userdata().ro(owner).index_table(owner, &state.index_key)?.ro(owner).metatable.clone(),
        TableAt::UserdataMetatable => userdata().ro(owner).metatable().cloned(),
        TableAt::Index | TableAt::IndexMetatable => unreachable!(),
    }
}

/// The table at `at`, found through the field of `__index` hash key `link`. It runs only after
/// `link`'s witness is checked and its field is guarded to be a table.
#[inline(always)]
fn linked_table<'src, 'intern>(owner: &Owner, state: &RunState<'src, 'intern>, at: TableAt, link: HashRef) -> Option<Tc<Table<'src, 'intern>>> {
    let witness = state.hash_witnesses[state.witness_base + link.0 as usize];
    let LValue::Table(table) = unsafe { *witness.value.cast::<LBoxed<'src, 'intern>>() }.unbox() else { unreachable!() };
    match at {
        TableAt::Index => Some(table),
        TableAt::IndexMetatable => table.ro(owner).metatable.clone(),
        _ => unreachable!(),
    }
}

/// `HrefInit`'s hot path on `tab`. True means the cold path has to finish.
#[inline(always)]
fn href_init_at<'src, 'intern>(owner: &mut Owner, state: &mut RunState<'src, 'intern>, tab: Option<Tc<Table<'src, 'intern>>>, at: PackedHref, key: u64) -> bool {
    let (index, hidx) = (at.index(), state.witness_base + at.href().0 as usize);
    let hit = tab.and_then(|tab| {
        let address = tab.0.to_addr();
        let tab = tab.rw(owner);
        let epoch = tab.epoch;
        match tab.hash.get_index_mut(index) {
            Some((k, value)) if k.boxed().bits() == key => Some((epoch, value as *mut LBoxed<'_, '_>, address)),
            _ => None,
        }
    });
    match hit {
        Some((epoch, value, address)) if hidx < state.hash_witnesses.len() => {
            state.witness_top = state.witness_top.max(hidx + 1);
            state.hash_witnesses[hidx] = HashWitness { epoch, index, value: value.cast(), table: address };
            false
        },
        _ => true,
    }
}

// `HrefInit` in the table found through `__index` hash key `link`. Exit 0 if the table has the key
// and 1 if not. See Note [Table metatables].
windowed!(writes HrefInitAt, [at: PackedHref, key: u64, link: HashRef], [AT: TableAt], |owner, state, base| () {
    let tab = linked_table(owner, state, AT, link);
    href_init_at(owner, state, tab, at, key)
} cold {
    match linked_table(owner, state, AT, link) {
        Some(tab) => href_init_slow(owner, state, tab, at, key),
        None => 1,
    }
});

/// Whether `tab` lacks the key with bits `key` and hash `hash`.
#[inline(always)]
fn lacks(owner: &Owner, tab: &Tc<Table<'_, '_>>, key: u64, hash: u64) -> bool {
    tab.ro(owner).hash.find(hash, |k| k.boxed().bits() == key).is_none()
}

/// A constant key's bits, and its hash as a table's hash part hashes it.
fn key_hash(key: &LConstant<'_, '_>) -> (u64, u64) {
    let key = LCanon::constant(key);
    (key.boxed().bits(), std::hash::BuildHasher::hash_one(&crate::vm::InternedHasher::default(), key))
}

/// `HrefInit`'s cold path: the key isn't at `index`, or the witness's place isn't there yet,
/// which it makes. Exit 0 if `tab` has the key, populating the witness, and 1 if not.
/// `rust-cold` (LLVM's `preserve_most`), so the cold stencil calling it with its window live
/// needn't save the window around the call.
extern "rust-cold" fn href_init_slow<'src, 'intern>(owner: &mut Owner, state: &mut RunState<'src, 'intern>, tab: Tc<Table<'src, 'intern>>, at: PackedHref, key: u64) -> usize {
    let index = at.index();
    let hidx = state.witness_base + at.href().0 as usize;
    state.hash_witnesses.grow(hidx + 1);
    state.witness_top = state.witness_top.max(hidx + 1);
    // Safety: the key is a constant's, which outlives the code using it.
    let key: LCanon<'src, 'intern> = unsafe { LCanon::from_bits(key) };
    let address = tab.0.to_addr();
    let found = match tab.ro(owner).hash.get_index(index) {
        Some((k, _)) if *k == key => Some(index),
        _ => tab.ro(owner).hash.get_index_of(&key),
    };
    let tab = tab.rw(owner);
    let epoch = tab.epoch;
    match found {
        Some(index) => {
            let value = tab.hash.get_index_mut(index).unwrap().1 as *mut LBoxed<'_, '_>;
            state.hash_witnesses[hidx] = HashWitness { epoch, index, value: value.cast(), table: address };
            0
        },
        None => {
            debug!("href_init missing key");
            state.hash_witnesses[hidx] = HashWitness { epoch, index, value: core::ptr::null_mut(), table: address };
            1
        },
    }
}

/// A global's cache: where its value is in the global environment, while the
/// environment's entries haven't moved since. See Note [Global caches].
pub struct GlobalCache {
    pub(crate) key: LCanon<'static, 'static>,
    /// `env_moves()` when `value` was found; `u64::MAX` before.
    moves: Cell<u64>,
    value: Cell<*mut LBoxed<'static, 'static>>,
}

impl GlobalCache {
    fn new(key: LCanon<'static, 'static>) -> Self {
        GlobalCache { key, moves: Cell::new(u64::MAX), value: Cell::new(core::ptr::null_mut()) }
    }

    /// The entry's address, if the cache holds it.
    pub(crate) fn hit(&self) -> Option<*mut LBoxed<'static, 'static>> {
        (self.moves.get() == crate::vm::env_moves()).then(|| self.value.get())
    }

    /// Look the key up again: its entry's address, or `None` if the environment
    /// lacks it.
    pub(crate) fn refill(&self, owner: &mut Owner, env: &Tc<Table<'_, '_>>) -> Option<*mut LBoxed<'static, 'static>> {
        let key: &LCanon<'_, '_> = unsafe { core::mem::transmute(&self.key) };
        let (_, value) = env.rw(owner).hash.get_full_mut(key)?;
        self.value.set((value as *mut LBoxed<'_, '_>).cast());
        self.moves.set(crate::vm::env_moves());
        Some(self.value.get())
    }
}

macro_rules! drain {
    ($i:ident, $arg:ident) => {
        $arg = ResumeArg::Start;
        loop {
            let state = Pin::new(&mut $i).resume($arg);
            match state {
                CoroutineState::Yielded(y) => $arg = yield y,
                CoroutineState::Complete(_) => break,
            }
        }
    }
}
pub(crate) use drain;

// Note [Captured slots]
// ~~~~~~~~~~~~~~~~~~~~~
// A closure's upvalue is a cell shared by every closure capturing the same variable. While the
// variable's frame runs, the cell is open, naming its stack slot. When the frame returns,
// `close_upvalues` closes it, moving the slot's value into it. A CLOSURE's pseudo-instructions say
// where each upvalue comes from: a MOVE a slot of the running frame, whose open cell the closure
// shares with any other captures, and a GETUPVAL the running closure's own upvalue.
//
// A closure may read or write a slot it captured whenever it runs, which is during a call. For
// that reason, the type of a slot any CLOSURE of a function captures (`captured_slots`) is
// forgotten after each call that isn't a pure native's (Note [Library natives]), and
// no context types a captured slot with what a call may have changed.
//
// GETUPVAL and SETUPVAL read and write an open cell's slot in memory, never the
// register window: it is a slot of an enclosing frame, below the running one's.

/// The slots of `proto`'s frame some CLOSURE in it captures. See Note [Captured
/// slots].
pub fn captured_slots<'src, C>(proto: &crate::chunk::FunctionBlock<'src, C>) -> Vec<usize> {
    let code = &proto.instructions.items;
    let mut captured = vec![];
    for (pc, inst) in code.iter().enumerate() {
        if inst.0.Opcode() == Opcode::CLOSURE {
            let (_, bx) = crate::vm::ABx::unpack(inst.0);
            let upvalues = proto.prototypes.items[bx as usize].upval_count as usize;
            for pseudo in &code[pc + 1..pc + 1 + upvalues] {
                if pseudo.0.Opcode() == Opcode::MOVE {
                    captured.push(crate::vm::AB::unpack(pseudo.0).1 as usize);
                }
            }
        }
    }
    captured.sort();
    captured.dedup();
    captured
}

/// The window op for `CALL A B C` in `ctx`, if STACK[A] is a native with fixed arity,
/// and it has enough arguments. The arguments may either be fixed, or the top the call
/// before left, if known (Note [Known top]). See Note [Native windows].
fn native_window(ctx: &Context, a: usize, b: usize, c: usize) -> Option<(usize, crate::vm::NativeOp)> {
    let CType::NativeFunction(nf) = &ctx.types[a] else { return None };
    native_op(ctx, nf, a, b, c)
}

/// The window op `CALL A B C` in `ctx` runs as, its arguments known to be of the types it assumes.
/// See Note [Native windows].
fn windowed_call(ctx: &Context, a: usize, b: usize, c: usize) -> Option<crate::vm::NativeOp> {
    native_window(ctx, a, b, c).filter(|(end, op)| (a + 1..*end).all(|slot| op.args.accepts(&ctx.types[slot]))).map(|(_, op)| op)
}


/// `native_window`, for the native `nf` in R(A) however it is known.
fn native_op(ctx: &Context, nf: &NClosure, a: usize, b: usize, c: usize) -> Option<(usize, crate::vm::NativeOp)> {
    let end = if b == 0 { ctx.top? } else { a + b };
    let ints: SmallVec<[bool; 4]> = (a + 1..end).map(|slot| ctx.slot(slot) == CType::Type(LType::Integer)).collect();
    // A call taking every result gets the op's one.
    nf.window(a, (end - a) as u16, if c == 0 { 2 } else { c as u16 }, &ints).map(|op| (end, op))
}

// The frame's top, at `slot`: after a native's window op with C = 0. See Note
// [Known top].
windowed!(SetTop, [slot: usize], [], |owner, state, base| () {
    state.top = state.base + slot;
});

// Note [Returns]
// ~~~~~~~~~~~~~~
// A return is in two halves, each where one of its counts is known.
// The callee's (at its RETURN, which knows B) pops its frame and moves its results down to the
// slot the function was called from, with the top just past them.
// The caller's (in the `Arrive` residual right after the call, which knows C) pads them with nil
// to the count it wants, and shrinks the stack back to its frame (Note [Stack frames]).
//
// A lua call must return to the residual after it: its `Arrive`, or its continuation's guard, before
// an `Arrive` of its own (Note [Call continuations]). Its `Location` is that residual, so every way
// back into the caller takes its results there, whether the callee returns to the caller's JIT
// code, to the interpreter running the caller, or through a bailout.
// A native call *must not*; `call_native` puts the results in place by itself, and running
// `Arrive` additionally would be incorrect. For known native functions we may skip emitting the
// `Arrive` in the first place. However, for dynamic calls where it is not known until runtime if a
// callee is a lua or native function, it must dynamically perform a jump.

/// The id of a return whose results aren't known (B = 0). See Note [Call
/// continuations].
pub const UNKNOWN_RETURN: u32 = (1 << crate::vm::EFFECTS_SHIFT) - 1;

// Note [Call continuations]
// ~~~~~~~~~~~~~~~~~~~~~~~~~
// The code after a call to a Lua function is specialized on which return the callee took, rather
// than on the types of the values it returned (Chevalier-Boisvert & Feeley, "Interprocedural Type
// Specialization of JavaScript Programs Without Type Analysis"). A return's context says what it
// returns: the types of its results, and how many when the count is fixed. Returns that say the
// same share an id. A return also carries its function's effects (Note [Call effects]). Both reach
// the caller whether the return ran in JIT code or in the interpreter.
//
// The caller learns each return as it first arrives. It guards on that return's id, and on a match
// goes on in a version of the code after the call. That version knows the results' types and
// count, and keeps what the callee's effects leave of the caller's context. Each new return adds a
// guard, up to the version limit. A return whose results aren't known, or one past the limit, goes
// on in a version knowing nothing of the results or of the callee's effects.
//
// That version is found only when a return first needs it. Made up front, it would take one of the
// pc's versions whether or not anything enters it. At the pc's version limit it would also accept
// the contexts the guarded returns reach it with, which would then know nothing of their results.
//
// A native call doesn't return this way. What is known of its results is known where it is called.
//
// A call inside an instruction, a generic for's call of its iterator, goes on in the rest of that
// instruction rather than at the next pc. The instruction's generator is resumed in the context the
// return gives. Such a call is inlined as any other is. The callee's effects, and a trip while the
// call is paused, reach the generator only through that context, which is all it may rely on (Note
// [Subblocks]).

/// A TAILCALL's site: the context it is laid out from, its pc, A and B,
/// whether its function closes upvalues and is vararg, and that function's
/// effects. See Note [Tail calls].
struct TailSite {
    calling: Rc<Context>,
    pc: Pc,
    a: usize,
    b: usize,
    closes: bool,
    vararg: bool,
    effects: *const Cell<Effects>,
}

/// Where a call continues when nothing specializes its continuation: a block,
/// or the version of a pc for a context, found (and compiled) only when a
/// layout jumps to it. See Note [Call continuations].
#[derive(Clone)]
enum After {
    Block(BlockId),
    Version(Pc, Rc<Context>),
}

impl After {
    fn block(&self, vm: &mut Specializer, owner: &mut Owner) -> BlockId {
        match self {
            After::Block(block) => *block,
            After::Version(pc, ctx) => vm.version(owner, *pc, ctx.clone()),
        }
    }
}

// Note [Tail calls]
// ~~~~~~~~~~~~~~~~~
// A TAILCALL of a Lua function replaces the running function's frame with the callee's
// (`RunState::tail_call`), which returns where the running one would have: the stack doesn't grow
// however many tail calls follow one another. Its call site is specialized as a call's (Note
// [Call sites]): each Lua function it finds, up to `MAX_VERSIONS`, behind an identity guard, and
// the callee's version for the context the arguments have. Nothing continues after it.
//
// The return the caller's continuation guards on is the callee's (Note [Call continuations]), so
// its effects must cover what the tail caller did too (Note [Call effects]): each tail call joins
// the tail caller's effects into the callee's prototype's, as it runs. The tail caller's may grow
// after the tail call is laid out, by a path compiled later, so it is joined each time.
//
// JIT code does the same (`TailFrame`), then leaves its own native frame and jumps to the callee's
// code, so the callee's return is to what called the tail caller's code: the native stack
// doesn't grow either.
//
// A native in tail position, or what the site doesn't specialize, is called, and its results
// returned, as a RETURN of every result after a CALL would; its effects are unknown. A native
// declaring its result returns with what that result's type gives (Note [Library natives]).

// Note [Frame ops]
// ~~~~~~~~~~~~~~~~
// JIT code and the interpreter share one Lua call stack: `state.callstack`, and the running frame
// in `state`. Whenever the interpreter runs, the callstack must be exactly what it would have made
// itself.
//
// A call from JIT code to JIT code makes no entry: it only moves the running frame to the callee's
// (`push_frame` without `ENTRY`), and counts the frames JIT code has called past the callstack's
// (`jit_depth`). The caller keeps what the entry would hold (its closure, base, and hash
// witnesses' range) on the native stack, and puts it back when the callee returns (`leave`
// without `ENTRY`), which only moves the results down. Either way the frame itself is made and
// left by the same code. A return from a frame JIT code didn't
// call pops its entry, as the interpreter's does.
//
// The callstack is made whole only when control leaves JIT code from inside frames it called.
// Each call there unwinds the bailout through its own code: it writes the entry of the frame it
// called at that frame's depth past the callstack's length, from what it kept and its own return
// location, in room the first one makes for all of them, and leaves in turn. Once the outermost
// leaves, the run loop takes them into the callstack (`finish_unwinding`), in order.
//
// Only a frame JIT code didn't call can be a vararg function's: its entry records its function's
// slot (Note [Vararg frames]). A call from JIT code that would make one, or reach the
// interpreter's call path, while frames JIT code called are running, goes to the interpreter
// instead, which makes the callstack whole first. The frames JIT code called stay rooted for the
// collector without entries: each one's closure is in its function's slot, in its caller's frame,
// and while any runs, the collector marks the whole stack (Note [Stack frames]). So is the
// closure of each frame that called one, which its call keeps on the native stack, but for the
// run's outermost frame, which has no function's slot: the run's state keeps that one
// (`RunState::entry`).
//
// JIT code runs the interpreter's own frame maintenance functions, not a copy of the logic. Each
// one is ran as a window op, copied into the JIT code, which means that the size of each function
// is very size and branch prediction sensitive.

// Note [Count case analysis]
// Callstack maintenance operations (See Note [Frame ops]) have differing behavior based on the
// arity of both the number of arguments and the number of returned values accepted.
//
// In order to avoid useless branches inside the window ops, which are size sensitive and going to
// have constants in their holes, we can perform case analysis on the dynamic values; this allows
// us to lift the dynamic choice into a static const parameter, and each monomorphized version of
// the window can constant fold away the branches it would never perform under each case.
//
// `Count` encodes which of {0, 1, 2, many} each argument is a case of.

/// Which of 0, 1, 2, or more a frame op's A, B or C is (Note [Frame ops]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, core::marker::ConstParamTy)]
pub enum Count {
    Zero,
    One,
    Two,
    Many,
}

impl Count {
    pub fn of(value: u16) -> Count {
        match value {
            0 => Count::Zero,
            1 => Count::One,
            2 => Count::Two,
            _ => Count::Many,
        }
    }

    /// What an op's hole holds for `value`
    pub fn hold(value: u16) -> u16 {
        // Past 2, `value - 3`, which LLVM requires in order to properly take advantage of
        // `unreachable` annotations around what `Count::Many` means.
        value.saturating_sub(3)
    }

    /// The value, of this count, a hole holding `held` (`hold`) stands for: a hole of any width, as
    /// wide as one load of it is.
    pub fn lift(self, held: impl Into<u64>) -> usize {
        match self {
            Count::Zero => 0,
            Count::One => 1,
            Count::Two => 2,
            Count::Many => held.into() as usize + 3,
        }
    }
}

// `push_frame`, without the callstack's entry, for a call of R(A), with CALL's B (`a` and `b` as
// `Count::hold` holds them), of a callee whose frame size is `frame`, or 0 to read it from the
// callee: the JIT code's copy's own, which the JIT patches as it grows. Requires nilling the
// callee's frame if `FILLS`, or else the JIT code does. The callee isn't vararg. See Notes [Frame
// ops] and [Inlined calls].
windowed!(writes frame PushFrame, [a: u16, b: u16, frame: u64], [FILLS: bool, A: Count, B: Count], |owner, state, base| () {
    state.push_frame::<false>(owner, crate::vm::PackedLocation::from_bits(0), A.lift(a), B.lift(b), frame as usize, FILLS);
    debug_assert!(unsafe { (*state.clos.ro(owner).prototype).is_vararg } == 0, "PushFrame of a vararg function's frame");
});

// `tail_call` for a tail call of R(A). `ab` is its `a | b << 16` (as `Count::hold` holds them);
// `effects` and `callee` the addresses of the running function's effects and the callee's, which
// the first is joined into (Note [Tail calls]). Closing upvalues if `CLOSES`, from a vararg
// function if `VARARG`, to one if `CALLEE_VARARG`. See Note [Frame ops].
windowed!(writes frame TailFrame, [ab: u64, effects: u64, callee: u64], [CLOSES: bool, VARARG: bool, CALLEE_VARARG: bool, A: Count, B: Count], |owner, state, base| () {
    let (a, b) = (A.lift(ab as u16), B.lift((ab >> 16) as u16));
    unsafe { *(callee as *mut u16) |= *(effects as *const u16) };
    state.tail_call(owner, a, b, CLOSES, VARARG, Some(CALLEE_VARARG));
});

// A `Ret` of R(A) and B (`a` and `b` as `Count::hold` holds them), returning `returns`, the id of
// what it returns (Note [Call continuations]), with its function's effects, at the address
// `effects` (Note [Call effects]); `at` (a `PackedLocation`) is where it is. Closing upvalues if
// `CLOSES`, returning from a vararg function if `VARARG`. A return from a frame JIT code called
// is the op; one from a frame with an entry, or the outermost, its cold path. See Note [Frame ops].
windowed!(writes frame PopFrame, [a: u16, b: u16, returns: u32, effects: u64, at: u64], [CLOSES: bool, VARARG: bool, A: Count, B: Count], |owner, state, base| () {
    state.returned_at = at;
    if state.jit_depth > 0 {
        let _ = state.leave::<false>(owner, A.lift(a), B.lift(b), CLOSES, VARARG);
        // See Note [Call continuations].
        state.returned = crate::vm::RETURNED | (unsafe { *(effects as *const u16) } as u64) << crate::vm::EFFECTS_SHIFT | returns as u64;
        state.exit = state.returned;
        false
    } else {
        true
    }
} rejoin {
    state.exit = if state.callstack.is_empty() {
        let Location(BlockId(block), off) = Location::unpack(crate::vm::PackedLocation::from_bits(at as usize));
        state.current_off = off as u16;
        ((-2i32 as u64) << 32) | block as u64
    } else {
        match state.leave::<true>(owner, A.lift(a), B.lift(b), CLOSES, VARARG) {
            // See Note [Call continuations].
            Ok(Some(location)) => {
                state.resume = location.pack().bits() as u64;
                state.returned = crate::vm::RETURNED | (unsafe { *(effects as *const u16) } as u64) << crate::vm::EFFECTS_SHIFT | returns as u64;
                state.returned
            },
            // With a caller frame's entry, `leave` returns to it.
            Ok(None) | Err(_) => unreachable!(),
        }
    };
});

// `shift_frame` without the callstack's entry, for an inlined call of `callee`, R(A), with CALL's B
// (`a` and `b` as `Count::hold` holds them), of a callee whose `max_stack` is `stack`, keeping the
// window: the JIT code nils the callee's frame. See Notes [Inlined calls] and [Count case
// analysis].
windowed!(writes ShiftFrame, [a: u64, b: u64, stack: u8], [A: Count, B: Count], |owner, state, base| (callee) {
    state.shift_frame::<false>(owner, callee, A.lift(a), B.lift(b), stack, false, 0);
});

// `ShiftFrame` as a frame op, nilling the callee's frame past its arguments, as many as there are
// or up to the top. See Notes [Inlined calls] and [Count case analysis].
windowed!(writes frame ShiftFrameFilled, [a: u16, b: u16, stack: u8], [A: Count, B: Count], |owner, state, base| () {
    let callee = state.vals[state.base + A.lift(a)];
    state.shift_frame::<false>(owner, callee, A.lift(a), B.lift(b), stack, true, 0);
});

// `unshift_frame` without the callstack's entry, for an inlined callee's RETURN A B (`a` and `b`
// as `Count::hold` holds them), closing its frame's open upvalues if `CLOSES`, moving its results
// if `MOVES`. See Notes [Inlined calls] and [Count case analysis].
windowed!(writes frame UnshiftFrame, [a: u16, b: u16], [CLOSES: bool, MOVES: bool, A: Count, B: Count], |owner, state, base| () {
    state.unshift_frame::<false>(owner, MOVES.then(|| (A.lift(a), B.lift(b))), CLOSES);
});

// Whether a table's array part has kind `kind`, testing an element loaded from it in place of
// the element's own tag. See Note [Array kinds].
windowed!(reads guard KindIs, [kind: LType], [], |owner, state, base| (table) {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    tab.ro(owner).kind == kind.bit()
});
// The same of the table in the running closure's upvalue `index`.
windowed!(upvalues guard UpvalKindIs, [index: usize, kind: LType], [], |owner, state, base| () {
    let LValue::Table(tab) = state.upvalue(owner, index).unbox() else { unreachable!() };
    tab.ro(owner).kind == kind.bit()
});
// The same of the table in upvalue `index` of the closure in its operand. See Note [Reaching
// values].
windowed!(cells guard CalledUpvalKindIs, [index: usize, kind: LType], [], |owner, state, base| (closure) {
    let LValue::LClosure(clos) = closure.unbox() else { unreachable!("a closure") };
    let LValue::Table(tab) = state.upvalue_of(owner, &clos, index).unbox() else { unreachable!() };
    tab.ro(owner).kind == kind.bit()
});

// `arrive` for the call of R(A) before it. `ac` is its `a | c << 16` (as `Count::hold` holds
// them).
// See Note [Frame ops].
windowed!(frame Arrive, [ac: u64], [A: Count, C: Count], |owner, state, base| () {
    state.arrive(A.lift(ac as u16), C.lift((ac >> 16) as u16));
});

// Note [Subblocks]
// ~~~~~~~~~~~~~~~~
// A block is a version of the code at a `SubPc`, for a specialized context (Note [Version
// compatibility]). A `SubPc` is a Lua bytecode PC plus the answers to the questions the
// instruction's generator has asked so far, so a block can start partway through an instructions:
// when a question can only be answered at runtime, the block ends in a thunk, and forcing it
// compiles the rest of the generator from that answer on in a new block (`subblock`).
//
// An answer steps the `SubPc` the same way whether the specializer answers it immediately or a
// thunk finds it out at runtime (`navigate`). This means that either case result in the same
// `SubPc` and context, and they can both reuse an existing block from the other if it already
// was emitted. This allows for generators that begin in two disparate contexts but that reach
// the same context after some series of effects can be merged instead of proliferating versions.
//
// However, this means that a generator must be able to be uniquely identified solely by its
// `SubPc` and the context it currently has:
// - Every compilation of an instructions must ask the same questions in the same order. Where one
// tests something at runtime and another already knows the answer, or doesn't need it, the other
// yields `Decided` in order to transition the `SubPc` in an equivalent way.
// - What a generator yields next must only be determined by its `SubPc` and context. A type it
// read earlier may since have been narrowed by later answers, or it may have deduplicated across a
// guard and none of the later operations may depend on information from a potentially different
// starting point.

pub type Pc = usize;
/// Where in an instruction a generator is: see Note [Subblocks].
#[derive(PartialEq, Eq, Clone, Copy, Hash, Debug)]
pub struct SubPc(usize, u128);

impl SubPc {
    pub fn new(pc: Pc) -> Self {
        SubPc(pc, 1)
    }
    fn next_true(&self) -> Self {
        assert!(self.1 < (1 << 126));
        Self(self.0, (self.1 << 1) | 1)
    }
    fn next_false(&self) -> Self {
        assert!(self.1 < (1 << 126));
        Self(self.0, self.1 << 1)
    }
}

#[derive(Clone)]
pub struct ThunkRef(pub Rc<RefCell<dyn FnMut(&mut Specializer, &mut Owner, &mut RunState, usize) -> ()>>);

impl std::fmt::Debug for ThunkRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "Thunk(...)") }
}

#[derive(Debug, Clone)]
pub enum Residual {
    /// Whether `STACK[idx]`, known to be of type `known`, has the type
    /// `expected`: either its type is `expected` or below it.
    /// Whether STACK[idx]'s representation is `expected`.
    Guard { idx: usize, expected: LType },
    /// Whether STACK[idx], a number, is in the encoding `expected` (`Integer` or
    /// `Double`).
    NumericGuard { idx: usize, expected: LType },
    Exec(ResidualExec),
    /// A copy&patch window op (see `crate::window`) to execute.
    ExecWindow(Rc<dyn Window>),
    /// An op on the window whose code the JIT emits itself. See Note [Emitted ops].
    Emit(Rc<dyn crate::emitted::Emitted>),
    /// A guard whose test is a window op: it selects 1 if passed, or 0 if failed. See Note
    /// [Dynamic guards].
    GuardDynamic(Rc<dyn Window>),
    Call { a: u16, b: u16, c: u16 },
    Select(Vec<(&'static str, BlockId)>),
    /// The way on after an optimistic op, as the op selects: 0 to `hot`, 1 to `cold`. JIT code
    /// takes it with no `select`: the op's cold path continues at `cold` itself. See Note
    /// [Optimistic ops].
    Branch { hot: BlockId, cold: BlockId },
    Jump(BlockId),
    /// A jump whose JIT code can be unlinked again, to exit to the interpreter here: a forced
    /// watch site, which a trip unpublishes. See Note [Watched tables].
    PatchableJump(BlockId),
    Thunk(ThunkRef),
    /// A store into STACK[idx]'s table, or with none the environment's, which is watched, trips its
    /// watchpoint: the run loop handles it, then goes on after it. See Note [Watched tables].
    Tripped(Option<usize>),
    /// A RETURN of `b - 1` values from R(A), or up to the top. Closes the frame's open upvalues.
    /// Functions which statically know they have no open upvalues may set `close = false` as an
    /// optimization. Then, whether the function is vararg (Note [Vararg frames]), the id of what
    /// it returns, or `UNKNOWN_RETURN` (Note [Call continuations]), and last its function's
    /// effects, which it returns with the id (Note [Call effects]).
    Ret(Pc, u8, u16, bool, bool, u32, *const Cell<Effects>),
    /// Whether the witness `href`'s index in the table in `tab` still holds its
    /// key, `key` (canonical bits), with a value of type `expected`.
    HashGuard { tab: usize, href: HashRef, key: u64, expected: LType },
    /// Whether hash key `href`'s field, read through its witness, has type
    /// `expected`: a `Guard` on the field rather than a slot. See Note [Field
    /// types].
    GuardWitness { href: HashRef, expected: LType },
    NativeGuard { idx: usize, ptr: *const () },
    NativeCall { nf: NativeFunc, a: u16, b: u16, c: u16 },
    /// A call to the Lua function in R(A), The target `entry` is a prototype a `LuaGuard` or the
    /// context knows, `callee`, whose `max_stack` is `stack`. `vararg` if the prototype is vararg
    /// (Note [Vararg frames]). See Note [Call sites].
    LuaCall { entry: CallEntry, a: u16, b: u16, c: u16, stack: u8, vararg: bool, callee: LProto<'static, 'static> },
    /// A tail call of the Lua function in R(A), `entry` as a `LuaCall`'s: its frame replaces the
    /// running function's, which closes its open upvalues if `closes` (as `Ret`) and is vararg if
    /// `vararg`. The running function's `effects` are joined into the callee's
    /// (`callee_effects`) first. See Note [Tail calls].
    TailCall { entry: CallEntry, a: u16, b: u16, closes: bool, vararg: bool, effects: *const Cell<Effects>, callee_effects: *const Cell<Effects> },
    /// The results of the call of R(A) before it, which returns here: `c - 1`
    /// of them, or with C = 0 all. See Note [Returns].
    Arrive { a: u16, c: u16 },
    /// A call's continuation guard: whether the call's return returned what the
    /// id names, with the effects, as `RETURNED | effects << EFFECTS_SHIFT |
    /// id`. See Notes [Call continuations] and [Call effects].
    ReturnedFrom(u64),
    /// `Arrive`, for a return of `returned` results. See Note [Call
    /// continuations].
    Arrived { a: u16, c: u16, returned: u16 },
    LuaGuard { idx: usize, ptr: *const () },
    /// The frame of an inlined call of R(A) with B, of a callee whose `max_stack` is `stack`, and
    /// whose returns continue compiling `continuation`. See Note [Inlined calls].
    Inline { a: u16, b: u16, stack: u8, continuation: *const Continuation },
    /// A sealed inlined call of R(A)'s frame, made, made the frame of a call of its callee's
    /// version `entry`, which returns to the residual after it: each witness `(from, to)` of the
    /// inlined code's region moved to `to` of the call's. See Note [Sealed inlined calls].
    Uninline { entry: BlockId, a: u16, witnesses: Rc<[(u8, u8)]> },
    /// An inlined callee's RETURN A B, which closes its frame's open upvalues if `closes`: its
    /// results to the call's R(A), `call`, if `moves`, and the caller's frame back. See Note
    /// [Inlined calls].
    InlineReturn { a: u16, b: u16, closes: bool, call: u16, moves: bool },
    /// The base moved on `by` slots to an inlined call's frame, which isn't made: its code naming
    /// only slots runs there. See Note [Inlined frames].
    Enter(u16),
    /// The base moved back `by` slots from the frame `Enter` moved it to.
    Leave(u16),
    GC,
}

/// Where a `LuaCall` enters its callee. See Note [Call sites].
#[derive(Debug, Clone)]
pub enum CallEntry {
    /// Not found yet: the callee's version for this context, found when the
    /// call first runs.
    Context(Rc<Context>),
    /// The callee's version.
    Block(BlockId),
}

// Note [Call sites]
// ~~~~~~~~~~~~~~~~~
// A call site is specialized on the function it calls. Each new function it finds is guarded for
// and called directly, and a function that fails every existing guard is found out like any other
// type; past `MAX_VERSIONS` functions, the site makes a generic call. A site whose context knows
// its callee needs no guard.
//
// A Lua call is laid out in a version of its own point for the context at the call, which every
// path reaching it in that context jumps to, as paths rejoin after a guard: they share the one
// call, its continuation, and a callee inlined for it (Note [Inlined calls]).
//
// The callee is entered in a version specialized to what the caller knows of the arguments: the
// parameters have the arguments' types, and the unpassed ones are nil. Facts that the caller knows
// of its own frame (hash keys, fragile facts, etc) says nothing of the callee's, and are not
// passed along. A call whose argument count isn't known, or to a vararg function, enters the
// generic version.
//
// The callee's version is chosen when the call first runs, not while specializing the caller,
// which would compile callees of calls that never run and attempt to resolve a recursive call
// target too early. Any version accepting the entry context will do, so the call itself needs no
// further guard. JIT code calls that version's code directly, once it has some. See Note [Call
// linking] for how JIT code reaches it.

// Note [Inlined calls]
// ~~~~~~~~~~~~~~~~~~~~
// A call of a small Lua function can compile the callee's code into its caller's. The call's
// continuation, forced once the call has returned, decides to: from then on the call site jumps to
// the callee's code in place of its call. That code is compiled from the context the caller had at
// the call, renumbered from the callee's frame's base, and names the call, by where it is in its
// caller's code, so it is the callee's code for that call alone. What the code after the call is
// compiled from, the caller's context before the call and how it continues, is kept in the inlined
// call's entry in the callstack (`Continuation`). Each of the callee's returns ends in a thunk which,
// run, continues compiling the caller's code after the call from that context, with the results'
// types, less what the callee's code may have falsified (its effects, applied as a continuation
// applies a callee's; Note [Call effects]), with no guard on the return between, and becomes the
// return and a jump to that code; but where the callee's frame isn't made, none of its code
// observing it, the caller's code is compiled on from the return itself, the base moved back if
// it was and the results moved (Note [Inlined frames]). What the callee learns of a value it was
// passed, as a table's array kind, the caller's places holding it know on the return: the value
// of each argument is a place of the callee's code (`Root::Arg`) that none of it writes.
//
// A caller's slot that one of the callee's upvalues holds is a place of the callee's code too
// (`Root::Outer`), named by how far below the callee's frame it is. So is the slot just below the
// frame, which holds the callee's closure while it runs. Reading the upvalue is then a
// move from that slot. A cell may be open onto any such slot, so a set of an upvalue writes them
// all.
//
// The call making a generic for's iterator (`for k, v in f(t) do`) inlines from its first layout,
// before it has run: the loop is compiled from what the code after it knows, and a function whose
// loop runs once (its only call making the iterator) has no later call to learn from. Inlined, the
// iterator's closure comes back knowing its upvalues (Note [Upvalue paths]), and so does its own
// code inlined into the loop.
//
// A function's frames hold the frames of the calls inlined into it, to any depth: its frame size
// grows with each call inlined, so every frame of it a call makes, and the collector's live
// extent, has room for them, and making an inlined callee's frame never lengthens the stack. As it
// grows the stack is lengthened under its frames already running, and JIT code's calls of the
// function, which hold its size, are patched to the new one.
//
// The decision is kept with the callee's entry context, by the call's point and the callee. Code
// after an inlined call is compiled anew whenever the callee's return gives the caller a context
// of its own, laying out the calls after it again; a call laid out at a decided point, whose
// callee's entry context the decided one accepts, inlines from the first, with no call made
// first. A call whose entry the decided ones don't accept, as one specialized to other types, is
// decided again by its own continuation.
//
// At runtime the callee's frame is made and left as a call's (`Inline`, `InlineReturn`). In the
// interpreter its entry in the callstack returns to the code inlining it (`Return::Inlined`), not
// to a residual: to the interpreter, the collector and unwinding it is a frame as any other. JIT
// code makes no entry for it, as for a frame JIT code calls (Note [Frame ops]): it keeps what the
// entry would hold on the native stack and counts the frame (`jit_depth`), and code leaving JIT
// code from inside it writes the entry as a call's bailout does. The JIT knows how many inlined
// calls deep each block's code is as it compiles it, so each way out of JIT code unwinds as many:
// a region's exits per depth, and an exit through a snapshot by the depth the snapshot records.
// Entered from the interpreter inside inlined calls, JIT code takes their entries onto the native
// stack first (`RunState::adopt_inlined`).
//
// The callee's hash keys are the caller's (Note [Hash witnesses]): its frame has its
// caller's witnesses, and its entry context the caller's hash keys at their indexes, an argument's
// its parameter's, with its shape, and every other's the caller's own, which the callee's code
// keeps, naming no slot of it (`OUTER`). So the callee's code finds a field of a table it was
// passed as its caller's code would, and does to the caller's hash keys what its caller's code
// would. Each of its returns gives the caller the hash keys it leaves: the caller's own it kept,
// and the rest free.
//
// The callee's code is its versions for the inlined call, which their contexts carry
// (`InlineFrame`), apart from its versions for its calls and for other inlined calls. Calls in
// inlined code inline in turn, to `MAX_INLINE_DEPTH` deep. A callee with a tail call or VARARG
// never inlines; `LUNACY_NO_INLINE` turns inlining off, to compare.
//
// Whether a call inlines is measured on the callee's code as the call ran it, not its bytecode:
// the continuation runs just after the return, which says where it was (`RunState::returned_at`),
// so the code an inlined call would run is likely the callee's code from the version the call
// entered that reaches that exit, back from it, as far as it is compiled, with the calls inlined
// into it: one exit's, not every version's of the callee returning the same types. Code that loops there doesn't inline. Its cost is its
// residuals that do work, less a credit for each guard the caller's facts can stand for once the
// callee runs in the caller's context: a guard of a value loaded from an upvalue (Note [Upvalue
// paths]), and a hash key's init and guard on a table the caller passed. A key on a table the
// callee finds itself, as a node a loop walks to, gets none: the inlined code initializes it as
// the callee's own does. Which slots hold an argument is followed through the path in order, from
// the entry, each residual moving or overwriting the slots it declares, and kept at a merge only
// where every way in agrees. `LUNACY_CREDIT_ALL_GUARDS` credits every hash key's guard instead,
// to compare. A call inlines if what is left is within `MAX_INLINE_COST`.
// The credit is at most `MAX_INLINE_COST` itself: a method's guards of the receiver its caller
// already guarded grow with its code, so the credit doesn't bound what inlines, and a large
// method copied into every call site costs more to compile than it saves.

// Note [Inlined frames]
// ~~~~~~~~~~~~~~~~~~~~~~
// An inlined call's frame is made in two halves. The base is moved to it as the call is inlined
// (`Enter`), nilling it past the arguments. The rest, its callstack entry and running closure
// (`Inline`), is made only before code observing them: an upvalue's access through the closure, a
// call not inlined, or an exit to the interpreter. A safepoint observes nothing: every value is on
// the stack, the callee's closure in its caller's frame. A native's call that runs as a
// window op is no call. A frame passed a variable number of arguments is made whole at once. A Lua
// call's thunk, which doesn't know until it runs whether it inlines its callee, makes the frames
// only if it calls. A callee whose code observes nothing returns with only its base moved back
// (`Leave`). How much of each frame is made is known to the context, so versions differ by it, and
// is what the code of a
// block's function runs in, whatever closure is running: an upvalue of a callee whose frame isn't
// made is loaded through its closure, in its caller's slot below the frame (`CalledUpval`). An upvalue's value
// a slot also holds is that slot's, so code naming the slot observes nothing.

// Note [Sealed inlined calls]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~
// An inlined call is sealed once a run of it reaches a return: the thunk laying out its return is
// forced. Its callee's inlined code is then the blocks that run reached. Sealing assumes later runs
// follow them closely, and bounds the inlined code to them. A return compiled into the caller's
// code has no thunk, so a call returning only that way is never sealed.
//
// Under a sealed call, an existing inlined version that accepts a context is reused. Its code goes
// on growing inline only while what it compiles stays within a budget, counted an instruction at a
// time, which is none: a sealed call's later runs compile nothing new inline. Past the budget, a
// thunk that runs finishes its instruction inline, since its generator is part way through it. At the next pc the code calls its callee's
// own version there instead, specialized as any version is.
//
// The frame is laid out already, so the call keeps it: a frame only entered is made, and a made one
// is changed in place into a call's. The callee's context there is what its own code can name, as
// an entry or a return maps it. Its hash keys are those of its own version at the pc that accepts
// it, their witnesses moved to a region of its own at that version's indexes. A new version knows
// no hash keys, so the code after it lays its keys out as an entry's would.
//
// The call returns into the code after the call, specialized as after any call. Code that knows
// its top stays inline, since a call's frame resets it.
//
// A switch also gives up inlining the callee. Its later runs would reach the callee's own code at
// pcs its inlined code never compiled, in contexts knowing more than the callee's own versions
// there, so each would compile again what those versions have; and a callee whose code grew past
// what inlining it pays for at one call may at its others too. So every call inlining it is given
// up: each site's jump into the inlined code is patchable, and becomes the call's thunk again, its
// JIT code exiting to it, and the callee is never inlined again. The inlined code is then trimmed as a rebuild's replaced code is
// (Note [Contraction]): its versions are forgotten once nothing running is in it.
//
// `LUNACY_NO_SEAL` turns sealing off, `LUNACY_SEAL_BUDGET` sets the budget, `LUNACY_NO_GIVE_UP`
// keeps the call inlined past a switch, `LUNACY_GIVE_UP_INLINE` gives the call up where it would
// switch but goes on compiling its code inline, `LUNACY_GIVE_UP_SITE` gives up only the call that
// switched, not every call of its callee, and `LUNACY_NO_GIVE_UP_TRIM` leaves a given-up call's
// inlined code untrimmed, to compare.

/// A field's or a global's name, hashed: what a store with a key of that name may change. See
/// Note [Field facts].
fn name_hash(name: &[u8]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = rustc_hash::FxHasher::default();
    name.hash(&mut hasher);
    hasher.finish()
}

// Note [Watched tables]
// ~~~~~~~~~~~~~~~~~~~~~~
// Code can know a table is watched, and its contents, as a constant element: every store
// into a table first checks whether it is (`Trip`), and one that is trips its watchpoint before it
// stores, so nothing runs past the store relying on what it changes. The knowledge enters the code
// only past a watch site, a thunk whose jump leads to the code knowing it, and is lost across code
// the specializer doesn't see (`Effect::Opaque`), as a native's store trips no frame's; a trip unpublishes each
// of the table's sites, the jump undone back into its thunk, which, forced again, compiles the code
// after it knowing nothing of the table. The store goes on knowing nothing through a watch, and so
// does each frame paused at a call: a trip leaves JIT code, which writes every frame's callstack
// entry, and each entry whose code after the call knows something through one is redirected to a fresh
// continuation compiled without it, which, for a context that knew none, is the code it had.
// Values already loaded from the table are what they were: facts follow values, so only what is
// known of the table's contents goes. A trip is an effect, and what was learned through a watch is
// whatever doesn't survive it: a domain learned that way says so, as any domain does of the
// effects it survives (Note [Fragile information]).
//
// A store's check passed, or the table just made, the code after it knows the table unwatched, and
// checks it no more until a watch may have made it watched. A watch is an effect too, which no table's being unwatched
// survives, so a callee's reaches its caller as its other effects do (Note [Call effects]).
//
// Watching is the `watchpoints` feature's, which `jit.frozen` and `jit.tripped` need. Without it no
// table is ever watched, so a store checks nothing and no code learns a table unwatched: the fact
// would only tell versions apart.

// Note [Frozen tables]
// ~~~~~~~~~~~~~~~~~~~~~
// A table can be frozen (`jit.frozen`): watched, and code past its watch site knows which table it
// is. A load from it at a key the context knows reads the element as it compiles, and goes on with
// the value in its register, known: its type, constant, and boxed value. What the load knows of its
// register stays true after a trip, as facts follow values; that the table still holds it is known
// only through the watch, so code relying on it is unpublished by a trip as the watch's is. The
// table is kept alive until it trips, and a load reads it only until then; nothing reads a value
// back from what is known of it.

/// Where a Lua call's returns go on, and how the code after it is compiled: as
/// `make_continuation_thunk` takes it, its context settled. See Note [Watched tables].
#[derive(Clone)]
struct ContinuationSite {
    ctx: Rc<Context>,
    captured: Rc<[usize]>,
    rest: Rest,
    a: usize,
    c: usize,
    after: After,
}

/// A watch site of a table: the thunk at `at`, whose jump leads to code knowing its contents,
/// and the thunk to put back there, which compiles it knowing none. See Note [Watched tables].
struct WatchSite {
    at: Location,
    unwatched: ThunkRef,
}

// Whether a table, or the environment, is watched: its cold path trips its watchpoint. See Note
// [Watched tables].
windowed!(reads TripCheck, [], [], |owner, state, base| (table) {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    if tab.ro(owner).watched {
        core::intrinsics::cold_path();
        true
    } else {
        false
    }
} cold {
    1
});
windowed!(reads TripCheckGlobal, [], [], |owner, state, base| () {
    if state._G.ro(owner).watched {
        core::intrinsics::cold_path();
        true
    } else {
        false
    }
} cold {
    1
});

/// An inlined call, for its callee's code: where its call is in its caller's code, the caller's
/// prototype, the call's A, what the callee's code may have done to the caller so far, and for
/// each parameter passed a table the caller holds below the call, the caller's slot holding it.
/// See Note [Inlined calls].
#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct InlineFrame {
    pub call: Location,
    pub proto: LProto<'static, 'static>,
    pub a: u16,
    pub effects: Effects,
    pub passed: SmallVec<[(u16, u16); 2]>,
    /// How much of the frame code past here has made. See Note [Inlined frames].
    pub made: Made,
    /// The call's B, the callee's parameters and frame size, and its returns' continuation: what
    /// makes the frame.
    pub b: u16,
    pub params: u8,
    pub stack: u8,
    pub continuation: *const Continuation,
}

/// How much of an inlined call's frame is made: the base moved to it (`Enter`), or all of it, its
/// callstack entry and closure too (`Inline`). See Note [Inlined frames].
#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub enum Made {
    Base,
    Yes,
}

impl InlineFrame {
    /// Its call's location, which names the inlined call in traces.
    #[cfg(feature = "tracing")]
    fn site(&self) -> String {
        format!("b{}@{}", self.call.0.0, self.call.1)
    }

    /// The residual making the rest of the frame, its base moved to it already.
    fn push(&self) -> Residual {
        Residual::Inline { a: self.a, b: self.stack as u16 + 1, stack: self.stack, continuation: self.continuation }
    }

    /// The slots `Enter` moves the base on by to it.
    fn by(&self) -> usize {
        self.a as usize + 1
    }

    /// The caller's slot holding the table parameter `param` was passed, if it still holds it in
    /// `ctx`: a write to it forgets the shape it entered with.
    fn owner(&self, ctx: &Context, param: usize) -> Option<usize> {
        let (_, owner) = self.passed.iter().find(|&&(p, _)| p as usize == param)?;
        matches!(ctx.slot(param), CType::Shape(..)).then_some(*owner as usize)
    }
}

/// The code after an inlined call, which its callee's returns continue compiling: the caller's
/// prototype and context before the call, its captured slots below the call, the call's A and C,
/// a root of the caller's still holding the callee's closure (Note [Upvalue paths]), and how the
/// code after the call is compiled. Kept for as long as the specializer is, in the inlined call's entry in the
/// callstack by its address. See Note [Inlined calls].
#[derive(Clone)]
pub struct Continuation {
    proto: LProto<'static, 'static>,
    caller: Context,
    captured: Rc<[usize]>,
    a: u16,
    c: u16,
    closure: Option<Root>,
    /// The places below the call holding each argument's value, by the argument.
    args: Vec<(u8, Root)>,
    rest: Rest,
    after: After,
    /// Once the call is sealed, how much code its new inlined versions may still make, shared by
    /// its copies. See Note [Sealed inlined calls].
    sealed: Rc<Cell<Option<isize>>>,
    /// The call it inlines, whose jump into the inlined code a switch to the callee's own code
    /// puts back to a call. See Note [Sealed inlined calls].
    site: Option<Rc<InlineCall>>,
}

/// How the code after a call is compiled, from the context its return gives: the next pc's
/// version, or for a call inside its instruction, the generator suspended at the call, resumed.
/// See Note [Call continuations].
#[derive(Clone)]
pub enum Rest {
    Next(Pc),
    Resume(SubPc, Rc<dyn Fn(&mut Specializer, &mut Owner, Rc<Context>) -> BlockId>),
}

impl Rest {
    fn block(&self, vm: &mut Specializer, owner: &mut Owner, ctx: Rc<Context>) -> BlockId {
        match self {
            Rest::Next(pc) => vm.version(owner, *pc, ctx),
            Rest::Resume(_, resume) => resume(vm, owner, ctx),
        }
    }

    /// The pc the code after the call is at, for traces.
    #[cfg(feature = "tracing")]
    fn pc(&self) -> Pc {
        match self {
            Rest::Next(pc) => *pc,
            Rest::Resume(at, _) => at.0,
        }
    }
}

/// A Lua call laid out, which its continuation may inline: the block and offset of its `LuaCall`,
/// its point, the callee's prototype, and the context at the call and its B. See Note [Inlined
/// calls].
struct InlineCall {
    block: BlockId,
    off: usize,
    pc: SubPc,
    callee: LProto<'static, 'static>,
    calling: Rc<Context>,
    b: usize,
}

/// How many inlined calls deep code can be. See Note [Inlined calls].
pub(crate) const MAX_INLINE_DEPTH: u8 = 2;
/// Whether a call inside an instruction is inlined. See Note [Call continuations].
const INLINE_RESUMES: bool = true;
/// The most an inlined callee's code costs, less its credit. See Note [Inlined calls].
const MAX_INLINE_COST: usize = 48;
/// The credit for each guard of an inlined callee's code the caller's facts can stand for. See Note
/// [Inlined calls].
const REUSED_GUARD_CREDIT: usize = 4;
/// The upvalues of each frame, from the first, that have a cell. See Note [Upvalue cells].
pub const UPVALUE_CELLS: usize = 8;
/// The upvalue cells of a JIT code's activation: its own frame's and each inlined call's.
pub const CELLS: usize = UPVALUE_CELLS * (MAX_INLINE_DEPTH as usize + 1);
const _: () = assert!(CELLS <= u32::BITS as usize);

/// Whether calls inline: unless `LUNACY_NO_INLINE` is set, to compare. See Note [Inlined calls].
fn inlining() -> bool {
    static INLINES: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LUNACY_NO_INLINE").is_none());
    *INLINES
}

/// What a sealed call's code may compile inline: `LUNACY_SEAL_BUDGET` if set, to compare, else
/// nothing. See Note [Sealed inlined calls].
fn seal_budget() -> isize {
    static BUDGET: std::sync::LazyLock<isize> = std::sync::LazyLock::new(|| {
        std::env::var("LUNACY_SEAL_BUDGET").ok().and_then(|budget| budget.parse().ok()).unwrap_or(0)
    });
    *BUDGET
}

/// The seal of the inlined call `ctx` is the code of, if it is sealed and its code can leave for its
/// callee's own version: unless `LUNACY_NO_SEAL` is set, to compare. See Note [Sealed inlined
/// calls].
fn seal(ctx: &Context) -> Option<Rc<Cell<Option<isize>>>> {
    static SEALS: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LUNACY_NO_SEAL").is_none());
    let frame = ctx.inline.last().filter(|frame| *SEALS && !frame.continuation.is_null() && ctx.top.is_none())?;
    // SAFETY: an inlined call's continuation lives as long as the code.
    let continuation = unsafe { &*frame.continuation };
    (continuation.sealed.get().is_some() && matches!(continuation.after, After::Version(..))).then(|| continuation.sealed.clone())
}

/// Whether `ctx` is the code of a sealed inlined call past its budget, which leaves for its
/// callee's own version at its next pc. See Note [Sealed inlined calls].
fn sealed(ctx: &Context) -> bool {
    seal(ctx).is_some_and(|seal| seal.get().is_some_and(|budget| budget <= 0))
}

/// For each hash key `wanted` knows, the one of `known` that is the same key, as `(known, wanted)`
/// indexes: the same table, key and place, its table's and chain's keys matched too, whatever their
/// indexes. Each known key is matched at most once. None if one isn't known. See Note [Sealed
/// inlined calls].
fn matched(wanted: &[HashKey<'static, 'static>], known: &[HashKey<'static, 'static>]) -> Option<Vec<(u8, u8)>> {
    let mut map: Vec<(u8, u8)> = Vec::new();
    let mut pending: Vec<usize> = (0..wanted.len()).filter(|&to| !wanted[to].orphan()).collect();
    while !pending.is_empty() {
        let before = pending.len();
        let mut waiting = Vec::new();
        for to in pending {
            let want = &wanted[to];
            // The known key a wanted reference is, once that reference is matched.
            let resolved = |href: HashRef| map.iter().find(|&&(_, t)| t == href.0).map(|&(f, _)| HashRef(f));
            let place = match want.place {
                Place::Register => Some(Place::Register),
                Place::UserdataMetatable => Some(Place::UserdataMetatable),
                Place::Metatable(href) => resolved(href).map(Place::Metatable),
                Place::Index(href) => resolved(href).map(Place::Index),
            };
            let chain = want.chain.map(resolved);
            let (Some(place), false) = (place, chain.is_some_and(|chain| chain.is_none())) else {
                waiting.push(to);
                continue;
            };
            let chain = chain.flatten();
            let from = known.iter().enumerate().position(|(from, have)| {
                !have.orphan() && have.idx == want.idx && have.key == want.key && have.place == place && have.chain == chain && have.missing == want.missing
                    && !map.iter().any(|&(f, _)| f as usize == from)
            })?;
            map.push((from as u8, to as u8));
        }
        if waiting.len() == before {
            return None;
        }
        pending = waiting;
    }
    Some(map)
}

/// What the code of `ctx`, an inlined call's, knows as its own function's, with `upvalues`
/// upvalues: of what its own code names, its frame, its upvalues and the globals. Its hash keys
/// are left to be renumbered, so its shapes still name the inlined code's. See Note [Sealed inlined
/// calls].
fn standalone(ctx: &Context, upvalues: u8) -> Context {
    let slots = ctx.types.len();
    let mut own = Context::new(slots);
    own.types = ctx.types.clone();
    own.promoted = ctx.promoted.clone();
    let map: Vec<(Root, Loc)> = (0..slots).map(|slot| Root::Slot(slot as u16))
        .chain((0..upvalues).map(Root::Upvalue))
        .chain(ctx.values.roots().filter(|root| matches!(root, Root::Global(_))))
        .map(|root| (root, Loc::root(root)))
        .collect();
    own.values = ctx.seen().view(&map);
    own
}

/// `own` knowing the hash keys `known` as `map` moves them, to `len` indexes: their tables and
/// chains, and its shapes, renamed to match, and what isn't moved forgotten. See Note [Sealed
/// inlined calls].
fn renumbered(own: &Context, known: &[HashKey<'static, 'static>], map: &[(u8, u8)], len: usize) -> Context {
    let to = |href: HashRef| map.iter().find(|&&(from, _)| from == href.0).map(|&(_, to)| HashRef(to));
    let mut mine = own.clone();
    mine.hkeys = (0..len).map(|_| HashKey::free()).collect::<Vec<_>>().into();
    for &(from, at) in map {
        let mut hkey = known[from as usize].clone();
        hkey.place = match hkey.place {
            Place::Register => Place::Register,
            Place::UserdataMetatable => Place::UserdataMetatable,
            Place::Metatable(href) => Place::Metatable(to(href).expect("a moved key's table's key moved")),
            Place::Index(href) => Place::Index(to(href).expect("a moved key's table's key moved")),
        };
        hkey.chain = hkey.chain.map(|href| to(href).expect("a moved key's chain moved"));
        Rc::make_mut(&mut mine.hkeys)[at as usize] = hkey;
    }
    for ctype in mine.types.iter_mut() {
        if let CType::Shape(of, hrefs) = ctype {
            let kept: SmallVec<[HashRef; 4]> = hrefs.iter().filter_map(|&href| to(href)).collect();
            *ctype = if kept.is_empty() { CType::Type(*of) } else { CType::Shape(*of, kept) };
        }
    }
    mine
}

/// What a residual costs, as inlined code: nothing for the control flow around the code.
fn cost(res: &Residual) -> usize {
    match res {
        Residual::Jump(_) | Residual::PatchableJump(_) | Residual::Branch { .. } | Residual::Select(_) | Residual::Thunk(_) | Residual::Ret(..)
            | Residual::ReturnedFrom(_) | Residual::Arrive { .. } | Residual::Arrived { .. } | Residual::GC => 0,
        _ => 1,
    }
}

/// How many slots past the base of the outermost frame inlining it the frame of code of `ctx` is.
/// See Note [Inlined calls].
/// The slots of the frames `ctx` is inlined into no upvalue's cell is open onto, by their distance
/// below its frame's base, less one: each caller's it knew uncaptured at its call, as no code of the
/// call's frame captures one. See Note [Window memory].
fn apart_below(ctx: &Context) -> crate::window::Slots {
    let mut apart = crate::window::Slots::default();
    let mut base = 0;
    for frame in ctx.inline.iter().rev() {
        // SAFETY: an inlined call's continuation lives as long as the code.
        let caller = unsafe { &(*frame.continuation).caller };
        base += frame.a as usize + 1;
        for slot in (0..=frame.a as usize).filter(|&slot| caller.values.is_uncaptured(slot as u16)) {
            if base - slot - 1 < MAX_INLINE_SLOTS {
                apart.insert(base - slot - 1);
            }
        }
    }
    apart
}

/// Whether `key` is `__index`, whose hash keys are a chain's. See Note [Table metatables].
fn is_index_key(key: &LConstant<'_, '_>) -> bool {
    matches!(key, crate::chunk::Constant::String(s) if s.as_bytes() == b"__index")
}

/// `ctx` with `slots` slots from `from`, past the running function's registers, holding nothing
/// yet. See Note [Arithmetic metamethods].
fn reserve(ctx: &mut Rc<Context>, from: usize, slots: usize) {
    let ctx = Rc::make_mut(ctx);
    debug_assert_eq!(ctx.types.len(), from, "slots reserved past a frame's registers");
    ctx.types.resize(from + slots, CType::Unknown);
    ctx.values.reserve(from, slots);
}

fn inline_offset(ctx: &Context) -> usize {
    ctx.inline.iter().map(|frame| frame.a as usize + 1).sum()
}

/// The slots past the base of the outermost frame an inlined callee's frame may reach: the JIT's
/// window names them (`Slots`). See Note [Inlined calls].
const MAX_INLINE_SLOTS: usize = 256;

/// Whether the call at `pc` in `proto`, of R(A), makes a generic for's iterator: a JMP to a
/// TFORLOOP of the same A follows it. See Note [Inlined calls].
fn makes_iterator<C>(proto: &crate::chunk::FunctionBlock<'_, C>, pc: Pc, a: usize) -> bool {
    let instructions = &proto.instructions.items;
    let Some(jmp) = instructions.get(pc + 1).filter(|inst| inst.0.Opcode() == Opcode::JMP) else { return false };
    let target = ((pc + 2) as isize + crate::vm::sBx::unpack(jmp.0) as isize) as usize;
    instructions.get(target).is_some_and(|inst| inst.0.Opcode() == Opcode::TFORLOOP && crate::vm::ABC::unpack(inst.0).0 as usize == a)
}

/// For a Lua callee's continuation, which applies only what the callee's effects falsify: the
/// context `ctx` before the call of R(A), but for the callee's frame, from `a` on, and the slots
/// below it closures capture of `captured`. See Note [Call effects].
fn before_call(owner: &mut Owner, ctx: &Context, captured: &[usize], a: usize, contract: &Contract) -> (Rc<Context>, Rc<[usize]>) {
    let mut before = ctx.clone();
    for idx in a..before.types.len() {
        before.effect(Effect::Write(idx));
    }
    let frame = (a..before.types.len()).map(|idx| (idx, CType::Unknown)).collect();
    before.set_types(owner, frame, contract);
    let captured: Rc<[usize]> = captured.iter().copied().filter(|&slot| slot < a).collect();
    before.values.settle();
    (Rc::new(before), captured)
}

/// Whether a call of R(A) in `caller`, of the context `calling`, can inline `callee`, whatever its
/// code costs. See Note [Inlined calls].
fn inlines<C>(calling: &Context, caller: &crate::chunk::FunctionBlock<'_, C>, callee: &crate::chunk::FunctionBlock<'_, C>, a: usize) -> bool {
    inlining()
        && calling.inline.len() < MAX_INLINE_DEPTH as usize
        && inline_offset(calling) + a + 1 + callee.max_stack as usize <= MAX_INLINE_SLOTS
        && callee.is_vararg == 0
        && !core::ptr::eq(caller, callee)
        && callee.instructions.items.iter().all(|inst| !matches!(inst.0.Opcode(), Opcode::TAILCALL | Opcode::VARARG))
}

/// What an inlined callee's code costs and its credit. See Note [Inlined calls].
#[derive(Debug, Clone, Copy)]
struct InlineCost {
    cost: usize,
    reused: usize,
    /// The hash keys its code initializes on tables it finds itself, which the caller's facts
    /// can't stand for.
    found: usize,
}

impl InlineCost {
    fn inlines(self) -> bool {
        self.cost <= MAX_INLINE_COST + (REUSED_GUARD_CREDIT * self.reused).min(MAX_INLINE_COST)
    }
}

/// The context an inlined call in `caller`, of R(A) with operand B, enters the callee `proto`
/// with: the entry context a call has, and what the caller knows of the arguments it passes, as
/// the callee's parameters, and of its closure's upvalues, as the callee's own, for the inlined
/// call `frame`. See Notes [Inlined calls] and [Upvalue paths].
fn inline_entry<C>(caller: &Context, proto: &crate::chunk::FunctionBlock<'_, C>, a: usize, b: usize, frame: InlineFrame) -> Context {
    let mut entry = entry_context(caller, proto, a, b);
    let args = a + 1..a + 1 + (proto.param_count as usize).min(entry.types.len());
    let shifted = |slot: usize| args.contains(&slot).then(|| slot - a - 1);
    // The caller's hash keys, at their indexes, in the caller's witnesses: a parameter's are its
    // argument's, with its shape, and any other's are the caller's own, which no slot of the
    // callee names. See Note [Inlined calls].
    let slots = entry.types.len();
    entry.hkeys = caller.hkeys.iter().map(|hkey| {
        let mut hkey = hkey.clone();
        hkey.hazards = (0..slots).filter(|&slot| args.contains(&(a + 1 + slot)) && hkey.checked(a + 1 + slot)).collect();
        if !hkey.orphan() {
            hkey.idx = shifted(hkey.idx).unwrap_or(OUTER);
        }
        hkey
    }).collect::<Vec<_>>().into();
    for slot in args.clone() {
        if let CType::Shape(of, hrefs) = caller.slot(slot) && entry.types[slot - a - 1] == CType::Type(of) {
            entry.types[slot - a - 1] = CType::Shape(of, hrefs);
        }
    }
    let params = 0..(proto.param_count as usize).min(entry.types.len());
    let fields: Vec<[Label; 1]> = (0..proto.upval_count).map(|n| [Label::Upvalue(n)]).collect();
    let seen = caller.seen();
    // The caller's slots its upvalues hold, and its own callers'. See Note [Inlined calls].
    let mut outer: Vec<(u16, Root)> = fields.iter()
        .flat_map(|path| seen.members(Loc { root: Root::Slot(a as u16), path }))
        .filter_map(|root| match root {
            Root::Slot(slot) if slot as usize <= a => Some((a as u16 + 1 - slot, root)),
            Root::Outer(below) => Some((below + a as u16 + 1, root)),
            _ => None,
        })
        .chain([(1, Root::Slot(a as u16))])
        .collect();
    outer.sort();
    outer.dedup();
    let map: Vec<(Root, Loc)> = params
        .filter(|&param| entry.types[param] != CType::Type(LType::Nil))
        .map(|param| (Root::Slot(param as u16), Loc::root(Root::Slot((a + 1 + param) as u16))))
        .chain(fields.iter().enumerate().map(|(n, path)| (Root::Upvalue(n as u8), Loc { root: Root::Slot(a as u16), path })))
        // A callee's globals are its caller's. See Note [Field facts].
        .chain(caller.values.roots().filter(|root| matches!(root, Root::Global(_))).map(|root| (root, Loc::root(root))))
        // What it learns of the values it was passed, its return gives its caller. See Note [Inlined
        // calls].
        .chain(args.clone().map(|arg| (Root::Arg((arg - a - 1) as u8), Loc::root(Root::Slot(arg as u16)))))
        .chain(outer.iter().map(|&(below, root)| (Root::Outer(below), Loc::root(root))))
        .collect();
    entry.values = seen.view(&map);
    // Its frame is new: no closure has captured its slots.
    entry.values.enter(entry.types.len());
    // Its upvalues are its closure's.
    for (n, path) in fields.iter().enumerate() {
        let field = Loc { root: Root::Outer(1), path };
        if !entry.values.same(field, Loc::root(Root::Upvalue(n as u8))) {
            entry.values.link(Loc::root(Root::Outer(1)), path[0], Loc::root(Root::Upvalue(n as u8)));
        }
    }
    entry.inline = caller.inline.iter().cloned().chain([frame]).collect();
    entry.values.settle();
    entry
}
/// The context a call in `caller`, of R(A) with operand B, enters the callee
/// `proto` with. See Note [Call sites].
fn entry_context<C>(caller: &Context, proto: &crate::chunk::FunctionBlock<'_, C>, a: usize, b: usize) -> Context {
    let slots = proto.max_stack as usize;
    let mut entry = Context::new(slots);
    // Its frame is new: no closure has captured its slots. See Note [Value classes].
    entry.values.enter(slots);
    let passed = if b != 0 { Some(b - 1) } else { caller.top.map(|top| top.saturating_sub(a + 1)) };
    let Some(passed) = passed.filter(|_| proto.is_vararg == 0) else { return entry };
    for param in 0..(proto.param_count as usize).min(slots) {
        entry.types[param] = if param >= passed {
            CType::Type(LType::Nil)
        } else {
            match caller.slot(a + 1 + param) {
                CType::Shape(of, _) => CType::Type(of),
                ctype => ctype,
            }
        };
    }
    entry.values.settle();
    entry
}

/// The type of the only result a call in `ctx` of native `nf` in R(A) with operand B gives, if the
/// native declares it one of its arguments and the call passes that one. A shape is widened, as a
/// return's is. See Note [Library natives].
fn declared_result(nf: &crate::vm::NClosure, ctx: &Context, a: usize, b: usize) -> Option<CType> {
    let arg = nf.returns()?;
    let passed = if b != 0 { Some(b - 1) } else { ctx.top.map(|top| top.saturating_sub(a + 1)) };
    passed.filter(|&passed| arg < passed).map(|_| match ctx.slot(a + 1 + arg) {
        CType::Shape(of, _) => CType::Type(of),
        ctype => ctype,
    })
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub enum CType {
    /// Any value.
    Unknown,
    Type(LType),
    /// A number in either encoding, `Integer` or `Double`.
    Number,
    /// A table, or a userdata (Note [Userdata fields]), with these hash keys.
    Shape(LType, SmallVec<[HashRef; 4]>),
    NativeFunction(NClosure),
    /// A Lua function of this prototype: what its guards test, so not a GC reference.
    LuaFunction(LProto<'static, 'static>),
}

impl CType {
    /// Whether a block specialized to `self` is correct for a value of type
    /// `other`: `self` is `other`, or above it in the lattice. See Note
    /// [Version compatibility].
    pub(crate) fn accepts(&self, other: &CType) -> bool {
        match (self, other) {
            (a, b) if a == b => true,
            (CType::Unknown, _) => true,
            (CType::Number, CType::Type(LType::Integer | LType::Double)) => true,
            // A shape is above one with more hash keys: code knowing fewer of a table's keys is
            // correct where more are known, the context's hash keys accepting index by index.
            (CType::Shape(a, mine), CType::Shape(b, theirs)) => a == b && mine.iter().all(|href| theirs.contains(href)),
            // A shape or a function's identity is below its table or closure.
            (CType::Type(a), b) => b.as_ltype() == Some(*a),
            _ => false,
        }
    }

    /// The type's height in the lattice: how much it tells.
    fn depth(&self) -> usize {
        match self {
            CType::Unknown => 0,
            CType::Number => 1,
            CType::Type(LType::Integer | LType::Double) => 2,
            CType::Type(_) => 1,
            _ => 2,
        }
    }

    /// The most specific type accepting both.
    fn join(&self, other: &CType) -> CType {
        if self.accepts(other) {
            self.clone()
        } else if other.accepts(self) {
            other.clone()
        } else if CType::Number.accepts(self) && CType::Number.accepts(other) {
            CType::Number
        } else {
            match (self.as_ltype(), other.as_ltype()) {
                (Some(a), Some(b)) if a == b => CType::Type(a),
                _ => CType::Unknown,
            }
        }
    }

    /// The representation every value of this type has, if one does: what a
    /// shape or a function's identity is of, losing it.
    pub(crate) fn as_ltype(&self) -> Option<LType> {
        match self {
            CType::Unknown | CType::Number => None,
            CType::Type(ty) => Some(*ty),
            CType::Shape(of, _) => Some(*of),
            CType::NativeFunction(_) | CType::LuaFunction(_) => Some(LType::Closure),
        }
    }
}

impl std::fmt::Display for CType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CType::Unknown => write!(f, "?"),
            CType::Type(ltype) => ltype.fmt(f),
            CType::Number => write!(f, "number"),
            CType::Shape(of, shape) => write!(f, "{}shape({})", if *of == LType::Table { "" } else { "userdata " }, shape.iter().map(|hr| hr.0.to_string()).intersperse(",".to_string()).collect::<String>()),
            CType::NativeFunction(func) => write!(f, "native_fn({:?})", func),
            CType::LuaFunction(proto) => write!(f, "fn({:?})", proto),
        }
    }
}

// Note [Integers]
// ~~~~~~~~~~~~~~~
// A number is in the integer or the double encoding (Note [Integer encoding]), and its tag says
// which. The specialization context tracks its knowledge potentially fuzzier than that:
// `CType::Type(LType::Integer)` is a number in the integer encoding, `CType::Type(LType::Double)`
// one in the double encoding, and `CType::Number` a number in either, which no value's
// representation is. As the value carries its encoding, a context knowing less of it needs no
// code: a jump into a version typing a slot `Number` or `Unknown` enters it as it is, and generic
// code (a table, an upvalue, a native, a return) reads either.
//
// A constant an i32 holds exactly is an integer, unless it meets a double (Note [Widening]). Any
// other number is a double unless something narrows it to an integer, as LuaJIT narrows: a
// native's result and the generic paths' arithmetic are doubles. What narrows is a loop (below), a length, a bit
// operation, a typed integer op on integers, and `math.floor`, `math.ceil` and `math.abs` of a
// number they keep whole, each until its result first overflows (Note [Optimistic ops]). A constant an i32 holds exactly is a compile-time
// value either encoding can hold, so to an op asking for an integer (a constant guard for one,
// `IntegralK`) it is one: an integer register plus such a constant, or such a constant as an
// array key, is an integer op.
//
// Numeric operations should attempt to specialize on their operands' encoding where
// they can, so they don't require decoding at runtime. The integer encoding can only store small
// numbers, and so the result of arithmatic operations must be careful to check for overflow or
// non-integer results, with guards potentially transitioning the static type back to double.
//
// Discovery finds out the encoding with the type: a discovery thunk forced on a number types its
// slot `Integer` or `Double` and guards that, potentially from existing fuzzy information. A guard
// continues its generator a `SubPc` step for each level of the lattice it tests down to, so that
// both initial discovery and incremental refinement end at the same SubPc and can potentially
// reuse existing versions. See Note [Subblocks].
//
// Care must be taken with this, because the specializer tracking both encoding as well as the
// fuzzy "number" means that discovering *which* encoding causes the static type context to
// transition, potentially causing a new version of a block to be emitted. In practice this
// translates to eagerly typing FORPREP induction variables as integers, so that they aren't only
// discovered partway through a loop and cause recompilation, and arithmetic operations discover
// the types of their operands in a non-eager way that keeps their types stable when not demanded.
// FORPREP promotes each of its index, limit and step that is a double an i32 holds exactly to the
// integer encoding, as an optimistic op (Note [Optimistic ops]), so a loop over doubles that are
// whole, as every constant bound is, is an integer loop, and its index an array key.

/// Where a guard for `expected` continues its generator, with what, when the value's type is
/// `found`. Each step down the lattice translates into one SubPc step, so that continuing the
/// generator at different `found` but to the same `expected` reach the same state and so can be
/// potentially deduplicated. See Note [Subblock].
pub(crate) fn navigate(pc: SubPc, expected: &CType, found: &CType) -> (SubPc, ResumeArg) {
    match expected {
        // `Integer` is two levels, a `Number`, then the encoding; every `CType::Type` one. See Note [Integers].
        CType::Type(LType::Integer) if !CType::Number.accepts(found) => (pc.next_false(), ResumeArg::Failed),
        CType::Type(LType::Integer) if *found == CType::Type(LType::Integer) => (pc.next_true().next_true(), ResumeArg::Matched),
        CType::Type(LType::Integer) => (pc.next_true().next_false(), ResumeArg::Failed),
        expected if expected.accepts(found) => (pc.next_true(), ResumeArg::Matched),
        _ => (pc.next_false(), ResumeArg::Failed),
    }
}

// Note [Global caches]
// ~~~~~~~~~~~~~~~~~~~~
// Each GETGLOBAL and SETGLOBAL has a cache (`GlobalCache`) of where its global's
// value is in the global environment, so an access is a compare and a load, not
// a hash lookup. Where a global's value is goes in no context; what a guard found
// of its value does, as a fact about the global (Note [Field facts]), which a
// join keeps only where both paths have it.
//
// A cache holds the entry's address and `env_moves()` when it found it. The
// entry stays at that address until the environment's entries move, which only
// an insert of a new key (reallocating) or a clear does; those bump the counter
// (`Table::insert_hash`, `Table::clear_hash`), and a cache whose count differs
// looks the key up again. The table's epoch can't serve: a store changing a
// global's type bumps it too, which would miss every cache in a loop storing a
// global.
//
// The cache has a stable address (the specializer owns it), which is the window
// op's hole, so refilling it needs no change to compiled code.
//
// String method lookups are cached the same way (Note [String methods]). Inserting into the
// strings' table, or clearing it, moves its entries too, and bumps the same counter.
//
// A register may hold the environment too (`_G`, or an alias of it), with hash
// keys whose field types rely on its epoch. So a SETGLOBAL changing a value's
// type bumps the epoch, and makes hash keys of the same key check it again.

// Note [Field types]
// ~~~~~~~~~~~~~~~~~~
// A hash key's `known_type` is the type of its field's value, including a
// number's encoding. It has to be checked per table: `href_init` finds the key in
// whatever table reaches the code, and tables of the same shape can hold
// different types there (one table's field an integer, another's a double).
//
// So `href_init` is followed by a guard of the field's type, read through its
// witness (`GuardWitness`): the href thunk guards the type it finds when forced,
// and continues the instruction knowing it, for a load's slot and a store's
// `Retype` alike. A failure finds the field's type and guards that in turn, each
// type going on in a version of its own. `href_init` is itself a guard, of the
// key's place in the table, and its failure path, finding the key elsewhere,
// meets its pass at the field's guard.
//
// The type stays valid while the witness has the table's current epoch, because
// anything that changes a field's type bumps the epoch: a witness store per its
// `Retype` (never `Same` for an unknown type), and a generic store whose value's
// type differs. When an access finds the epoch changed, `HashGuard` checks the
// type again; if that fails it falls back to a fresh href, which guards the type
// again and can rejoin the blocks already compiled for it.
//
// Joining contexts that know different types of a field keeps its hash key, of
// their join: an integer on one way in and a double on another make it a
// `Number`, whose load gives its slot that type and leaves its encoding to the
// uses that test it; any other two make it `Unknown`, of no stable type, and a
// load through it guards the loaded slot instead (`FieldType`), the type found
// becoming the hash key's again. A hash key's type is `None` only while its
// index is free.
//
// A field's type is a representation, `Number` or `Unknown`, never a shape or a
// function's identity: those describe a register, not a field.
//
// A guard finding a field an integer is an origin of the integer type (Note
// [Contraction]), which the hash key carries, through joins of contexts agreeing on
// it and an inlined callee's return. A store making the field a double contracts the
// origins: the versions knowing the field an integer are forgotten, and each guard is
// rebuilt as one finding the field's type again. A table holding an integer only
// until its first store, as a loop's first pass over tables built from whole
// constants, so leaves the loop's versions to doubles, not joined with integer ones
// into `Number` where its points run out of versions. A guard is rebuilt once: one
// finding an integer again makes no origin, as a field genuinely of both stays so.
//
// A field's hash key on a slot has the same index on every path through the
// function's code whose witnesses it uses, and an inlined callee's on a table it
// was passed its caller's slot's: the index the first hash key for that field and
// slot was given. So paths learning the same fields in another order, as code
// runs before and after its calls are inlined, reach the same contexts, and a
// context knowing some of them reaches the versions compiled knowing fewer (Note
// [Version compatibility]). A path finding something else at that index gives the
// field a free one instead.

// Note [Table metatables]
// ~~~~~~~~~~~~~~~~~~~~~~~
// A table can have a metatable (`setmetatable`). When a lookup finds no value for a key, or a
// nil one, it continues in the metatable's `__index` table, and so on down the chain, as Lua's
// does. Only a table `__index` is supported, and no `__newindex`: setting a metatable that has
// one, or storing to a `__newindex` key, is not implemented.
//
// Every load that can find nil continues down the chain. The generic lookup does. A global
// leaves for it on a cold path when it loads nil. An array element exits when it loads nil, and
// the code after that exit looks the key up down the chain. An array load whose kind is known
// not to be nil can't find nil, and has no such exit.
//
// A load with a constant key follows the chain with hash keys. When its table lacks the key, or
// has it nil, and has an `__index` table, the load uses two more hash keys: one for the
// metatable's `__index` field, and one for the key in that table, which knows the type of the
// field found there. A table with no metatable pays nothing for chains.
//
// A hash key whose table lacks the key has no witness. It is checked by looking for the key
// again, which needs no state. A metatable is found from the table before it, not from a witness.
// So the only hash keys with witnesses are the `__index` ones and the one where the field is found,
// and each is checked by its epoch. The next table down the chain is found through an `__index`
// hash key's witness.
// The load continues this way for a bounded number of hops. A table without the key at the
// end of the chain is a load the hash keys don't handle. Once the generator knows of a chain,
// a later load of that key checks every hash key in it, and if any check fails the whole chain
// is found again. The chain's hash keys belong to its first one's register and go together.
// A load never uses a hash key whose field it knows is nil: the field might be found down a
// chain.
//
// Stores set the table's own field, so they never follow a chain.
//
// A table's epoch changes whenever what a lookup through it could find changes: a key inserted,
// its metatable set, or a metamethod's field stored to, whatever the value (a store usually keeps
// the epoch when it keeps the field's type).

// Note [Arithmetic metamethods]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// Arithmetic on operands that aren't both numbers calls a metamethod, as Lua's does. The handler
// is the left operand's metatable's field for the event, else the right one's. It is called with
// both operands, and its first result is the instruction's. Unary minus calls its handler with its
// operand twice. Without a handler it is Lua's error. Only a table's or a userdata's metatable is
// looked in. Length is a metamethod's only for a userdata, as a table's and a string's are their
// own: its handler is called with the operand and nil.
//
// The handler is found with a hash key, as a field down an `__index` chain is. A metatable is
// found through a hash key of its table, whose witness records which table it is, so the
// handler's hash key is at the metatable of that one. A table already reaching its metatable for
// a chain finds the handler at the same place. One that isn't uses a hash key with no key, which
// records the table and its epoch and can't miss. Each is checked as any other is, and if a check
// fails the handler is found again through the table's keyless hash key. The handler's hash key
// lives while the one it was found through does.
//
// A userdata's hash keys are into its `__index` table (Note [Userdata fields]), whose metatable
// isn't the userdata's. Its handler's hash key is at the userdata's metatable instead, found from
// its register: the metatable is fixed when the userdata is made, so nothing else needs to find
// it. That hash key lives with the register, in its shape beside its fields, which a field's
// lookup tells apart by place.
//
// The call needs the handler and its operands in consecutive slots, which no instruction reserves.
// They go past the running function's registers, as Lua's own stack top is past its frame. The
// frame grows to hold them only when such a call is first laid out, as it grows for an inlined
// callee's frame, and the context knows those slots only until the result is moved out. The call
// is then a call inside an instruction (Note [Call continuations]), and inlines as any other.

// Note [String methods]
// ~~~~~~~~~~~~~~~~~~~~~~
// In Lua, every string shares one metatable whose `__index` is the `string` library, so
// `s:lower()` calls `string.lower`. We look a string's fields up in that table (the strings'
// table) directly, with no further `__index` chain.
//
// A lookup with a constant key, such as a method call, goes through a per-site cache, like a
// global's (Note [Global caches]). We don't use hash keys for this: a hash key belongs to a
// register, and a register that holds a different string each time (a loop variable, say)
// would have to find the key again every time. The table is the same for every string, so
// caching the lookup site is enough.
//
// A lookup with any other key searches the table.

// Note [Userdata fields]
// ~~~~~~~~~~~~~~~~~~~~~~
// A userdata has no fields of its own: a field read from one is its metatable's `__index`
// table's, read raw, with no chain past it. So a register holding a userdata has hash keys as a
// table's register does, in that table's hash part, and a shape of its own representation
// (`CType::Shape`), which no table guard accepts. A userdata's metatable is fixed when it's
// made, but its metatable's `__index` is an ordinary field: what reaches the table, from
// `href_init` and from every epoch check, reads it again, and a userdata without an `__index`
// table has no hash keys, as a table without the key.
//
// That table can change with no write to the register, so a witness records which table it's into,
// and an epoch check fails for another table as for another epoch (Note [Hash witnesses]). A check
// is made where one would be for a table, and also after a store through a hash key into an
// `__index` field, which only makes hash keys of the same key check again; a store into a hash
// part through no hash key already makes every hash key check again.

/// Whether a jump forgets a type of a register holding no local in scope at
/// its target, which may still be an expression's temporary (`a and b or c`).
fn forgotten(ctype: &CType) -> bool {
    *ctype != CType::Unknown
}

/// Whether a jump to a target where the registers from `live` on hold no local
/// forgets anything of `ctx`: those registers' types (`forgotten`), and the
/// fragile facts about them.
fn forgets(ctx: &Context, live: usize) -> bool {
    (live..ctx.types.len()).any(|idx| forgotten(&ctx.types[idx]) || ctx.values.has(Root::Slot(idx as u16)))
}

// Note [Jumped-to contexts]
// ~~~~~~~~~~~~~~~~~~~~~~~~~
// A jump forgets what it knows of the registers holding no local in scope at its target, so that
// paths differing only in temporaries they are done with share the target's version. A temporary
// can be live across a jump, though: a LOADBOOL that skips the next instruction writes the
// register its pair's other LOADBOOL does, whose path falls through to the same target knowing its
// type, and what the target does with it (return it, pass it) needs it; a CLOSURE's jump past its
// pseudo-instructions leaves its closure in a temporary until it is returned or stored. Such a
// jump keeps what it knows of the register its instruction wrote: its type, and its value's class
// (Note [Value classes]), so both ways in agree.

/// Forget, for a jump to a target where the registers from `live` on hold no
/// local, those registers' types and the fragile facts about them, but `kept`'s.
fn forget_dead(owner: &mut Owner, ctx: &mut Context, live: usize, kept: Option<usize>, contract: &Contract) {
    let dead = (live..ctx.types.len()).filter(|&idx| forgotten(&ctx.types[idx]) && Some(idx) != kept).map(|idx| (idx, CType::Unknown)).collect();
    ctx.set_types(owner, dead, contract);
    for idx in (live..ctx.types.len()).filter(|&idx| Some(idx) != kept) {
        ctx.effect(Effect::Write(idx));
    }
}

// Note [Dynamic guards]
// ~~~~~~~~~~~~~~~~~~~~~~
// A `GuardDynamic` residual's test is a window op that reads its operands and selects its exit, 1
// to pass and 0 to fail (Note [Window exits]), and is otherwise pure. Its two edges continue the generator at
// different `SubPc`s, resumed with `Matched` or `Failed`, so their versions are told apart by the
// outcome and needn't differ in context: a test can speculate on what no ctype names, like whether
// a key is in a table's array part (`InArray`), for the instruction's next op alone. Nothing
// records it, so nothing invalidates it: the guard tests it each run.
//
// `GuardDynamic` performs biasing of the branch layout towards the first seen
// input that forces compilation of the branch, identical to normal guards.
//
// With feature `no_dynamic_guards`, every such yield
// fails statically instead, to measure the blocks the guards cost (`just
// graph-guards`).

// Note [Narrowing]
// ~~~~~~~~~~~~~~~~
// A double an i32 holds exactly can be narrowed to the integer encoding where an integer pays: a
// loop's index, limit and step, a generic loop's variables, and an array key. `Narrow` of a slot
// the context types `Double` ends its block in a thunk; forced on a double an i32 holds exactly, it
// narrows the slot in place by an optimistic op (`ToInteger`), whose hot way continues with the
// slot an integer and its cold way with it a double, and forced on any other value it continues
// with it a double, no narrowing ever tried at runtime. A slot of any other type isn't narrowed:
// one of unknown type is most often of another type than a double, and narrowing it would end its
// block for nothing. A slot typed `Integer` is one already, at the same `SubPc` as the narrowed hot
// way, so the code after both is one version: in a loop, the first iteration narrows its counter,
// and the rest compute on an integer. A whole constant is loaded as an integer already (Note
// [Widening]): narrowing a slot holding one uses its fact, and nothing more. A slot stored into an
// array part the context knows holds integers is narrowed as a loop's counter is, by its value at
// runtime: a whole double computed elsewhere keeps the array of the integer kind.

// Note [Widening]
// ~~~~~~~~~~~~~~~
// A constant an i32 holds exactly is loaded in the integer encoding: whole numbers a program
// writes are most often counted, indexed and compared as integers, and arithmetic of an integer
// with a double reads the integer as a double (Note [Integers]), at no cost to its other uses.
// Its load introduces a fact that the slot holds the constant, until something writes the slot,
// which records where it was loaded (Note [Contraction]).
//
// Where the constant meets a double it is better loaded as one: where another version at the same
// point, or the join of the versions there, types its slot a double or `Number`, as a sum a loop
// starts from `0` meets the double from its back edge; and where it is stored into an array known
// to hold doubles, which an integer would make mixed. There its load is rebuilt to load it as a
// double, so every path from it computes on the double, and reaches the versions the double
// does. Until the rebuild, a store into an array known to hold doubles widens the slot in place,
// and stores a constant operand in the double encoding.
//
// A use of the constant as an integer that pays for it (a loop's index, limit or step, an array
// key) relies on the fact and consumes it: the slot's type then says what the fact would, and a
// rebuild to a double, which would undo what the use relies on, is refused. A guard finding out
// the slot's type at runtime consumes it too, deciding how the slot is used instead (one the
// context answers decides nothing). A constant no load made, as a promote's guarded value, has no
// load to rebuild, and isn't consumed. Where the fact is never used, the code it was carried through
// is contracted. A whole constant passed to a function, stored into a table or an upvalue, or
// passed to a native is the integer it was loaded as: a callee's versions, and a table's other
// values, are out of the load's rebuild's reach. One a field store takes as its operand is stored
// as an integer too, but where the field is known to hold doubles, or both encodings (`Number`):
// there as a double.
//
// A field holding integers in some tables and doubles in others is a `Number` where both reach
// the same code, and a number stored into it there goes in as a double, the field then known to
// hold doubles: so a loop over such tables holds integers in them only on its way in, and goes
// round on doubles, in the versions every table of doubles reaches. A field only ever written
// whole stays an integer. See Note [Field types].

// Note [Contraction]
// ~~~~~~~~~~~~~~~~~~
// A fact the context carries can be worth nothing: no code relies on it before it is dropped,
// yet every version it reaches is told apart from the one a path without it gets, so code without
// the fact is compiled a second time. A loop's first iteration, entered with a constant its
// counter starts from, is compiled apart from the iterations after, which enter without it, and
// never rejoins them.
//
// A fact introduced where its introduction can be rebuilt records that origin: the block, where
// in it, and the generator there, which can be resumed in the context without the fact. Each
// context the fact flows into shares its set of origins: a version reached by another path with
// an equal fact adds that path's origins, as does a join keeping the fact. Code relying on the
// fact marks its origins used.
//
// When a version is about to be compiled for a context, and a version at the same point differs
// from it only in having more facts, all with origins and none used, the duplicate need not
// exist: those origins are queued for contraction. So too the other way, whichever path comes
// first: where the context differs from a version only in having more facts, all with origins
// and none used, the context drops them, reaching the version, and their origins are queued. So
// too if the context's own facts the version lacks each say otherwise about something one of
// those facts is about, as a slot holding one constant on one path and another on the other:
// neither is worth keeping where they meet, and
// the context drops its own there. So too when the versions at a point are joined: the facts of
// theirs the join drops, all with origins and none used, are worth nothing past it. And when a
// version's slot holding an unused constant holds another type in the context: the version is
// kept for the type, and the constant contracted out of it. A contraction forgets every version carrying
// a fact with one of the origins, and rebuilds each origin's block from where it introduced the
// fact, as if it never had: the code after is compiled again, without the fact, and reaches the
// versions every other path does. Code forgotten is never entered again, but what is already
// running it can finish, as it is correct where the fact holds. So contraction waits until
// neither the interpreter nor a frame returning will run code past an origin's introduction, and
// is dropped if an origin has JIT code, or a fact was used since. The residual where the origin
// introduced the fact then becomes a thunk: code entering the block from its start ends there, as
// the JIT and the trimming below read it, and the residuals after it are dead. Forced, the thunk
// compiles the code from the origin again, as any thunk lays out its code (Note [Thunk stitching]):
// in place, truncating the dead residuals. Origins sharing a residual share its thunk too: the
// earliest's, whose code loads the rest again as each one's contraction decided.
//
// A fact can be rebuilt from the same origin another way: a constant that meets a double (Note
// [Widening]) is loaded as a double instead, so every path from its load computes on the double.
// A store widening it in place still writes the double until the rebuild, which waits and is
// dropped as a contraction is. An origin needn't introduce a fact: an integer op is rebuilt to compute in the
// double encoding once its result doesn't fit (Note [Optimistic ops]).
//
// Rebuilding replaces code, and the blocks only that code reached are then unreachable: no other
// code jumps to them, and nothing that runs (the code running, a frame returning, a handler)
// reaches them. JIT code is entered only
// as its block is, so it keeps alive only what it reaches when its block is reached. Versions are
// no roots, as only code that runs finds one again: versions reaching each other, as a caller's and
// the callee's it calls, are reached or not together. An unreachable one is forgotten, as a
// contraction's are, once its point has all the versions it can have and needs the room for one
// more, the oldest first, one for each new version: until then a path reaching one again, as a
// thunk forced into code that finds it, takes it as it is, with its JIT code. A peel makes its
// versions in the order it learns its facts, so the newest knows the most.
//
// Edges are removed only by rebuilding. So a block of the replaced code that other code jumps to
// stays reached until a later rebuild cuts that code off, whose replaced code reaches the block
// again. One only what is running reaches gains no edge but from a lookup finding its version, and
// may stop being reached as soon as what runs moves on, so it is checked again each time a thunk is
// forced, from what is running alone, until nothing reaches it.
//
// An origin's rebuild is kept for its point in the function: code compiled there again, as a
// rebuild of an origin before it in the same code compiles it again, takes the same answer
// instead of introducing the fact or asking again. An origin is rebuilt once; the fact may be
// introduced again by other paths, which may be contracted in turn. Each contraction replaces code carrying the fact with code that doesn't, so
// it ends, and a fact some code finds a use for before its duplicate appears is kept.

/// Whether an integer op's overflow rebuilds it to compute in doubles (Note [Optimistic ops]);
/// set `LUNACY_NO_OVERFLOW_REBUILD` for no rebuild, to compare.
fn overflow_rebuilds() -> bool {
    static REBUILDS: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LUNACY_NO_OVERFLOW_REBUILD").is_none());
    *REBUILDS
}

// Note [Quotients]
// ~~~~~~~~~~~~~~~~
// Lua's `/` is a double's division, so `math.floor(n / k)` divides in doubles and rounds back,
// though for an integer `n` and a positive whole `k` it is the floored integer division of `n` by
// `k`, a shift where `k` is a power of two. A division of an integer slot by such a constant gives
// its result's value a field, the integer it is the quotient of (`Label::Quotient`); `math.floor`
// of a value with that field computes the floored division from a slot holding the integer
// instead. The division itself is still computed, for any other reader. The field is dropped at
// jumps, as an element's table is (Note [Array kinds]), so it never tells versions apart: a
// division and its floor are one block's.

// Note [Optimistic ops]
// ~~~~~~~~~~~~~~~~~~~~~
// An op can do its common case on its hot path and the rest on its cold path (Note [Cold
// stencils]), and select which it took, 0 or 1. Yielded as `OptimisticExec`, the op
// is followed by a `Branch` to two ways on: its generator continues on the hot one, resumed with
// `Matched`, and on the cold one, behind a thunk, only once it is taken, resumed with `Failed`. So
// the code after the op can know what its common case gives, as an integer op's result in the
// integer encoding (Note [Integers]), while the rarer case still has its result, from the cold
// path, and a way on knowing that instead. Unlike a dynamic guard's test (Note [Dynamic
// guards]), the op is an op: it writes its outputs either way.
//
// An integer op whose result can overflow is laid out the first time it runs, as a guard is: if
// its result doesn't fit for its operands then, it computes in the double encoding, with no
// integer way at all. If it fits, it is the optimistic integer op, from an origin to rebuild it
// from (Note [Contraction]), until its result first overflows: then the op is rebuilt to compute in
// the double encoding, so its result is a double on every path, and the code only its integer
// result reached is unreachable, and forgotten. Values
// that fit only some of the time, as sums of bit operations' results often do, so get one version
// of the code after them instead of one for each encoding they turn up in. An op whose block has
// JIT code by its first overflow keeps both ways.
//
// In JIT code the `Branch` tests no `select`, as a guard's copy tests none (Note [Guard
// stencils]): the op's hot path falls through to the hot way, as the next block if
// it is laid out next, and its cold stencil, which ends in a jump to its site record's
// continuation (Note [Cold stencils]), continues at the cold way, laid out after the
// region's blocks, as such an op's record's continuation.

/// The type of a constant, as a value: a number is a double. See Note
/// [Integers].
fn constant_ctype<S: PartialEq + Eq>(k: &crate::chunk::Constant<S>) -> CType {
    match k {
        crate::chunk::Constant::Nil => CType::Type(LType::Nil),
        crate::chunk::Constant::Bool(_) => CType::Type(LType::Bool),
        crate::chunk::Constant::Number(_) => CType::Type(LType::Double),
        crate::chunk::Constant::String(_) => CType::Type(LType::String),
    }
}

/// Whether a constant is a number an i32 holds exactly.
/// Whether a whole constant's slot typed `ty` elsewhere meets a double there, so the
/// constant is better loaded as one. See Note [Widening].
fn meets_double(ty: &CType) -> bool {
    matches!(ty, CType::Type(LType::Double) | CType::Number)
}

fn integral_constant<S: PartialEq + Eq>(k: &crate::chunk::Constant<S>) -> bool {
    matches!(k, crate::chunk::Constant::Number(n) if is_integer(n.0))
}

/// The type of a constant to a guard for `expected`: a number an i32 holds
/// exactly is an integer to a guard for one, which its op then takes as an
/// integer (`IntegerK`), else as `constant_ctype` says. See Note [Integers].
fn constant_ctype_for<S: PartialEq + Eq>(k: &crate::chunk::Constant<S>, expected: &CType) -> CType {
    match expected {
        CType::Type(LType::Integer) if integral_constant(k) => CType::Type(LType::Integer),
        _ => constant_ctype(k),
    }
}

// Note [Version compatibility]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// A block specialized to a context is correct for any values its types
// describe, so a jump may enter a version whose context *accepts* its own:
// slot by slot the same type or one above it in the lattice
//
//   Unknown  >  Number  >  Integer or Double
//   Unknown  >  each other LType,  Table > a shape,  Closure > a known function
//
// (and a shape is above one with more hash keys). A version for a table in a slot
// is correct for a shape there, and one for a shape for a shape with more hash
// keys: the jump's hash keys on it past the version's are extra keys the version
// doesn't know, as below. The join relies on this, widening shapes to tables. So
// a caller learning a new field of a table, as an inlined callee's hash keys come
// back to it, reaches the versions compiled knowing fewer of its fields.
//
// Hash keys are compared index by index, since the version's blocks read
// witnesses at those indexes. At each index the version's hash key must be the
// jump's key of the same table, with a type accepting the jump's, and may claim
// an aliasing check only if the jump's has done it too. An orphan accepts
// anything, including no hash key. Extra hash keys the jump has beyond the
// version's are simply unknown to it: their witnesses get overwritten.
//
// A bytecode pc's first `MAX_VERSIONS` contexts each get a version. A jump past
// that enters the accepting version that loses the least lattice height; if none
// accepts, it gets a version for the join of its context and every existing
// one's. Where their hash keys differ, the join forgets all shapes and hash
// keys.
//
// Only jumps to a pc go through this. A block continuing a generator inside an
// instruction (a subblock) depends on that generator's own state as well as on
// its context, so it is only entered from the same context. Every cycle goes
// through a jump, so bounding the versions jumps enter bounds the subblocks;
// `HARD_MAX_VERSIONS` enforces it. The versions of a pc for an inlined call's
// site are bounded apart from its others (Note [Inlined calls]).

/// The versions of a pc before jumps to it reuse one. See Note [Version compatibility].
const MAX_VERSIONS: usize = 3;

/// The values one version of a promote tests before it returns its argument
/// unspecialized. See Note [Promoted values].
pub const PROMOTE_VALUES: usize = 8;
/// The values a promote has versions for, past which it promotes no other.
/// See Note [Promoted values].
const PROMOTE_SITE_VALUES: usize = 512;
/// The versions of a pc, or of a point in its instruction, past which
/// specialization panics. See Note [Version compatibility].
const HARD_MAX_VERSIONS: usize = 16;

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct Context {
    pub types: SmallVec<[CType; 8]>,
    pub hkeys: Rc<Vec<HashKey<'static, 'static>>>,
    /// The frame's top, as a slot, when the instruction before left it at one
    /// the specializer knows. See Note [Known top].
    pub top: Option<usize>,
    /// What the specializer assumes and no guard checks: what it knows of the values its places
    /// hold. See Note [Fragile information].
    pub values: Values,
    /// The inlined call whose callee's frame this is, if it is one. See Note [Inlined calls].
    pub inline: Vec<InlineFrame>,
    /// The value each promote this path last passed through promoted, by the
    /// promote's pc, in pc order. See Note [Promoted values].
    pub promoted: SmallVec<[(Pc, i32); 2]>,
}

// Note [Promoted values]
// ~~~~~~~~~~~~~~~~~~~~~~~
// `jit.promote(v)` returns `v`, and specializes the code after it to `v`'s value, as a meta-tracer
// does with the values it is told to treat as constants: an interpreter written in Lua promotes
// its program counter and the instruction there, and its dispatch loop's code is compiled once per
// guest instruction, the guest's control flow its edges.
//
// A promote ends its block in a thunk. Forced, it guards its argument equal to the integer it holds
// then (`EqualsK`), and the code past the guard is a version for that value: the context records
// it in `promoted`, by the promote's pc, and that the argument's slot holds it, as a constant. The guard's other way promotes again, so a site seeing
// several values tests them in turn, up to `PROMOTE_VALUES`, past which it returns its argument
// unspecialized. A promote whose argument the context knows is a constant needs no guard.
//
// A site's values are bounded too: it has versions for the first `PROMOTE_SITE_VALUES` values it
// sees, and returns any other unspecialized. Code past a promote is compiled once per value, so
// promoting what takes many values, as a loop's counter, costs a version per value up to there;
// an interpreter's program counter takes one per guest instruction.
//
// A promoted value isn't a fact about a slot: it says which value the path's last pass through a
// promote had, and holds until the path passes through it again, whatever is written since. So it
// is part of a version's identity, as an inlined frame is (`same_point`): versions with different
// promoted values are never compared, joined or counted together, and `MAX_VERSIONS` bounds each
// value's versions apart. That is what makes a loop over an interpreter's instructions one per
// guest instruction: the loop's back edge, though it overwrote the promoted program counter, still
// carries the value of the instruction just run, so the loop's head has a version per guest
// instruction, and the promote there tests only the values seen after that instruction, most
// often one. Promoted values are per activation: a function's entry has none.

// Note [Array kinds]
// ~~~~~~~~~~~~~~~~~~
// A table's array part has a kind: the representations of the values stored in it since it was
// last emptied, one bit each, which every store sets with no test. It is of a single kind when one
// bit is set, and mixed once two are. A kind only widens while the array holds values, so a table
// of a single kind holds only values of it.
//
// The context learns kinds as fragile information, as one representation or mixed (`Kind`); it
// learns them from elements, so never knows an array empty. A load from an array part of known
// kind has that type with no test. Any other load's slot is an element of its table (`ElementOf`),
// and a guard finding out its representation, if the array's kind is that representation, tests
// the array's kind in place of the element's: an element loaded before is covered, as the kind
// only widened since, and the kind is known after (`Kind`). An array that isn't of the element's
// representation has the element tested, as any value. A loop's first iteration learns the kinds
// of the arrays it reads elements of, so its later iterations, versioned for what the back edges
// carry, read them unguarded. The kind of a table an upvalue holds is known as the upvalue's, so
// it holds past each load of the upvalue (Note [Upvalue paths]).
//
// A guard finding out the representation of an element of a mixed array knows that too
// (a `Mixed` kind): it stays mixed however it is stored into, and a store into it needn't
// widen its kind, which no guard then tests.
//
// Every store into an array part widens its kind, but for a value of a kind the context knows the
// array has, or an element of the same array, which its kind covers. A store that widens may be
// into any table the context knows the kind of, through another slot, so it keeps only the known
// kinds of the value's representation. One that doesn't changes no table's kind, so it keeps every
// known kind: an array keeps its kind, and one known to be of another kind isn't the one stored
// into, as an array part has one kind. This is the type-based alias analysis kinds give: stores
// into an array of integers leave what is known of arrays of booleans or functions.

// Note [Fragile information]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~
// Fragile information is speculation the specializer assumes under a closed-world model, with no
// guard to check it: once established, a fact holds until an effect the specializer sees could
// falsify it, where it is dropped without repair. Every effect that could falsify a fact must be
// visible; where the closed world can't be shown to hold, such as across code the specializer
// doesn't see, all that code could falsify is dropped. The known top (Note [Known top]) is information of this kind.
//
// It is in the context, as what is known of the values its places hold (`Context::values`; Note
// [Value classes]), so it is part of every block's key. A block compiled
// relying on a fact is only entered by paths that established it and kept it since, as any path
// reaching a block with an equal context shares it. It is per activation: a function's entry block
// has none, and a call's continuation only what the callee's effects keep (Note [Call effects]).
//
// Effects come from the residuals as they are yielded (`Context::effect`). A window op writes the
// slots its accesses say it writes (`Effect::Write`), an exec those it says it writes, else any
// slot (`Effect::WriteAny`; it runs no Lua code), a call that isn't a window op or a pure native's
// (Note [Library natives]) is `Effect::Opaque`: code it doesn't see may write any table,
// upvalue or global, but no slot of the frame but those the call writes, its own and its
// callee's from its function's on, and those closures captured, which are written apart. So a
// fact that a slot holds a constant survives it, and every other fact goes. What a residual can't show a
// yield says (`YieldOp::Effect`: SETUPVAL's `Effect::SetUpvalue`). A store into a table is always
// yielded as one, `Effect::ArrayStore` or the hash hazards it sets: an exec's writes are of its own
// frame, and a caller sees only the store (Note [Call effects]).
//
// An effect falsifies what it writes (`Context::effect`): a written place moves to a class of its
// own, and a domain of facts says which other effects its facts survive. A new domain is a variant
// of `Known`, its key, and where it is established.
//
// Now that you have background of what a fragile fact is, why do we have them? LBBV naturally
// peels one interation of loops during compilation; there is no CFG analysis that identifies a
// loop header as such, and so the body is compiled as a normal block, with an initial static
// context. The static context *out* of that loop body, if it is different than the initial
// conditions of the loop, cause a second version of the loop body to be compiled, and this
// continues to fixpoint (but usually only after a single peel).
//
// In order to take advantage of information that was discovered in the peeled loop, we want to
// populate the context with as much information as we can so that the *second* version may take
// advantage of it. However, we don't want to carry around the information in a way that is
// sensitive to being individually invalidated: if we had a set of information `N` wide, a loop
// carrying one invalidation per backwards edge may drop a single fact from the set at a different
// position each time, and cause `2^n` combination repeatedly compiling the same loop.
//
// Instead the versions of a pc whose types and hash keys are compatible are kept ordered by
// inclusion of their facts, domain by domain. A context reaching the pc forgets the least it must
// to keep that order, against its nearest compatible versions, as LBBV picks a version. Forgetting
// is always sound, since a version relying on less accepts any context knowing more, and n facts
// of a domain then give at most n + 1 versions for it. Domains are kept apart
// so that facts of one, established and lost on their own schedule, never cost another's: a fact
// is forgotten in one domain alone, and a class split keeps every fact it had. A join of versions
// keeps what a version knowing nothing in a domain doesn't know there.
//
// Which facts a path keeps depends on the order paths are compiled in. Facts established before a
// loop's paths diverge reach every back edge, and are kept by all of them; a path that establishes
// more than an existing version keeps them in a version of its own; and a path whose facts are
// incomparable with one compiled before it keeps only those the two share.

/// What the values in a place are: all of one representation, or not. A known
/// array part's kind (Note [Array kinds]), or a hash key's field's type (Note
/// [Field types]).
#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub enum Kind {
    Of(LType),
    Mixed,
}

impl Kind {
    /// Whether a value of representation `t` may be one of this kind.
    pub fn holds(self, t: LType) -> bool {
        self == Kind::Of(t) || self == Kind::Mixed
    }

    /// The type of a value of this kind.
    pub fn ctype(self) -> CType {
        match self {
            Kind::Of(t) => CType::Type(t),
            Kind::Mixed => CType::Unknown,
        }
    }
}

impl std::fmt::Display for Kind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Kind::Of(t) => t.fmt(f),
            Kind::Mixed => write!(f, "mixed"),
        }
    }
}

// Note [Field facts]
// ~~~~~~~~~~~~~~~~~~
// A table's hash field and a global are places as an upvalue is (Note [Value classes]): a global a root, and a field an edge from the table's class, each by its name. A
// slot loaded from one is in its class, so what a guard finds of either is known of both, and a
// load needs no guard one before it passed: a global library's functions, or a machine's stacks
// kept in its fields, are known after their first guards. Only a table or a function is kept so: a
// load of anything else has only its type to guard, and its class would only tell versions apart.
// An inlined callee's globals are its caller's, and its parameters' fields its arguments'.
//
// A store with a key of a name may be into any table, the environment included, so it forgets
// every field and the global of that name, and one with an unknown key all of them.

// Note [Upvalue paths]
// ~~~~~~~~~~~~~~~~~~~~
// A fact about an upvalue is one about the value it holds (Note [Value classes]): the
// running function's own upvalue j is a root, and upvalue n of a closure is a field of the
// closure's class. Only a closure's prototype is known (what its identity guard compares), not
// the closure, so what is known of its upvalues is known of their values, not of its cells.
//
// A set of the running function's upvalue j makes it hold the value stored. Any closure field that
// isn't open onto a slot of the frame may name the same cell, sealed ones included, so each is
// forgotten. Callers see the set as an effect (Note [Call effects]). A sealed j is a closed cell,
// which is no slot, so they forget only their upvalues and their closures' fields that aren't open,
// and the closure called keeps its field sealed. Any other j may be open onto a slot a closure
// captured, so they forget those slots too.
//
// A closure made here knows its cells. One it captured from a slot is that slot while it is open,
// and from the close on is a sealed cell holding the value the slot had, with the slot's type. One
// it captured from the running function's upvalue holds that upvalue's value.
//
// Fields carry facts across inlined calls (Note [Inlined calls]). The callee enters with its own
// upvalue n holding what the closure's field n does, and its return gives the closure's fields
// what its own upvalues then hold, at a place of the caller's still holding the closure, and the
// slots its results go to what it knows of its results, a closure it made included. A caller
// making several calls of one closure learns at its first inlined call what every later one then
// knows.
//
// A slot loaded from an upvalue holds its value, so what either learns the other knows: the
// value's type (`Known::Type`) and, for a table, its array part's kind (`Known::Kind`). So a table
// an upvalue holds, loaded again each time it's used, keeps the kind a guard found once, until
// the upvalue is set or a store into some array part widens kinds.

/// What is known of a value, besides the type the slots holding it have: an upvalue's value's type
/// (`Type`, Note [Upvalue paths]), a table's array part's kind (`Kind`, Note [Array kinds]), and a
/// number constant an i32 holds exactly, with where it was loaded (`Constant`, Note [Widening]).
/// Each is a domain of its own. See Notes [Fragile information] and [Value classes].
#[derive(Clone)]
pub enum Known {
    Type(CType),
    Kind(Kind),
    Constant { value: i32, origins: Option<Origins> },
    /// The value is the table, boxed, and it is watched. See Note [Watched tables].
    Watched(u64),
    /// The value, boxed. See Note [Frozen tables].
    Value(u64),
    /// The value is a table that isn't watched. See Note [Watched tables].
    Unwatched,
}

/// The keys of `Known`'s domains.
pub const TYPE: u8 = 0;
pub const KIND: u8 = 1;
pub const CONSTANT: u8 = 2;
pub const WATCHED: u8 = 3;
pub const VALUE: u8 = 4;
pub const UNWATCHED: u8 = 5;
const KEYS: [u8; 6] = [TYPE, KIND, CONSTANT, WATCHED, VALUE, UNWATCHED];

/// What a context knows of values. See Note [Fragile information].
pub type Values = crate::classes::Classes<Known>;

impl Known {
    /// Where code introduced it, which can be rebuilt from there without it. See Note
    /// [Contraction].
    fn origins(&self) -> Option<&Origins> {
        match self {
            Known::Constant { origins, .. } => origins.as_ref(),
            _ => None,
        }
    }
}

// The origins are where a fact came from, not what it says: versions are told apart only by the
// fact.
impl PartialEq for Known {
    fn eq(&self, other: &Known) -> bool {
        match (self, other) {
            (Known::Type(a), Known::Type(b)) => a == b,
            (Known::Kind(a), Known::Kind(b)) => a == b,
            (Known::Constant { value: a, .. }, Known::Constant { value: b, .. }) => a == b,
            (Known::Watched(a), Known::Watched(b)) | (Known::Value(a), Known::Value(b)) => a == b,
            (Known::Unwatched, Known::Unwatched) => true,
            _ => false,
        }
    }
}

impl Eq for Known {}

impl Known {
    /// Whether it survives a trip: it wasn't learned through a watch. See Note [Watched tables].
    fn survives_trip(&self) -> bool {
        !matches!(self, Known::Watched(_))
    }
}

impl std::hash::Hash for Known {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Known::Type(ctype) => (TYPE, ctype).hash(state),
            Known::Kind(kind) => (KIND, kind).hash(state),
            Known::Constant { value, .. } => (CONSTANT, value).hash(state),
            Known::Watched(bits) => (WATCHED, bits).hash(state),
            Known::Value(bits) => (VALUE, bits).hash(state),
            Known::Unwatched => UNWATCHED.hash(state),
        }
    }
}

impl std::fmt::Debug for Known {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Known::Type(ctype) => write!(f, "{ctype}"),
            Known::Kind(kind) => write!(f, "kind {kind:?}"),
            Known::Constant { value, .. } => write!(f, "constant {value}"),
            Known::Watched(bits) => write!(f, "watched {bits:#x}"),
            Known::Value(bits) => write!(f, "value {bits:#x}"),
            Known::Unwatched => write!(f, "unwatched"),
        }
    }
}

impl crate::classes::ClassFact for Known {
    type Key = u8;
    fn key(&self) -> u8 {
        match self {
            Known::Type(_) => TYPE,
            Known::Kind(_) => KIND,
            Known::Constant { .. } => CONSTANT,
            Known::Watched(_) => WATCHED,
            Known::Value(_) => VALUE,
            Known::Unwatched => UNWATCHED,
        }
    }
    fn join(&self, other: &Self) -> Option<Self> {
        (self == other).then(|| self.clone())
    }
    fn implies(&self, weaker: &Self) -> bool {
        self == weaker
    }
}

/// The origins of a fact, shared by every context the fact flows into.
type Origins = Rc<TLCell<TlcOwner, Vec<Origin>>>;

/// Where code introduced a fact, which can be rebuilt from there without it.
/// See Note [Contraction].
type Origin = Rc<TLCell<TlcOwner, OriginState>>;

pub struct OriginState {
    /// Rebuilds the code from the introduction, resuming its generator with
    /// how: without the fact, or with the constant loaded as an integer. Taken
    /// once.
    rebuild: Option<Box<dyn FnOnce(&mut Specializer, &mut Owner, ResumeArg)>>,
    /// The block introducing it, which rebuilding truncates at `offset`.
    block: BlockId,
    offset: usize,
    /// The function and the place in it of the code it introduces. The answer its rebuild takes is
    /// kept for that place.
    proto: LProto<'static, 'static>,
    pc: SubPc,
    /// Whether code relied on the fact, which then isn't contracted.
    used: bool,
}

// Note [Single-use hash keys]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~
// A hash key pays for its witness at every access that makes one: the witness is written, its
// slot made, the frame's top raised. It pays that back only through later accesses, which find the
// field again from the witness and know its type. A field read once each time through a loop, of
// a table only that pass has, never repays it.
//
// So a hash key that a load makes has an origin, from which the load can be rebuilt without it
// (Note [Contraction]). Each later access through the hash key marks the origin used. When a
// context forgets the hash key with its slot's shape, or the hash key's frame ends, and no
// access but the load used it, the load is contracted. A hash key that an inlined callee's return
// hands to its caller lives on in the caller's code, and isn't forgotten. Rebuilt, the load
// makes no hash key. It reads the table's own field from the pair it last found the field in, and
// probes by the key's hash out of line only when that pair isn't the key's. A load whose table
// lacks the field the first time it runs is laid out to expect that again, and probes in line.
// For a table lacking its own field, a second op follows the `__index` chain: it reads the field
// from the pair it last found it in, in the metatable's `__index` table, and follows the rest of
// the chain out of line. Each field's hash key has the same index on every path (Note [Field
// types]), so the code after the hash key is forgotten is the same whether it was ever made, and
// is reached by both.

/// The origins of either set, as one set.
fn join_origins(owner: &Owner, mine: Option<Origins>, theirs: Option<&Origins>) -> Option<Origins> {
    match (mine, theirs) {
        (Some(mine), Some(theirs)) if !Rc::ptr_eq(&mine, theirs) => {
            let mut joined = owner.ro(&mine).clone();
            joined.extend(owner.ro(theirs).iter().filter(|origin| !owner.ro(&mine).iter().any(|known| Rc::ptr_eq(known, origin))).cloned());
            Some(Rc::new(TLCell::new(joined)))
        },
        (mine, theirs) => mine.or_else(|| theirs.cloned()),
    }
}

/// The origins of the hash keys that contexts forget unused, for the specializer to contract. See
/// Note [Single-use hash keys].
#[derive(Clone, Default)]
pub struct Contract(Rc<RefCell<Vec<Origin>>>);

impl Contract {
    /// Report `key`, which a context forgets at `at`. Its origins are contracted if no access but
    /// the one making it used it.
    fn forgotten(&self, owner: &Owner, key: &mut HashKey<'_, '_>, _at: &'static str) {
        let Some(made) = key.made.0.take() else { return };
        let unused = owner.ro(&made).iter().all(|origin| !owner.ro(origin).used);
        #[cfg(feature = "tracing")]
        crate::tracing::instant("spec", "hkey_forget", &[("origin", key.origin.into()), ("unused", (unused as u64).into()), ("at", _at.into())]);
        if unused {
            self.0.borrow_mut().extend(owner.ro(&made).iter().cloned());
        }
    }

    /// The origins waiting to be contracted, which stop waiting.
    fn take(&self) -> Vec<Origin> {
        std::mem::take(&mut *self.0.borrow_mut())
    }
}

// Note [Conservative information]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// What a context knows is conservative: joins, version limits and call effects all make it forget,
// and forgetting is always correct, as code knowing less only checks more. So code must never take
// what isn't known for its opposite: a field not known open isn't known closed. Feature
// `conservative_information` tests it. It counts each yield the specializer handles, and after the
// one the test chooses applies an effect: to the context before the next instruction compiled, as
// an instruction's own yields rely on its context staying what it was, or to the context of the
// next version or subblock made, whichever comes first, as one may be entered knowing less than
// the code leading to it (a join at the version limit, a guard that can't make one of its own).
// The context forgets what the effect would falsify. A run whose output changes relies on
// knowledge the effect took.

/// Yields the specializer has handled on this thread, and the one an effect is applied at. See Note
/// [Conservative information].
#[cfg(feature = "conservative_information")]
pub mod conservative {
    use std::cell::Cell;

    thread_local! {
        /// The yields handled so far.
        pub static TICKS: Cell<u64> = const { Cell::new(0) };
        /// The yield an effect is applied at, and which of `EFFECTS`, if any.
        pub static AT: Cell<Option<(u64, usize)>> = const { Cell::new(None) };
        /// The effect chosen at it, applied before the next instruction compiled.
        static PENDING: Cell<Option<super::Effect>> = const { Cell::new(None) };
    }

    /// The effects a context can be made to forget by, whatever it holds.
    pub const EFFECTS: [super::Effect; 5] = [super::Effect::Opaque, super::Effect::WriteAny, super::Effect::AnyUpvalue, super::Effect::ArrayStore(None), super::Effect::Trip];

    /// Count a yield, and at the chosen one, hold its effect to apply.
    pub(super) fn tick() {
        let tick = TICKS.with(|ticks| {
            ticks.set(ticks.get() + 1);
            ticks.get()
        });
        if let Some((at, effect)) = AT.with(Cell::get) && at == tick {
            PENDING.with(|pending| pending.set(Some(EFFECTS[effect % EFFECTS.len()])));
        }
    }

    /// The effect chosen, once: applied between instructions, as an instruction's own yields rely
    /// on its context staying what it was, or to the context of the next block made, as a version
    /// or a subblock may be entered knowing less than what led to it.
    pub(super) fn pending() -> Option<super::Effect> {
        PENDING.with(Cell::take)
    }

    /// `ctx`, less what the effect chosen falsifies, if it is still to be applied. Only what it
    /// knows: its inlined calls' frames stay as they were, as no code they run had the effect.
    pub(super) fn forget(ctx: std::rc::Rc<super::Context>) -> std::rc::Rc<super::Context> {
        let mut ctx = ctx;
        if let Some(effect) = pending() {
            let known = std::rc::Rc::make_mut(&mut ctx);
            let inline = known.inline.clone();
            known.effect(effect);
            known.inline = inline;
            known.values.settle();
        }
        ctx
    }
}

/// What fragile information an operation may falsify. See Note [Fragile
/// information].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Effect {
    /// The stack slot is written.
    Write(usize),
    /// Any stack slot may be written.
    WriteAny,
    /// The upvalue is set.
    SetUpvalue(usize),
    /// Some upvalue, of any closure, is set.
    AnyUpvalue,
    /// Code the specializer doesn't see runs: every fact is dropped.
    Opaque,
    /// A value of the representation (`None` if not known) is stored in some
    /// table's array part.
    ArrayStore(Option<LType>),
    /// A watched table's watchpoint trips: what was learned through a watch is dropped. See Note
    /// [Watched tables].
    Trip,
    /// A table is watched: no table is known not to be. See Note [Watched tables].
    Watch,
}

// Note [Call effects]
// ~~~~~~~~~~~~~~~~~~~
// What a callee did that its caller can see is a join of effects (`Effects`): the representations
// it stored into some table's array part, whether it set some upvalue, whether it stored into some
// table's hash part (the environment's included), and at the top, opaque: code the specializer
// never saw ran. The callee's own frame is its own, and nothing it does there is seen.
//
// Each prototype has the join of the effects of every residual compiled for it so far
// (`Specializer::effects`), which only grows. It is kept out of the context, so it never makes a
// version of its own: whatever path code for the prototype is compiled on adds to the one join. A
// call adds its callee's effects once its continuation knows them (Note [Call continuations]),
// and opaque where nothing does: a call to a native that isn't pure (Note [Library natives]), a call the call site doesn't specialize, and a continuation that doesn't know the
// return.
//
// A return reads its prototype's join when it runs, and returns it with the id of what it returns
// (`RETURNED | effects << EFFECTS_SHIFT | id`). Code only runs once compiled, so the join then
// covers everything the returning activation did. A continuation guarding on that value knows the
// callee's effects: it continues from the caller's context before the call, less what they may
// have falsified (`Effects::apply`). Once a prototype's join grows, its returns fail the guards of
// continuations compiled for the smaller one, and fall through to new ones.

/// What a callee did that its caller can see, a join as a set of bits. See
/// Note [Call effects].
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Effects(pub u16);

impl Effects {
    pub const NONE: Effects = Effects(0);
    /// Some upvalue is set.
    pub const UPVALUE: Effects = Effects(1 << 8);
    /// Some table's hash part is stored into.
    pub const HASH: Effects = Effects(1 << 9);
    /// Some table is watched.
    pub const WATCH: Effects = Effects(1 << 11);
    /// A sealed cell is set. See Note [Upvalue paths].
    pub const CELL: Effects = Effects(1 << 12);
    /// Code the specializer never saw ran: every other effect too.
    pub const OPAQUE: Effects = Effects(Self::ARRAYS | Self::UPVALUE.0 | Self::HASH.0 | Self::WATCH.0 | Self::CELL.0 | Self::OPAQUE_BIT);
    /// The representations stored into some table's array part, as `LType::bit`s.
    const ARRAYS: u16 = {
        let mut bits = 0;
        let mut i = 0;
        while i < Self::REPRESENTATIONS.len() {
            bits |= Self::REPRESENTATIONS[i].bit() as u16;
            i += 1;
        }
        bits
    };
    const OPAQUE_BIT: u16 = 1 << 10;
    /// Every representation a value has, each's bit in `ARRAYS`.
    const REPRESENTATIONS: [LType; 8] = [LType::Nil, LType::Bool, LType::String, LType::Closure, LType::Table, LType::Integer, LType::Double, LType::Userdata];

    pub fn join(self, other: Effects) -> Effects {
        Effects(self.0 | other.0)
    }

    /// `effect` as its function's caller sees it: nothing, for one on the
    /// function's own frame.
    fn of(effect: Effect) -> Effects {
        match effect {
            Effect::Write(_) | Effect::WriteAny => Effects::NONE,
            Effect::SetUpvalue(_) | Effect::AnyUpvalue => Effects::UPVALUE,
            Effect::Opaque => Effects::OPAQUE,
            Effect::ArrayStore(None) => Effects(Self::ARRAYS),
            Effect::ArrayStore(Some(stored)) => Effects(stored.bit() as u16),
            // Its callers' code is replaced as it trips. See Note [Watched tables].
            Effect::Trip => Effects::NONE,
            Effect::Watch => Effects::WATCH,
        }
    }

    /// Drop from `ctx`, a caller's context before a call, what the callee's
    /// effects may have falsified. `captured` are the caller's slots below the
    /// call's its closures captured, which a set upvalue may be.
    fn apply(self, owner: &mut Owner, ctx: &mut Context, captured: &[usize], contract: &Contract) {
        // See Note [Upvalue paths].
        if self.0 & Self::CELL.0 != 0 {
            ctx.values.retain_roots(|root| !matches!(root, Root::Upvalue(_) | Root::Cell(_)));
            ctx.values.retain_fields(|label, target| !matches!(label, Label::Upvalue(_)) || matches!(target, Target::Open(_)));
        }
        if self.0 & Self::OPAQUE_BIT != 0 {
            ctx.effect(Effect::Opaque);
        }
        if self.0 & Self::UPVALUE.0 != 0 {
            ctx.effect(Effect::AnyUpvalue);
            for &slot in captured {
                ctx.effect(Effect::Write(slot));
            }
            ctx.set_types(owner, captured.iter().map(|&slot| (slot, CType::Unknown)).collect(), contract);
        }
        if self.0 & Self::HASH.0 != 0 {
            ctx.set_hazards(None, None);
        }
        if self.0 & Self::WATCH.0 != 0 {
            ctx.effect(Effect::Watch);
        }
        for stored in Self::REPRESENTATIONS.into_iter().filter(|stored| self.0 & stored.bit() as u16 != 0) {
            ctx.effect(Effect::ArrayStore(Some(stored)));
        }
        // What the call did, the code `ctx` is of did too, for its own caller to see.
        ctx.inlined(self);
    }
}

// Note [Errors]
// ~~~~~~~~~~~~~~
// An error is any value, raised by a native (its `Err`), by `error`, or by the run loop for a
// call of what isn't a function. It is pending on the run's state until the run loop unwinds
// it; JIT code raising one exits to the run loop first, as it does for a trap.
//
// A protected call (`pcall`) is laid out at its call site as a call of its first argument
// between pushing a handler and popping it: the callstack's depth at the call, the slot its
// results go to, how many it wants, and the block the code after it continues at. Unwinding
// pops the innermost handler and the frames above its depth, closing their upvalues as their
// returns would, and continues after the call with false and the error as its results. An
// error with no handler ends the program. `error` adds no position to a message, whatever its
// level.
//
// The code after a protected call knows nothing of its results, and its effects are opaque:
// the call may have stopped anywhere. A `pcall` whose call site doesn't specialize its callee
// has no handler pushed for it, and raises an error instead.

// Note [Known top]
// ~~~~~~~~~~~~~~~~
// A CALL with C = 0 leaves every result from R(A) up, and the frame's top
// (`RunState::top`) past them; the instruction after it, a CALL, RETURN or
// SETLIST with B = 0, takes its operands from there to the top. Lua 5.1 emits
// such a pair for a call that is another call's last argument, as in
// `bor(x, band(y, z))`.
//
// A call run as a native's window op (Note [Native windows])
// returns exactly one result, so after one with C = 0 the context records the
// top as the slot past R(A) (`Context::top`), and a CALL with B = 0 after it
// knows its arguments: it can run as a window op in turn. Every other
// instruction forgets the top, and a version with no top accepts one with a
// top. So that the top in memory is right wherever the context doesn't know it,
// the window op's call stores it too (`SetTop`).

impl Context {
    /// A context knowing nothing of `slots` slots.
    pub fn new(slots: usize) -> Self {
        Self {
            types: smallvec::smallvec![CType::Unknown; slots],
            hkeys: Rc::default(),
            top: None,
            values: Values::default(),
            inline: Vec::new(),
            promoted: SmallVec::new(),
        }
    }

    /// The context with its free hash key indexes all alike, and none past its last hash key:
    /// contexts knowing the same hash keys are then equal, whatever was at their free indexes
    /// before. See Note [Version compatibility].
    fn canonical_free(mut ctx: Rc<Context>) -> Rc<Context> {
        settle(&mut ctx);
        if ctx.free_canonical() {
            return ctx;
        }
        let mut ctx = ctx;
        Rc::make_mut(&mut ctx).canonicalize_free();
        ctx
    }

    /// Whether its free hash key indexes are all alike, and none is past its last hash key.
    fn free_canonical(&self) -> bool {
        self.hkeys.iter().all(|hkey| !hkey.orphan() || *hkey == HashKey::free()) && self.hkeys.last().is_none_or(|hkey| !hkey.orphan())
    }

    /// Make its free hash key indexes all alike, and drop those past its last hash key.
    fn canonicalize_free(&mut self) {
        for hkey in Rc::make_mut(&mut self.hkeys).iter_mut().filter(|hkey| hkey.orphan()) {
            *hkey = HashKey::free();
        }
        while self.hkeys.last().is_some_and(|hkey| hkey.orphan()) {
            Rc::make_mut(&mut self.hkeys).pop();
        }
    }

    /// Whether `self` and `other` are at the same point of the code: in the same
    /// inlined call, past the same promoted values. Versions at different points
    /// are never compared. See Note [Promoted values].
    fn same_point(&self, other: &Context) -> bool {
        self.inline == other.inline && self.promoted == other.promoted
    }

    /// The path's promoted value for the promote at `site`, now `value`. See Note [Promoted values].
    fn promote(&mut self, site: Pc, value: i32) {
        match self.promoted.binary_search_by_key(&site, |&(at, _)| at) {
            Ok(i) => self.promoted[i].1 = value,
            Err(i) => self.promoted.insert(i, (site, value)),
        }
    }

    fn tostring(&self, owner: &Owner) -> String {
        format!("context([{}], hkeys: {}, fragile: {:?}{})",
            self.types.iter().map(|t| format!("{}", t)).intersperse(",".to_string()).collect::<String>(),
            self.hkeys.iter().map(|hk| hk.tostring(owner)).intersperse(",".to_string()).collect::<String>(),
            self.values,
            if self.promoted.is_empty() { String::new() } else { format!(", promoted: {:?}", self.promoted) },
        )
    }

    /// Drop what `effect` may falsify. See Notes [Fragile information] and [Upvalue paths].
    fn effect(&mut self, effect: Effect) {
        // See Note [Upvalue paths].
        if let Effect::SetUpvalue(j) = effect && self.values.sealed(Root::Upvalue(j as u8)) {
            self.values.write(Root::Upvalue(j as u8));
            if let Some(cell) = self.upvalue_cell(j) {
                self.values.write(Root::Cell(cell as u8));
            }
            self.values.retain_fields(|label, target| !matches!(label, Label::Upvalue(_)) || matches!(target, Target::Open(_)));
            self.inlined(Effects::CELL);
            return;
        }
        // A set of an upvalue may be of a caller's slot, or of another upvalue's. See Notes
        // [Inlined calls] and [Upvalue cells].
        if matches!(effect, Effect::SetUpvalue(_) | Effect::AnyUpvalue) {
            self.values.retain_roots(|root| !matches!(root, Root::Outer(_) | Root::Cell(_)));
        }
        match effect {
            Effect::Write(slot) => self.values.write(Root::Slot(slot as u16)),
            Effect::WriteAny => self.values.write_any(),
            Effect::SetUpvalue(j) => {
                self.values.write(Root::Upvalue(j as u8));
                self.values.retain_fields(|label, target| !matches!(label, Label::Upvalue(_)) || matches!(target, Target::Open(_)));
            },
            Effect::AnyUpvalue => {
                self.values.retain_roots(|root| !matches!(root, Root::Upvalue(_)));
                self.values.retain_fields(|label, target| !matches!(label, Label::Upvalue(_)) || matches!(target, Target::Open(_)));
            },
            // Code it doesn't see writes any table, upvalue or global, but no slot of the frame:
            // what slots the call does write are written apart. See Note [Fragile information].
            Effect::Opaque => {
                self.values.retain_fields(|_, _| false);
                self.values.retain_roots(|root| matches!(root, Root::Slot(_)));
                self.values.retain_facts(|fact| matches!(fact, Known::Constant { .. }));
            },
            // Any table may be the one stored into: one of kind `kind` keeps it only for a value
            // of that kind, and a mixed one stays mixed.
            Effect::ArrayStore(stored) => self.values.retain_facts(|fact| match fact {
                Known::Kind(kind) => *kind == Kind::Mixed || stored.is_some_and(|stored| *kind == Kind::Of(stored)),
                _ => true,
            }),
            Effect::Trip => self.values.retain_facts(Known::survives_trip),
            Effect::Watch => self.values.retain_facts(|fact| !matches!(fact, Known::Unwatched)),
        }
        self.inlined(Effects::of(effect));
    }

    /// Add `effects` to what the callee's code this is the context of may have done to its
    /// caller, if it is an inlined call's. See Note [Inlined calls].
    fn inlined(&mut self, effects: Effects) {
        if let Some(frame) = self.inline.last_mut() {
            frame.effects = frame.effects.join(effects);
        }
    }

    /// The kind of the array part of the table in slot `table`, if known. See
    /// Note [Array kinds].
    fn array_kind(&self, table: usize) -> Option<Kind> {
        self.kind(Root::Slot(table as u16))
    }

    /// The kind of the array part of the table `table` holds, if known.
    fn kind(&self, table: Root) -> Option<Kind> {
        match self.values.fact(Loc::root(table), KIND) {
            Some(Known::Kind(kind)) => Some(*kind),
            _ => None,
        }
    }

    /// Assume the array part of the table `table` holds has kind `kind`, wherever else the table
    /// is. See Notes [Array kinds] and [Upvalue paths].
    fn learn_kind(&mut self, table: Root, kind: Kind) {
        self.values.learn(Loc::root(table), Known::Kind(kind));
    }

    /// A root holding the table whose array part slot `slot`'s value was loaded from, if known:
    /// a slot, else an upvalue. See Note [Array kinds].
    fn element_of(&self, slot: usize) -> Option<Root> {
        let path = [Label::ElementOf];
        let members = self.values.members(Loc { root: Root::Slot(slot as u16), path: &path });
        members.iter().find(|root| matches!(root, Root::Slot(_))).or_else(|| members.iter().find(|root| matches!(root, Root::Upvalue(_)))).copied()
    }

    /// A slot holding the integer slot `slot`'s value is the quotient of, and the constant. See
    /// Note [Quotients].
    fn quotient(&self, slot: usize) -> Option<(usize, i32)> {
        let at = Loc::root(Root::Slot(slot as u16));
        self.values.labels(at).into_iter().find_map(|label| {
            let Label::Quotient(by) = label else { return None };
            let path = [label];
            self.values.members(Loc { root: at.root, path: &path }).into_iter().find_map(|root| match root {
                Root::Slot(of) => Some((of as usize, by)),
                _ => None,
            })
        })
    }

    /// The running function's upvalue whose value slot `slot` holds, if known.
    fn holds(&self, slot: usize) -> Option<u8> {
        self.values.members(Loc::root(Root::Slot(slot as u16))).into_iter().find_map(|root| match root {
            Root::Upvalue(j) => Some(j),
            Root::Slot(_) | Root::Global(_) | Root::Arg(_) | Root::Outer(_) | Root::Cell(_) => None,
        })
    }

    /// Whether a trip falsifies something it knows. See Note [Watched tables].
    fn trips(&self) -> bool {
        self.values.all_facts().any(|fact| !fact.survives_trip())
    }

    /// The slot of the table, and the name, of the field hash key `href` names: a string key of a
    /// table's own hash part. In an inlined callee, a caller's table is the parameter it was passed
    /// as, whose shape has its keys. See Note [Field facts].
    fn field_of(&self, href: HashRef) -> Option<(u16, u64)> {
        let hkey = self.hkeys.get(href.0 as usize).filter(|hkey| !hkey.orphan() && hkey.place == Place::Register)?;
        let crate::chunk::Constant::String(name) = &hkey.key else { return None };
        let table = if hkey.idx != OUTER {
            hkey.idx
        } else {
            (0..self.types.len()).find(|&slot| matches!(&self.types[slot], CType::Shape(_, hrefs) if hrefs.contains(&href)))?
        };
        Some((table as u16, name_hash(name.as_bytes())))
    }

    /// Slot `slot` was just loaded from `root` along `path`, a global or a field: it holds its
    /// value, of the type known of it. See Note [Field facts].
    fn loaded(&mut self, slot: usize, root: Root, path: &[Label]) {
        self.values.assign(Root::Slot(slot as u16), Loc { root, path });
        if let Some(Known::Type(ctype)) = self.values.fact(Loc::root(Root::Slot(slot as u16)), TYPE).cloned() && self.types[slot].accepts(&ctype) {
            self.types[slot] = ctype;
        }
    }

    /// A guard found `ctype` in slot `slot`, loaded from field `field` if any: each slot holding
    /// its value holds a value of it too, unless its type already tells more, and so does a global
    /// or a field whose value the slot holds. The place learns only of a table or a function: of
    /// any other value, the slot no longer holds the place's, as what it holds would only tell
    /// versions apart. See Note [Field facts].
    fn learn_held(&mut self, slot: usize, field: Option<HashRef>, ctype: CType) {
        let at = Loc::root(Root::Slot(slot as u16));
        for root in self.values.members(at) {
            if let Root::Slot(member) = root && self.types[member as usize].accepts(&ctype) {
                self.types[member as usize] = ctype.clone();
            }
        }
        let path;
        let field = match field.and_then(|href| self.field_of(href)) {
            Some((table, name)) => {
                path = [Label::Field(name)];
                Some(Loc { root: Root::Slot(table), path: &path })
            },
            None => None,
        };
        let held = self.values.members(at).iter().any(|root| matches!(root, Root::Global(_)))
            || field.is_some_and(|field| self.values.same(at, field));
        if !held {
            return;
        }
        if !matches!(ctype, CType::Type(LType::Table | LType::Userdata) | CType::LuaFunction(_) | CType::NativeFunction(_) | CType::Shape(..)) {
            self.values.write(Root::Slot(slot as u16));
            return;
        }
        self.values.learn(at, Known::Type(ctype));
    }

    /// Forget the fields and globals a store with a key named `stored` may change, or with none,
    /// every field and global: any table may be the one stored into. See Note [Field facts].
    fn forget_named(&mut self, stored: Option<u64>) {
        self.values.retain_fields(|label, _| !matches!(label, Label::Field(name) if stored.is_none_or(|stored| name == stored)));
        self.values.retain_roots(|root| !matches!(root, Root::Global(name) if stored.is_none_or(|stored| name == stored)));
    }

    /// Forget the fields a store through hash key `href` may change: those of its key's name, or
    /// with none, every field and global. A key no field names, not a string, is none of them.
    fn forget_fields(&mut self, stored: Option<HashRef>) {
        match stored {
            Some(href) => if let Some(crate::chunk::Constant::String(name)) = self.hkeys.get(href.0 as usize).map(|hkey| &hkey.key) {
                let name = name_hash(name.as_bytes());
                self.forget_named(Some(name));
            },
            None => self.forget_named(None),
        }
    }

    /// Assume the running function's upvalue `upvalue` holds a value of `ctype`, as does each slot
    /// holding its value, unless the slot's type already tells more.
    fn learn_upvalue(&mut self, upvalue: u8, ctype: CType) {
        for root in self.values.members(Loc::root(Root::Upvalue(upvalue))) {
            if let Root::Slot(slot) = root && self.types[slot as usize].accepts(&ctype) {
                self.types[slot as usize] = ctype.clone();
            }
        }
        self.values.learn(Loc::root(Root::Upvalue(upvalue)), Known::Type(ctype));
    }

    /// Slot `slot`'s type is found out at runtime: a fact that it holds a
    /// constant has had its use. See Note [Widening].
    fn used(&mut self, slot: usize) {
        let loc = Loc::root(Root::Slot(slot as u16));
        if self.values.fact(loc, CONSTANT).is_some_and(|fact| fact.origins().is_some()) {
            self.values.forget(loc, CONSTANT);
        }
    }

    /// Mark that code relies on the constant slot `slot` holds, so that it isn't
    /// contracted. See Note [Contraction].
    fn rely(&self, owner: &mut Owner, slot: usize) {
        if let Some(origins) = self.values.fact(Loc::root(Root::Slot(slot as u16)), CONSTANT).and_then(Known::origins) {
            for origin in owner.ro(origins).clone() {
                owner.rw(&origin).used = true;
            }
        }
    }

    /// Add the origins of `other`'s facts to those of the same facts of `self`,
    /// whose code `other`'s paths now reach. See Note [Contraction].
    fn adopt(&self, owner: &mut Owner, other: &Context) {
        for (root, fact) in self.values.rooted() {
            let Some(mine) = fact.origins() else { continue };
            let Some(theirs) = other.values.fact(Loc::root(root), fact.key()).filter(|theirs| *theirs == fact).and_then(Known::origins) else { continue };
            if Rc::ptr_eq(mine, theirs) {
                continue;
            }
            for origin in owner.ro(theirs).clone() {
                if !owner.ro(mine).iter().any(|known| Rc::ptr_eq(known, &origin)) {
                    owner.rw(mine).push(origin);
                }
            }
        }
    }

    /// The number constant slot `slot` holds, if a fact says. See Note
    /// [Narrowing].
    fn constant(&self, slot: usize) -> Option<i32> {
        match self.values.fact(Loc::root(Root::Slot(slot as u16)), CONSTANT) {
            Some(Known::Constant { value, .. }) => Some(*value),
            _ => None,
        }
    }

    /// The most direct way its code reads what `loc` holds. See Note [Reaching values].
    fn reach(&self, loc: Loc) -> Reach {
        let members = self.values.members(loc);
        let own = members.iter().find_map(|root| match root {
            Root::Slot(slot) => Some(*slot as isize),
            _ => None,
        });
        let outer = || members.iter().find_map(|root| match root {
            Root::Outer(below) => Some(-(*below as isize)),
            _ => None,
        });
        if let Some(slot) = own.or_else(outer) {
            return Reach::Slot(slot);
        }
        // A native's fact is of its code, and its value is the one cell it was made with. A Lua
        // function's is only of its prototype, which closure isn't known.
        if let Some(Known::Type(CType::NativeFunction(nf))) = self.values.fact(loc, TYPE) {
            return Reach::Native(LBoxed::box_lvalue(LValue::NClosure(*nf)).bits());
        }
        let upvalue = members.iter().find_map(|root| match root {
            Root::Upvalue(j) => Some(*j as usize),
            _ => None,
        });
        let unmade = self.inline.last().is_some_and(|frame| frame.made != Made::Yes);
        match upvalue {
            Some(index) if unmade => Reach::Closure { slot: -1, index },
            Some(index) => match self.upvalue_cell(index) {
                Some(cell) if self.cell_filled(index) => Reach::Cell { index, cell },
                cell => Reach::Upvalue { index, cell },
            },
            None => self.values.parents(loc).into_iter().find_map(|(root, label)| match (root, label) {
                (Root::Slot(slot), Label::Upvalue(n)) => Some(Reach::Closure { slot: slot as isize, index: n as usize }),
                (Root::Outer(below), Label::Upvalue(n)) => Some(Reach::Closure { slot: -(below as isize), index: n as usize }),
                _ => None,
            }).unwrap_or(Reach::Unknown),
        }
    }

    /// How many inlined calls deep the code this is the context of is.
    fn depth(&self) -> usize {
        self.inline.len()
    }

    /// The cell of the running function's upvalue `upvalue`, if it has one. See Note [Upvalue
    /// cells].
    fn upvalue_cell(&self, upvalue: usize) -> Option<usize> {
        (upvalue < UPVALUE_CELLS).then(|| self.depth() * UPVALUE_CELLS + upvalue)
    }

    /// Whether the running function's upvalue `upvalue`'s cell holds its value. See Note [Upvalue
    /// cells].
    fn cell_filled(&self, upvalue: usize) -> bool {
        self.upvalue_cell(upvalue).is_some_and(|cell| self.values.same(Loc::root(Root::Upvalue(upvalue as u8)), Loc::root(Root::Cell(cell as u8))))
    }

    /// The cells holding their upvalue's value where this is the context: its own frame's its
    /// facts are about, and every one of each caller's it is inlined into, whose facts the
    /// callee's about its callers' upvalues become on its return. See Note [Upvalue cells].
    fn filled_cells(&self) -> u32 {
        let mut cells = 0;
        for upvalue in 0..UPVALUE_CELLS {
            if self.cell_filled(upvalue) {
                cells |= 1 << self.upvalue_cell(upvalue).unwrap();
            }
        }
        let frame = (1u32 << UPVALUE_CELLS) - 1;
        for depth in 0..self.depth() {
            cells |= frame << (depth * UPVALUE_CELLS);
        }
        cells
    }

    /// The type of the running function's upvalue `upvalue`'s value, if known.
    fn upvalue(&self, upvalue: usize) -> Option<&CType> {
        match self.values.fact(Loc::root(Root::Upvalue(upvalue as u8)), TYPE) {
            Some(Known::Type(ctype)) => Some(ctype),
            _ => None,
        }
    }

    /// What is known once the upvalues open into slot `from` and up are closed: each holds the
    /// value its slot had, with the slot's type, but not that it is a constant, which only a
    /// slot's load is rebuilt for (Note [Widening]). See Note [Upvalue paths].
    fn closing(&self, from: usize) -> Values {
        let mut values = self.open_typed(from);
        values.close(from as u16);
        values
    }

    /// What another frame's view sees (`Values::view`): each slot an upvalue is open into has
    /// its type, as `closing`, but stays open, as its cell does.
    fn seen(&self) -> Values {
        self.open_typed(0)
    }

    /// The values, each slot from `from` on an upvalue is open into knowing its type and not that
    /// it is a constant.
    fn open_typed(&self, from: usize) -> Values {
        let mut values = self.values.clone();
        for slot in values.open_slots().into_iter().filter(|&slot| slot as usize >= from) {
            let at = Loc::root(Root::Slot(slot));
            if let Some(ctype) = self.value_type(slot as usize) {
                values.learn(at, Known::Type(ctype));
            }
            values.forget(at, CONSTANT);
        }
        values
    }

    /// What slot `slot`'s type says of its value wherever else it is, if anything: a shape's hash
    /// keys are the frame's, so a table's is only that it is one.
    fn value_type(&self, slot: usize) -> Option<CType> {
        match self.slot(slot) {
            CType::Unknown => None,
            CType::Shape(of, _) => Some(CType::Type(of)),
            ctype => Some(ctype),
        }
    }

    /// What `self` knows that `other` doesn't, as each root's facts, if that is all: none if it
    /// knows an equality, a field, or a fact only a field reaches, that `other` doesn't. See Note
    /// [Contraction].
    fn past(&self, other: &Context) -> Option<Vec<(Root, Known)>> {
        let mut split = self.values.clone();
        split.lower_partition(&other.values);
        if split != self.values {
            return None;
        }
        let rooted: Vec<(Root, Known)> = self.values.rooted()
            .filter(|&(root, fact)| other.values.fact(Loc::root(root), fact.key()) != Some(fact))
            .map(|(root, fact)| (root, fact.clone()))
            .collect();
        let mut rest = self.values.clone();
        for (root, fact) in &rooted {
            rest.forget(Loc::root(*root), fact.key());
        }
        rest.settle();
        KEYS.iter().all(|&key| {
            let mut lowered = rest.clone();
            lowered.lower_facts(key, &other.values);
            lowered == rest
        }).then_some(rooted)
    }

    /// Whether `self` and `other` differ at most in fragile information.
    fn alike(&self, other: &Context) -> bool {
        self.types == other.types && self.hkeys == other.hkeys && self.top == other.top && self.same_point(other)
    }

    /// The type of slot `idx`: unknown past the end.
    fn slot(&self, idx: usize) -> CType {
        self.types.get(idx).cloned().unwrap_or(CType::Unknown)
    }

    /// Whether a block specialized to `self` is correct in `other`. See Note
    /// [Version compatibility].
    fn accepts(&self, other: &Context) -> bool {
        self.accepts_layout(other) && self.values.accepts(&other.values)
    }

    /// Whether `self` accepts `other` but for their fragile information: its types, hash keys
    /// and top.
    fn accepts_layout(&self, other: &Context) -> bool {
        self.same_point(other) && self.hkeys.iter().enumerate().all(|(i, hkey)| {
            hkey.orphan() || other.hkeys.get(i).is_some_and(|theirs| hkey.accepts(theirs))
        })
            && (self.top.is_none() || self.top == other.top)
            && (0..self.types.len().max(other.types.len())).all(|idx| self.slot(idx).accepts(&other.slot(idx)))
    }

    /// Whether, but for their fragile information, one of `self` and `other` accepts the other.
    /// See Note [Fragile information].
    fn compatible(&self, other: &Context) -> bool {
        self.accepts_layout(other) || other.accepts_layout(self)
    }

    /// The lattice height `self` loses from `other`, which it accepts.
    fn distance(&self, other: &Context) -> usize {
        (0..self.types.len().max(other.types.len())).map(|idx| other.slot(idx).depth() - self.slot(idx).depth()).sum::<usize>()
            + other.values.size().saturating_sub(self.values.size())
    }

    /// Widen `self` to also accept `other`. Hash keys are joined one by one: a
    /// key both have at the same `HashRef`, of the same slot, stays, its field's
    /// type widened to both and checked only for the slots both check (a hazard
    /// either has, the join has). Any other is dropped: left an orphan, which
    /// `accepts` ignores, and forgotten by every shape listing it.
    fn join(&mut self, owner: &mut Owner, other: &Context, contract: &Contract) {
        let mut dropped: SmallVec<[HashRef; 8]> = SmallVec::new();
        let mut widened: Vec<(usize, CType)> = Vec::new();
        for idx in 0..self.types.len() {
            let joined = self.types[idx].join(&other.slot(idx));
            match (&self.types[idx], &joined) {
                (a, b) if a == b => {},
                // The same table, of which less is known: its hash keys the join's shape lacks go,
                // and the rest stay its own. See Note [Version compatibility].
                (CType::Shape(_, mine), CType::Shape(_, kept)) => {
                    dropped.extend(mine.iter().filter(|href| !kept.contains(href)).cloned());
                    self.types[idx] = joined;
                },
                _ => widened.push((idx, joined)),
            }
        }
        self.set_types(owner, widened, contract);
        if self.top != other.top {
            self.top = None;
        }
        // Domain by domain: a context knowing nothing in one doesn't drop what `self` knows
        // there. See Note [Fragile information].
        if other.values.equalities() > 0 {
            self.values.lower_partition(&other.values);
        }
        for key in KEYS.into_iter().filter(|&key| other.values.knows(key)) {
            self.values.lower_facts(key, &other.values);
        }
        self.values.for_each_fact_mut(|roots, fact| {
            let Known::Constant { origins, .. } = fact else { return };
            let theirs = roots.first().and_then(|&root| other.values.fact(Loc::root(root), CONSTANT)).and_then(Known::origins);
            *origins = join_origins(owner, origins.take(), theirs);
        });
        for (i, mine) in Rc::make_mut(&mut self.hkeys).iter_mut().enumerate() {
            match other.hkeys.get(i) {
                _ if dropped.contains(&HashRef(i as u8)) => {
                    mine.known_type = None;
                    mine.clear_checks();
                },
                Some(theirs) if theirs.idx == mine.idx && theirs.key == mine.key && theirs.place == mine.place && theirs.chain == mine.chain && mine.known_type.is_some() && theirs.known_type.is_some() => {
                    // A key either side found missing has no witness to check, and looking for
                    // the key again is correct either way.
                    mine.missing |= theirs.missing;
                    if mine.known_type != theirs.known_type {
                        mine.known_type = mine.known_type.as_ref().zip(theirs.known_type.as_ref()).map(|(mine, theirs)| mine.join(theirs));
                        mine.origins = FieldOrigins::default();
                    } else {
                        mine.origins = FieldOrigins(join_origins(owner, mine.origins.0.take(), theirs.origins.0.as_ref()));
                    }
                    mine.made = FieldOrigins(join_origins(owner, mine.made.0.take(), theirs.made.0.as_ref()));
                    mine.hazards.intersect_with(&theirs.hazards);
                },
                _ => {
                    mine.known_type = None;
                    mine.clear_checks();
                    dropped.push(HashRef(i as u8));
                },
            }
        }
        dropped.extend(self.fix_chains());
        let shapes: Vec<(usize, CType)> = (0..self.types.len())
            .filter_map(|idx| match &self.types[idx] {
                CType::Shape(of, hrefs) if hrefs.iter().any(|href| dropped.contains(href)) => {
                    let kept: SmallVec<[HashRef; 4]> = hrefs.iter().filter(|href| !dropped.contains(href)).cloned().collect();
                    Some((idx, if kept.is_empty() { CType::Type(*of) } else { CType::Shape(*of, kept) }))
                },
                _ => None,
            })
            .collect();
        self.set_types(owner, shapes, contract);
    }

    /// Set the types of slots. A hash key forgotten with its slot's shape that no access but the one
    /// making it used is reported to `contract`. See Note [Single-use hash keys].
    fn set_types(&mut self, owner: &mut Owner, ty_effects: Vec<(usize, CType)>, contract: &Contract) {
        for (idx, ty) in ty_effects {
            if idx > self.types.len() {
                self.types.resize(idx + 1, CType::Unknown);
            }
            // We may have shape(1) [hkey(1)], and then transiton a type back to an
            // ltable. Discovering the type again would transition to shape(2)
            // [hkey(1), hkey(2)] for no reason. We make sure to also forget about any
            // hkeys that are from the index we're forgetting about, first trying to
            // transition them to be owned by another shape that may be using the same
            // hkey instead (consider `local x = t; use(x.a); local y = x; x = nil;`,
            // where our move operator maintains types).
            // This does give us some slight block proliferation, since hkeys are still
            // path-dependent and you could end up with different indexes for hkeys,
            // and thus shape hrefs, depending on what other local variables you have
            // gotten rid of in your stack. It's probably possible to instead
            // de-duplicate structurally equivalent types in Specializer::find, however
            // that has the issue of runtime hash_witness entries referring to the same
            // path-dependent index and having to emit shuffles if you take a
            // de-duplicated branch but with different indexes.
            let mut dropped = SmallVec::new();
            if let CType::Shape(_, shape) = &self.types[idx] {
                // A shape it still has keeps its hash keys.
                let kept: SmallVec<[HashRef; 4]> = match &ty {
                    CType::Shape(_, kept) => kept.clone(),
                    _ => SmallVec::new(),
                };
                for (kidx, key) in Rc::make_mut(&mut self.hkeys).iter_mut().enumerate() {
                    if key.idx != idx || kept.contains(&HashRef(kidx as u8)) { continue; }
                    // Try to migrate
                    let mut migrated = false;
                    for (new_idx, other_type) in self.types.iter().enumerate() {
                        if new_idx == idx { continue; }
                        let CType::Shape(_, other_shape) = other_type else { continue };
                        let hr: u8 = kidx.try_into().expect("too many hkeys");
                        if other_shape.contains(&HashRef(hr)) {
                            warn!("migrating {} to stack slot {}", kidx, new_idx);
                            key.idx = new_idx;
                            migrated = true;
                            break;
                        }
                    }
                    if !migrated {
                        key.known_type = None;
                        contract.forgotten(owner, key, "shape");
                    }
                }
                // We can only remove hkeys at the end of the array for the same
                // reason of needing stable hash_witness indexes. For interior ones, we
                // can mark them free and try to re-use the index instead of pushing
                // to the array when we need a new HashKey in order to try and re-use
                // the slot (and potentially end up with the same pre-SetTypes context
                // entirely). See Note [Field types].
                dropped = self.fix_chains();
                while self.hkeys.last().is_some_and(|hkey| hkey.idx == idx && !kept.contains(&HashRef((self.hkeys.len() - 1) as u8))) {
                    Rc::make_mut(&mut self.hkeys).pop();
                }
            }
            self.types[idx] = ty;
            self.strip_shapes(&dropped);
            warn!("set types to {:?}", &self.types);
        }
    }

    /// `fix_chains`, and the heads that go out of every shape holding them.
    fn fix_shaped_chains(&mut self) {
        let dropped = self.fix_chains();
        self.strip_shapes(&dropped);
    }

    /// Hash keys `dropped` out of every shape holding them.
    fn strip_shapes(&mut self, dropped: &[HashRef]) {
        if dropped.is_empty() {
            return;
        }
        for ty in &mut self.types {
            if let CType::Shape(of, hrefs) = ty && hrefs.iter().any(|href| dropped.contains(href)) {
                hrefs.retain(|href| !dropped.contains(href));
                if hrefs.is_empty() {
                    *ty = CType::Type(*of);
                }
            }
        }
    }

    /// Keep the hash keys of `__index` chains whole: a chain's hash keys share
    /// its head's register, and go when any of them does. The heads that go,
    /// which shapes may hold. See Note [Table metatables].
    fn fix_chains(&mut self) -> SmallVec<[HashRef; 4]> {
        let mut dropped = SmallVec::new();
        loop {
            let mut changed = false;
            let len = self.hkeys.len();
            let live = |hkeys: &[HashKey], h: HashRef| hkeys.get(h.0 as usize).is_some_and(|hkey| !hkey.orphan());
            for i in 0..len {
                let hkey = &self.hkeys[i];
                let Some(next) = hkey.chain.filter(|_| !hkey.orphan()) else { continue };
                let whole = live(&self.hkeys, next) && match self.hkeys[next.0 as usize].place {
                    Place::Index(link) => live(&self.hkeys, link) && self.hkeys[link.0 as usize].place == Place::Metatable(HashRef(i as u8)),
                    _ => false,
                };
                if !whole {
                    Rc::make_mut(&mut self.hkeys)[i].known_type = None;
                    Rc::make_mut(&mut self.hkeys)[i].clear_checks();
                    if self.hkeys[i].place == Place::Register {
                        dropped.push(HashRef(i as u8));
                    }
                    changed = true;
                }
            }
            // The register of the chain each hash key down one is in.
            let mut reached: Vec<Option<usize>> = vec![None; len];
            for i in 0..len {
                if self.hkeys[i].place != Place::Register || self.hkeys[i].orphan() {
                    continue;
                }
                let idx = self.hkeys[i].idx;
                let mut at = i;
                while let Some(next) = self.hkeys[at].chain {
                    let next = next.0 as usize;
                    reached[next] = Some(idx);
                    if let Place::Index(link) = self.hkeys[next].place {
                        reached[link.0 as usize] = Some(idx);
                    }
                    at = next;
                }
            }
            // A metamethod's hash key lives while the hash key it finds its metatable through
            // does. See Note [Arithmetic metamethods].
            for i in 0..len {
                let hkey = &self.hkeys[i];
                if let Place::Metatable(h) = hkey.place && reached[i].is_none() && !hkey.orphan() && !is_index_key(&hkey.key)
                    && let Some(base) = self.hkeys.get(h.0 as usize).filter(|base| base.place == Place::Register && !base.orphan())
                {
                    reached[i] = Some(base.idx);
                }
            }
            for i in 0..len {
                if self.hkeys[i].place.own_register() || self.hkeys[i].orphan() {
                    continue;
                }
                match reached[i] {
                    Some(idx) => Rc::make_mut(&mut self.hkeys)[i].idx = idx,
                    None => {
                        Rc::make_mut(&mut self.hkeys)[i].known_type = None;
                        Rc::make_mut(&mut self.hkeys)[i].clear_checks();
                        changed = true;
                    },
                }
            }
            if !changed {
                return dropped;
            }
        }
    }

    /// A new hash key: at a free index, or a new one.
    fn alloc_hkey(&mut self, hkey: HashKey<'static, 'static>) -> HashRef {
        let hkey: HashKey<'_, '_> = hkey;
        match self.hkeys.iter().position(|hkey| hkey.orphan()) {
            Some(i) => {
                Rc::make_mut(&mut self.hkeys)[i] = hkey;
                HashRef(i as u8)
            },
            None => {
                let hr: u8 = self.hkeys.len().try_into().expect("too many hrefs");
                Rc::make_mut(&mut self.hkeys).push(hkey);
                HashRef(hr)
            },
        }
    }

    /// The hash keys of `head`'s chain, in the order each one's table is
    /// found: `head`, then each `__index` and the hash key it finds. See Note
    /// [Table metatables].
    fn chain_of(&self, head: HashRef) -> SmallVec<[HashRef; 7]> {
        let mut out = smallvec::smallvec![head];
        let mut at = head;
        while let Some(next) = self.hkeys[at.0 as usize].chain {
            if let Place::Index(link) = self.hkeys[next.0 as usize].place {
                out.push(link);
            }
            out.push(next);
            at = next;
        }
        out
    }

    /// How many `__index` hops down its register's chain `href`'s table is.
    fn chain_depth(&self, href: HashRef) -> usize {
        let mut depth = 0;
        let mut at = href;
        while let Place::Index(link) = self.hkeys[at.0 as usize].place {
            depth += 1;
            let Place::Metatable(before) = self.hkeys[link.0 as usize].place else { break };
            at = before;
        }
        depth
    }

    /// Where running code finds the table at `place`, and the `__index` hash key it is found
    /// through, if any. `userdata` is whether the register holds a userdata. See Note [Table
    /// metatables].
    fn table_at(&self, place: Place, userdata: bool) -> (TableAt, Option<HashRef>) {
        match place {
            Place::Register if userdata => (TableAt::UserdataIndex, None),
            Place::Register => (TableAt::Table, None),
            Place::UserdataMetatable => (TableAt::UserdataMetatable, None),
            Place::Index(link) => (TableAt::Index, Some(link)),
            Place::Metatable(before) => match self.hkeys[before.0 as usize].place {
                Place::Register if userdata => (TableAt::UserdataIndexMetatable, None),
                Place::Register => (TableAt::TableMetatable, None),
                Place::Index(link) => (TableAt::IndexMetatable, Some(link)),
                other => unreachable!("a metatable of a hash key at {other:?}"),
            },
        }
    }

    /// The check that hash key `href` of `tab` still holds. See Note [Table metatables].
    fn recheck(&self, tab: usize, href: HashRef) -> Residual {
        /// Whether hash key `href`'s witness is of `tab` at its epoch.
        #[inline(always)]
        fn holds(owner: &Owner, state: &RunState<'_, '_>, tab: Option<Tc<Table<'_, '_>>>, href: HashRef) -> bool {
            let witness = state.hash_witnesses[state.witness_base + href.0 as usize];
            tab.is_some_and(|tab| witness.table == tab.0.to_addr() && witness.epoch == tab.ro(owner).epoch)
        }

        // Whether hash key `href`'s witness still holds for the table found from the register. See
        // Note [Hash witnesses].
        windowed!(reads guard EpochHoldsOf, [href: HashRef], [AT: TableAt], |owner, state, base| (of) {
            holds(owner, state, register_table(owner, state, AT, of), href)
        });

        // `EpochHoldsOf` of a table found through `__index` hash key `link`.
        windowed!(reads guard EpochHoldsAt, [href: HashRef, link: HashRef], [AT: TableAt], |owner, state, base| () {
            holds(owner, state, linked_table(owner, state, AT, link), href)
        });

        // Whether a table found from the register still lacks a key. It checks a key found missing,
        // which has no witness. See Note [Table metatables].
        windowed!(reads guard StillLacksOf, [key: u64, hash: u64], [AT: TableAt], |owner, state, base| (of) {
            register_table(owner, state, AT, of).is_some_and(|tab| lacks(owner, &tab, key, hash))
        });

        // `StillLacksOf` of a table found through `__index` hash key `link`.
        windowed!(reads guard StillLacksAt, [key: u64, hash: u64, link: HashRef], [AT: TableAt], |owner, state, base| () {
            linked_table(owner, state, AT, link).is_some_and(|tab| lacks(owner, &tab, key, hash))
        });

        fn check<const AT: TableAt>(missing: bool, href: HashRef, key: u64, hash: u64, tab: usize, link: Option<HashRef>) -> Rc<dyn Window> {
            match (link, missing) {
                (None, false) => Rc::new(EpochHoldsOf::<AT>::new(href, &[tab])),
                (None, true) => Rc::new(StillLacksOf::<AT>::new(key, hash, &[tab])),
                (Some(link), false) => Rc::new(EpochHoldsAt::<AT>::new(href, link, &[])),
                (Some(link), true) => Rc::new(StillLacksAt::<AT>::new(key, hash, link, &[])),
            }
        }

        let hkey = &self.hkeys[href.0 as usize];
        let (key, hash) = key_hash(&hkey.key);
        let userdata = matches!(self.types[tab], CType::Type(LType::Userdata) | CType::Shape(LType::Userdata, _));
        let (at, link) = self.table_at(hkey.place, userdata);
        Residual::GuardDynamic(with_at!(at, check(hkey.missing, href, key, hash, tab, link)))
    }

    /// Set optimization hazards for a stack slot, potentially scoped to only information which
    /// can alias with a specific hash key, and potentially keeping intact information about a
    /// stack slot.
    /// Make every hash key of `key` check the epoch again.
    pub fn set_key_hazards(&mut self, key: &LConstant<'static, 'static>) {
        if self.hkeys.iter().any(|hkey| hkey.key == *key) {
            for hkey in Rc::make_mut(&mut self.hkeys).iter_mut().filter(|hkey| hkey.key == *key) {
                hkey.clear_checks();
            }
        }
    }

    pub fn set_hazards(&mut self, keep: Option<usize>, href: Option<HashRef>) {
        self.inlined(Effects::HASH);
        // The store changed the field, wherever it is. See Note [Field facts].
        self.forget_fields(href);
        let mut invalidate: Vec<usize> = (0..self.hkeys.len()).collect();
        if let Some(href) = href {
            // If we know we wrote to an href, then we can set hazards only on hkeys
            // that have the same key value: writing to `x.a` may invalidate `y.a`, but never
            // `y.b`.
            let hkey = &self.hkeys[href.0 as usize].key;
            // Writing `__index` may change which table a userdata's fields are in. See Note
            // [Userdata fields].
            let index = matches!(hkey, crate::chunk::Constant::String(s) if s.as_bytes() == b"__index");
            let types = &self.types;
            invalidate = self.hkeys.iter().enumerate()
                .filter(|(i, hk)| hk.key == *hkey || (index && matches!(types.get(hk.idx), Some(CType::Shape(LType::Userdata, _)))))
                .map(|(i, _)| i).collect();
        }
        if let Some(keep) = keep {
            invalidate = invalidate.drain(..).filter(|i| self.hkeys[*i].idx != keep).collect();
        }
        for invalid in invalidate {
            Rc::make_mut(&mut self.hkeys)[invalid as usize].clear_checks();
        }
    }
}

pub struct Specializer<'src, 'intern> {
    pub blocks: Vec<Block>,
    /// The function being specialized, or run: the prototype of the running frame's closure.
    pub proto: LProto<'src, 'intern>,
    #[cfg(feature = "jit")]
    pub jctx: JitContext,

    /// The global caches its blocks use, at stable addresses. See Note [Global
    /// caches].
    pub global_caches: Vec<Box<GlobalCache>>,
    /// The cells ops keep what they found in between their runs (`YieldOp::Hint`), one for each
    /// site, which every version of it shares.
    hints: HashMap<(LProto<'src, 'intern>, Pc, usize), Box<Cell<usize>>>,
    pub versions: std::collections::HashMap<
        LProto<'src, 'intern>,
        std::collections::HashMap<(SubPc, Rc<Context>), BlockId, rustc_hash::FxBuildHasher>, InternedHasher>,
    /// The types of the results of each return that knows them, by its id,
    /// and the id of each. See Note [Call continuations].
    pub returns: Vec<Vec<CType>>,
    return_ids: HashMap<Vec<CType>, u32, rustc_hash::FxBuildHasher>,
    /// The join of the effects of the code compiled for each prototype, at a
    /// stable address its returns read. See Note [Call effects].
    effects: std::collections::HashMap<LProto<'src, 'intern>, Box<Cell<Effects>>, InternedHasher>,
    /// Origins of facts to rebuild, with their function and how (`Failed`
    /// without the fact, `Matched` with the constant an integer), once nothing
    /// runs the code rebuilding replaces. See Note [Contraction].
    contractions: Vec<(LProto<'src, 'intern>, Vec<Origin>, ResumeArg)>,
    /// The origins of single-use hash keys that contexts reported, which are queued as
    /// `contractions`. See Note [Single-use hash keys].
    single_use: Contract,
    /// Where the optimistic integer op being laid out was decided to be one, which its first
    /// overflow rebuilds it from. See Note [Optimistic ops].
    encoding: Option<Origin>,
    /// Where each rebuilt block ends for code entering it from its start. See Note [Contraction].
    cuts: std::collections::HashMap<BlockId, usize, rustc_hash::FxBuildHasher>,
    /// The instruction of the origin whose rebuild is yet to run at each place in a block. See
    /// Note [Contraction].
    rebuilding: std::collections::HashMap<(BlockId, usize), usize, rustc_hash::FxBuildHasher>,
    /// The targets of the code each rebuild replaced, whose blocks only it reaches are yet to be
    /// forgotten. See Note [Contraction].
    trimming: Vec<Vec<BlockId>>,
    /// The blocks code rebuilds replaced reached that only what is running still reaches. See Note
    /// [Contraction].
    deferred: std::collections::HashSet<BlockId, rustc_hash::FxBuildHasher>,
    /// The versions the trimming found unreachable, forgotten once their point needs the room.
    /// See Note [Contraction].
    unreachable: std::collections::HashSet<BlockId, rustc_hash::FxBuildHasher>,
    /// Each function's points a contraction rebuilt an origin at, with how: code compiled there
    /// again takes the same answer. See Note [Contraction].
    decided: std::collections::HashMap<LProto<'src, 'intern>, std::collections::HashMap<SubPc, ResumeArg, rustc_hash::FxBuildHasher>, InternedHasher>,
    /// Each function's calls a continuation inlined, by the call's point and the callee: the
    /// entry contexts it decided on. See Note [Inlined calls].
    inlined: HashMap<(LProto<'src, 'intern>, SubPc, LProto<'src, 'intern>), Vec<Context>, rustc_hash::FxBuildHasher>,
    /// The callees given up inlining: every call of them is a call from then on. See Note [Sealed
    /// inlined calls].
    uninlined: std::collections::HashSet<LProto<'src, 'intern>, rustc_hash::FxBuildHasher>,
    /// With `LUNACY_GIVE_UP_SITE`, the calls given up instead, by the call's function, point and
    /// callee. See Note [Sealed inlined calls].
    uninlined_sites: std::collections::HashSet<(LProto<'src, 'intern>, SubPc, LProto<'src, 'intern>), rustc_hash::FxBuildHasher>,
    /// Each promote's values that have versions, by its function and pc. See Note [Promoted values].
    promoted: HashMap<(LProto<'src, 'intern>, Pc), std::collections::HashSet<i32, rustc_hash::FxBuildHasher>, rustc_hash::FxBuildHasher>,
    /// The index of each field's hash key on each slot of the code of each function its
    /// witnesses are of, and the indexes each function has given. See Note [Field types].
    key_indexes: HashMap<(LProto<'src, 'intern>, usize, usize, Vec<u8>), u8, rustc_hash::FxBuildHasher>,
    next_key_index: HashMap<LProto<'src, 'intern>, u8, rustc_hash::FxBuildHasher>,
    /// The code after each inlined call, its returns continue compiling. See Note [Inlined calls].
    continuations: Vec<Rc<Continuation>>,
    /// Each Lua call's continuation, by where its returns go on. See Note [Watched tables].
    continuation_sites: HashMap<Location, ContinuationSite>,
    /// The watch sites of each watched table, by its address. See Note [Watched tables].
    watches: HashMap<u64, Vec<WatchSite>>,
    /// Each table watch sites know, by its boxed value, until it trips: what a load from it reads
    /// as it compiles. See Note [Frozen tables].
    frozen: HashMap<u64, Tc<Table<'static, 'static>>>,
    /// How many tables each watch site has been compiled for, by prototype and pc.
    watch_versions: HashMap<(usize, usize), usize>,
}

impl<'src, 'intern> Mark for Specializer<'src, 'intern> {
    // Contexts hold no GC references: a Lua function's type is its prototype.
    fn mark(&self, owner: &Owner) {
        for table in self.frozen.values() {
            table.mark(owner);
        }
    }
}

impl<'src, 'intern> Specializer<'src, 'intern> {
    pub fn new(proto: LProto<'src, 'intern>) -> Self {
        Self {
            blocks: Vec::new(),
            global_caches: Vec::new(),
            hints: HashMap::default(),
            versions: HashMap::default(),
            returns: Vec::new(),
            return_ids: HashMap::default(),
            effects: HashMap::default(),
            contractions: Vec::new(),
            single_use: Contract::default(),
            encoding: None,
            cuts: Default::default(),
            rebuilding: Default::default(),
            trimming: Vec::new(),
            deferred: Default::default(),
            decided: Default::default(),
            promoted: Default::default(),
            key_indexes: Default::default(),
            next_key_index: Default::default(),
            continuations: Vec::new(),
            continuation_sites: HashMap::default(),
            watches: HashMap::default(),
            watch_versions: HashMap::default(),
            frozen: HashMap::default(),
            inlined: Default::default(),
            uninlined: Default::default(),
            uninlined_sites: Default::default(),
            unreachable: Default::default(),
            #[cfg(feature = "jit")]
            jctx: JitContext::new(),
            proto,
        }
    }

    /// The index of field `key`'s hash key on slot `place` where `ctx` is the context, the same
    /// for every path through the code of the function whose witnesses it uses (the one inlined
    /// calls are inlined into): given the first time, from the function's next. A parameter still
    /// holding the table it was passed has its caller's slot's. See Note [Field types].
    fn key_index(&mut self, ctx: &Context, place: usize, key: &LConstant<'_, '_>) -> Option<usize> {
        let crate::chunk::Constant::String(name) = key else { return None };
        let root = ctx.inline.first().map_or(self.proto, |frame| frame.proto as LProto<'src, 'intern>);
        // The slot the key is named by is chosen so that hash keys are confluent: contexts
        // reaching the same point have each field's key at the same index whether the code that
        // learned it was inlined or not. A callee's key on a table it was passed is named by the
        // caller's slot holding it, so it gets the index the caller's own code would give it, and
        // is the caller's key at that index when it comes back on the return.
        let (depth, slot) = match ctx.inline.last().and_then(|frame| frame.owner(ctx, place)) {
            Some(owner) => (ctx.depth() - 1, owner),
            None => (ctx.depth(), place),
        };
        let entry = (root, depth, slot, name.as_bytes().to_vec());
        if let Some(&index) = self.key_indexes.get(&entry) {
            return Some(index as usize);
        }
        let next = self.next_key_index.entry(root).or_insert(0);
        let index = *next;
        *next = next.checked_add(1)?;
        self.key_indexes.insert(entry, index);
        Some(index as usize)
    }

    /// The id of a return of `results`, the same for every return of them. See
    /// Note [Call continuations].
    /// The join of the effects of the code compiled for `proto`. See Note
    /// [Call effects].
    fn effects_of(&mut self, proto: LProto<'src, 'intern>) -> &Cell<Effects> {
        self.effects.entry(proto).or_insert_with(|| Box::new(Cell::new(Effects::NONE)))
    }

    /// Add `effects` to those of the function being specialized. See Note
    /// [Call effects].
    fn join_effects(&mut self, owner: &Owner, effects: Effects) {
        let cell = self.effects_of(self.proto);
        cell.set(cell.get().join(effects));
    }

    fn return_id(&mut self, results: Vec<CType>) -> u32 {
        if let Some(&id) = self.return_ids.get(&results) {
            return id;
        }
        let id = u32::try_from(self.returns.len()).ok().filter(|&id| id < UNKNOWN_RETURN).expect("too many returns");
        self.returns.push(results.clone());
        self.return_ids.insert(results, id);
        id
    }

    /// Create a new block at a Lua bytecode PC
    pub fn block(&mut self, owner: &mut Owner, entry: Pc, mut ctx: Rc<Context>) -> BlockId {
        settle(&mut ctx);
        let mut pc = entry;

        let block_id = self.new_block(entry);
        self.blocks[block_id.0].context = Some(ctx.clone());
        let subpc: SubPc = SubPc::new(entry);
        self.versions.get_mut(&self.proto).unwrap().insert((subpc, ctx.clone()), block_id);
        #[cfg(feature = "tracing")]
        {
            let context = ctx.tostring(owner);
            let inline = self.traced_inline(&ctx);
            crate::tracing::instant("spec", "block", &[
                ("block", block_id.0.into()),
                ("line", self.traced_line(owner).into()),
                ("pc", entry.into()),
                ("context", context.as_str().into()),
                ("inline", inline.as_str().into()),
            ]);
        }
        self.blocks[block_id.0].cells = ctx.filled_cells();
        self.blocks[block_id.0].promoted = ctx.promoted.clone();
        self.compile(owner, entry, ctx, block_id);
        return block_id;
    }

    pub fn subblock(&mut self, owner: &mut Owner, pc: SubPc, ctx: Rc<Context>, coro: Box<dyn NativeGen>, arg: ResumeArg) -> BlockId {
        #[cfg(feature = "conservative_information")]
        let ctx = conservative::forget(ctx);
        let ctx = Context::canonical_free(ctx);
        if let Some(((_, ectx), &exists)) = self.versions.get(&self.proto).unwrap().get_key_value(&(pc, ctx.clone())) {
            ectx.clone().adopt(owner, &ctx);
            return exists;
        }
        let ctx = self.contractible(owner, pc, ctx);
        if let Some(((_, ectx), &exists)) = self.versions.get(&self.proto).unwrap().get_key_value(&(pc, ctx.clone())) {
            ectx.clone().adopt(owner, &ctx);
            return exists;
        }
        let count: Vec<_> = self.versions.get(&self.proto).unwrap().iter().filter(|((epc, ty), block)| *epc == pc && ty.same_point(&ctx)).collect();
        if count.len() >= HARD_MAX_VERSIONS {
            panic!("too many versions: {:#?}", count);
        }
        // Finish the remainder of the coroutine
        let new_block = self.new_block(pc.0);
        #[cfg(feature = "tracing")]
        {
            let context = ctx.tostring(owner);
            let inline = self.traced_inline(&ctx);
            crate::tracing::instant("spec", "subblock", &[
                ("block", new_block.0.into()),
                ("line", self.traced_line(owner).into()),
                ("pc", pc.0.into()),
                ("context", context.as_str().into()),
                ("inline", inline.as_str().into()),
            ]);
        }
        self.blocks[new_block.0].cells = ctx.filled_cells();
        self.blocks[new_block.0].promoted = ctx.promoted.clone();
        self.versions.get_mut(&self.proto).unwrap().insert((pc, ctx.clone()), new_block);
        let compiled = self.compile_one(owner, pc, ctx, coro, arg, new_block);
        self.go_on(owner, compiled);
        new_block
    }

    /// The block a jump to `pc` in `ctx` enters: a version for `ctx`, or one
    /// accepting it, compiled if need be. See Note [Version compatibility].
    pub fn version(&mut self, owner: &mut Owner, pc: Pc, ctx: Rc<Context>) -> BlockId {
        #[cfg(feature = "conservative_information")]
        let ctx = conservative::forget(ctx);
        let ctx = Context::canonical_free(ctx);
        #[cfg(feature = "tracing")]
        let requested = ctx.clone();
        let (block, outcome, joined) = self.choose_version(owner, pc, ctx);
        #[cfg(feature = "tracing")]
        self.trace_version(owner, pc, &requested, block, outcome, joined.as_deref());
        let _ = (outcome, joined);
        block
    }

    /// `version`'s block, how it was chosen, and the context joined for it, if
    /// one was: `exact`, a version for the context; `fragile`, one with fewer
    /// fragile facts; `new`, compiled, under `MAX_VERSIONS`; `accepting`, one
    /// accepting it; `joined`, one accepting the join of it and every version;
    /// `joined-new`, that join compiled.
    fn choose_version(&mut self, owner: &mut Owner, pc: Pc, mut ctx: Rc<Context>) -> (BlockId, &'static str, Option<Rc<Context>>) {
        settle(&mut ctx);
        let subpc = SubPc::new(pc);
        // A sealed call past its budget makes no new inlined version, and revives no dead one. See
        // Note [Sealed inlined calls].
        if self.leaves(&ctx) {
            let versions = self.versions.get(&self.proto).unwrap();
            let accepting = versions.iter()
                .filter(|((epc, ectx), block)| *epc == subpc && !self.unreachable.contains(block) && ectx.same_point(&ctx) && ectx.accepts(&ctx))
                .min_by_key(|((_, ectx), block)| (ectx.distance(&ctx), block.0))
                .map(|((_, ectx), block)| (ectx.clone(), *block));
            if let Some((ectx, block)) = accepting {
                ectx.adopt(owner, &ctx);
                return (block, "accepting", None);
            }
            let block = self.uninline(owner, pc, &ctx);
            self.versions.get_mut(&self.proto).unwrap().insert((subpc, ctx), block);
            return (block, "sealed", None);
        }
        let versions = self.versions.get(&self.proto).unwrap();
        if let Some(((_, ectx), &exists)) = versions.get_key_value(&(subpc, ctx.clone())) {
            ectx.clone().adopt(owner, &ctx);
            self.found(exists);
            return (exists, "exact", None);
        }
        let ctx = self.contractible(owner, subpc, ctx);
        let versions = self.versions.get(&self.proto).unwrap();
        if let Some(((_, ectx), &exists)) = versions.get_key_value(&(subpc, ctx.clone())) {
            ectx.clone().adopt(owner, &ctx);
            self.found(exists);
            return (exists, "exact", None);
        }
        if self.versions_at(owner, subpc, &ctx) >= MAX_VERSIONS {
            // At the cap, revive a dead version that accepts the context before evicting one. A
            // contraction left it dead by retyping what it knew, so it knows nothing a new version
            // would. A live version may know less, so it isn't used here. See Note [Contraction].
            let versions = self.versions.get(&self.proto).unwrap();
            let nearest = versions.iter()
                .filter(|((epc, ectx), block)| *epc == subpc && ectx.same_point(&ctx) && self.unreachable.contains(block) && ectx.accepts(&ctx))
                .min_by_key(|((_, ectx), block)| (ectx.distance(&ctx), block.0))
                .map(|((_, ectx), block)| (ectx.clone(), *block));
            if let Some((ectx, block)) = nearest {
                ectx.adopt(owner, &ctx);
                self.found(block);
                return (block, "accepting", None);
            }
            self.evict(owner, subpc, &ctx);
        }
        let versions = self.versions.get(&self.proto).unwrap();
        let existing: Vec<(Rc<Context>, BlockId)> = versions
            .iter()
            .filter(|((epc, ectx), _)| *epc == subpc && ectx.same_point(&ctx))
            .map(|((_, ectx), block)| (ectx.clone(), *block))
            .collect();
        // Versions compatible but for their fragile information are, kind by kind of
        // fact, a chain of subsets, each version's facts of the kind in the
        // next's: `ctx` keeps the most facts of each kind that keep it one. See
        // Note [Fragile information].
        let compatible: Vec<&(Rc<Context>, BlockId)> = existing.iter().filter(|(ectx, _)| ectx.compatible(&ctx)).collect();
        let mut lowered = (*ctx).clone();
        // The equalities, then each domain of facts.
        for domain in std::iter::once(None).chain(KEYS.into_iter().map(Some)) {
            let lower = |values: &mut Values, towards: &Values| match domain {
                None => values.lower_partition(towards),
                Some(key) => values.lower_facts(key, towards),
            };
            // Whether what `a` knows in the domain, `b` knows too.
            let within = |a: &Values, b: &Values| {
                let mut lowered = a.clone();
                lower(&mut lowered, b);
                lowered == *a
            };
            let size = |values: &Values| match domain {
                None => values.equalities(),
                Some(key) => values.count(key),
            };
            let mut chain: Vec<&Values> = compatible.iter().map(|(ectx, _)| &ectx.values).collect();
            chain.sort_by_key(|values| size(values));
            chain.dedup_by(|a, b| within(a, b) && within(b, a));
            let below = chain.iter().rposition(|values| within(values, &ctx.values));
            // Above the top everything is kept; otherwise what is shared with the version above
            // the highest `ctx` knows all of, or with the bottom.
            if let Some(above) = below.map_or(chain.first(), |below| chain.get(below + 1)) {
                lower(&mut lowered.values, above);
            }
        }
        let ctx = if lowered.values == ctx.values {
            ctx
        } else {
            // The nearest version knowing the same, if one accepts it.
            if let Some((ectx, block)) = compatible.iter().filter(|(ectx, _)| ectx.values == lowered.values && ectx.accepts(&lowered)).min_by_key(|(ectx, block)| (ectx.distance(&lowered), block.0)) {
                ectx.adopt(owner, &lowered);
                self.found(*block);
                return (*block, "fragile", None);
            }
            Rc::new(lowered)
        };
        if existing.len() < MAX_VERSIONS {
            return (self.block(owner, pc, ctx), "new", None);
        }
        let accepting = |ctx: &Context| {
            existing
                .iter()
                .filter(|(ectx, _)| ectx.accepts(ctx))
                .min_by_key(|(ectx, block)| (ectx.distance(ctx), block.0))
                .cloned()
        };
        if let Some((ectx, block)) = accepting(&ctx) {
            ectx.adopt(owner, &ctx);
            self.found(block);
            return (block, "accepting", None);
        }
        let mut joined = (*ctx).clone();
        for (ectx, _) in &existing {
            joined.join(owner, ectx, &self.single_use);
        }
        let joined = Rc::new(joined);
        self.contract_joined(owner, subpc, &existing, &joined);
        if let Some((ectx, block)) = accepting(&joined) {
            ectx.adopt(owner, &joined);
            self.found(block);
            return (block, "joined", Some(joined));
        }
        if existing.len() >= HARD_MAX_VERSIONS {
            panic!("too many versions at {pc}: {:#?}", existing.iter().map(|(ectx, _)| ectx).collect::<Vec<_>>());
        }
        (self.block(owner, pc, joined.clone()), "joined-new", Some(joined))
    }

    /// How many versions the running function has at `pc` at the same point as `ctx`: for its
    /// inlined call, or for its calls, past its promoted values. See Notes [Inlined calls] and [Promoted
    /// values].
    /// A lookup found `block`'s version: code jumps to it again. See Note [Contraction].
    fn found(&mut self, block: BlockId) {
        self.unreachable.remove(&block);
        self.deferred.remove(&block);
    }

    fn versions_at(&self, owner: &Owner, pc: SubPc, ctx: &Context) -> usize {
        self.versions.get(&self.proto).map_or(0, |versions| versions.keys().filter(|(at, ectx)| *at == pc && ectx.same_point(ctx)).count())
    }

    /// Forget the oldest version at `pc` of the running function, at the same point as `ctx`, the
    /// trimming found unreachable, to make the room a point with all the versions it can have needs
    /// for one more: the others may yet be reused. See Note [Contraction].
    fn evict(&mut self, owner: &Owner, pc: SubPc, ctx: &Context) {
        let versions = self.versions.get_mut(&self.proto).unwrap();
        let dead = versions.iter()
            .filter(|((at, ectx), block)| *at == pc && ectx.same_point(ctx) && self.unreachable.contains(block))
            .min_by_key(|(_, block)| block.0)
            .map(|(key, block)| (key.clone(), *block));
        let mut _evicted: Vec<usize> = Vec::new();
        if let Some((key, block)) = dead {
            versions.remove(&key);
            self.unreachable.remove(&block);
            _evicted.push(block.0);
        }
        #[cfg(feature = "tracing")]
        if !_evicted.is_empty() {
            crate::tracing::instant("spec", "evicted", &[
                ("line", self.traced_line(owner).into()),
                ("pc", pc.0.into()),
                ("blocks", Self::ids(_evicted.iter().copied()).as_str().into()),
            ]);
        }
    }

    /// Queue the origins of the facts versions at `pc` have that `joined`, their join, drops, for
    /// contraction: no code relied on them, and the join's version is the one the code after them
    /// gets. See Note [Contraction].
    fn contract_joined(&mut self, owner: &mut Owner, pc: SubPc, existing: &[(Rc<Context>, BlockId)], joined: &Context) {
        let proto = self.proto;
        let mut origins: Vec<Origin> = Vec::new();
        // Of constants the join types a double: rebuilt as doubles, not dropped.
        let mut widened: Vec<Origin> = Vec::new();
        let mut _duplicates: Vec<usize> = Vec::new();
        for (ectx, block) in existing {
            let Some(extra) = ectx.past(joined) else { continue };
            if extra.is_empty() {
                continue;
            }
            let doubles = extra.iter().all(|(root, fact)| matches!((root, fact), (Root::Slot(slot), Known::Constant { .. }) if meets_double(&joined.slot(*slot as usize))));
            let Some(sets) = extra.iter().map(|(_, fact)| fact.origins()).collect::<Option<Vec<_>>>() else { continue };
            let found: Vec<Origin> = sets.iter().flat_map(|set| owner.ro(set).iter().cloned()).collect();
            if found.iter().any(|origin| owner.ro(origin).used) || found.iter().all(|origin| owner.ro(origin).rebuild.is_none()) {
                continue;
            }
            _duplicates.push(block.0);
            let into = if doubles { &mut widened } else { &mut origins };
            for origin in found {
                if !into.iter().any(|known| Rc::ptr_eq(known, &origin)) {
                    into.push(origin);
                }
            }
        }
        let queued = |origin: &Origin| self.contractions.iter().any(|(_, queued, _)| queued.iter().any(|known| Rc::ptr_eq(known, origin)));
        widened.retain(|origin| !origins.iter().any(|known| Rc::ptr_eq(known, origin)));
        let widens = !widened.is_empty() && !widened.iter().all(queued);
        let drops = !origins.is_empty() && !origins.iter().all(queued);
        if widens {
            self.contractions.push((proto, widened, ResumeArg::Type(CType::Type(LType::Double))));
        }
        if !drops {
            return;
        }
        #[cfg(feature = "tracing")]
        {
            let context = joined.tostring(owner);
            crate::tracing::instant("spec", "contractible", &[
                ("line", self.traced_line(owner).into()),
                ("pc", pc.0.into()),
                ("duplicates", Self::ids(_duplicates.iter().copied()).as_str().into()),
                ("origins", Self::ids(origins.iter().map(|origin| owner.ro(origin).block.0)).as_str().into()),
                ("context", context.as_str().into()),
            ]);
        }
        self.contractions.push((proto, origins, ResumeArg::Failed));
    }

    /// Queue the origins of the facts a version at `pc` has past those of `ctx`,
    /// which is about to get a version of its own, for contraction: if no code
    /// relied on them, the version only duplicates the one `ctx` gets. A fact
    /// of `ctx` about the same thing as one of those, which says otherwise, is
    /// dropped: what `ctx` is then left with is the context the version
    /// contracted to. See Note [Contraction].
    fn contractible(&mut self, owner: &mut Owner, pc: SubPc, ctx: Rc<Context>) -> Rc<Context> {
        let proto = self.proto;
        let mut origins: Vec<Origin> = Vec::new();
        // Of constants meeting a double: rebuilt as doubles, not dropped.
        let mut widened: Vec<Origin> = Vec::new();
        let mut conflicting: SmallVec<[(Root, u8); 2]> = SmallVec::new();
        let mut _duplicates: Vec<usize> = Vec::new();
        // Each duplicate's context, and whether it was one for a constant's slot of another type.
        #[cfg(feature = "tracing")]
        let mut _their: Vec<String> = Vec::new();
        for ((epc, ectx), _block) in self.versions.get(&proto).unwrap() {
            if *epc != pc || !ectx.same_point(&ctx) {
                continue;
            }
            // A version whose slot holding a constant holds another type here: the constant is
            // worth nothing past the point either. See Note [Contraction].
            if !ectx.alike(&ctx) {
                let retyped: Vec<(usize, Known)> = ectx.values.rooted().filter_map(|(root, fact)| match (root, fact) {
                    (Root::Slot(slot), Known::Constant { .. }) if ctx.values.fact(Loc::root(root), CONSTANT) != Some(fact) && ectx.slot(slot as usize) != ctx.slot(slot as usize) => Some((slot as usize, fact.clone())),
                    _ => None,
                }).collect();
                let doubles = !retyped.is_empty() && retyped.iter().all(|(slot, _)| meets_double(&ctx.slot(*slot)));
                let Some(sets) = retyped.iter().map(|(_, fact)| fact.origins()).collect::<Option<Vec<_>>>() else { continue };
                let found: Vec<Origin> = sets.iter().flat_map(|set| owner.ro(set).iter().cloned()).collect();
                if found.is_empty() || found.iter().any(|origin| owner.ro(origin).used) || found.iter().all(|origin| owner.ro(origin).rebuild.is_none()) {
                    continue;
                }
                _duplicates.push(_block.0);
                #[cfg(feature = "tracing")]
                _their.push(format!("{} {}: {}", _block.0, if doubles { "widened" } else { "retyped" }, ectx.tostring(owner)));
                let into = if doubles { &mut widened } else { &mut origins };
                for origin in found {
                    if !into.iter().any(|known| Rc::ptr_eq(known, &origin)) {
                        into.push(origin);
                    }
                }
                continue;
            }
            // The version has every fact `ctx` has but some only `ctx` has, all from origins and
            // none used: `ctx` drops those, reaching the version, and they are contracted.
            if ectx.values.accepts(&ctx.values) && let Some(theirs) = ctx.past(ectx) {
                let Some(sets) = theirs.iter().map(|(_, fact)| fact.origins()).collect::<Option<Vec<_>>>() else { continue };
                let found: Vec<Origin> = sets.iter().flat_map(|set| owner.ro(set).iter().cloned()).collect();
                if theirs.is_empty() || found.iter().any(|origin| owner.ro(origin).used) || found.iter().all(|origin| owner.ro(origin).rebuild.is_none()) {
                    continue;
                }
                _duplicates.push(_block.0);
                #[cfg(feature = "tracing")]
                _their.push(format!("{} lacks: {}", _block.0, ectx.tostring(owner)));
                for (root, fact) in &theirs {
                    if !conflicting.contains(&(*root, fact.key())) {
                        conflicting.push((*root, fact.key()));
                    }
                }
                for origin in found {
                    if !origins.iter().any(|known| Rc::ptr_eq(known, &origin)) {
                        origins.push(origin);
                    }
                }
                continue;
            }
            // `ctx`'s facts the version lacks each contradict one of its own.
            let Some(mine) = ctx.past(ectx) else { continue };
            let mine: SmallVec<[(Root, u8); 2]> = mine.iter().map(|(root, fact)| (*root, fact.key())).collect();
            if !mine.iter().all(|&(root, key)| ectx.values.fact(Loc::root(root), key).is_some()) {
                continue;
            }
            let Some(extra) = ectx.past(&ctx) else { continue };
            if extra.is_empty() {
                continue;
            }
            let Some(sets) = extra.iter().map(|(_, fact)| fact.origins()).collect::<Option<Vec<_>>>() else { continue };
            let found: Vec<Origin> = sets.iter().flat_map(|set| owner.ro(set).iter().cloned()).collect();
            if found.iter().any(|origin| owner.ro(origin).used) || found.iter().all(|origin| owner.ro(origin).rebuild.is_none()) {
                continue;
            }
            _duplicates.push(_block.0);
            #[cfg(feature = "tracing")]
            _their.push(format!("{} unused: {}", _block.0, ectx.tostring(owner)));
            for key in mine {
                if !conflicting.contains(&key) {
                    conflicting.push(key);
                }
            }
            for origin in found {
                if !origins.iter().any(|known| Rc::ptr_eq(known, &origin)) {
                    origins.push(origin);
                }
            }
        }
        let queued = |origin: &Origin| self.contractions.iter().any(|(_, queued, _)| queued.iter().any(|known| Rc::ptr_eq(known, origin)));
        widened.retain(|origin| !origins.iter().any(|known| Rc::ptr_eq(known, origin)));
        let drops = !origins.is_empty() && !origins.iter().all(queued);
        let widens = !widened.is_empty() && !widened.iter().all(queued);
        if drops || widens {
            #[cfg(feature = "tracing")]
            {
                let context = ctx.tostring(owner);
                crate::tracing::instant("spec", "contractible", &[
                    ("line", self.traced_line(owner).into()),
                    ("pc", pc.0.into()),
                    ("duplicates", Self::ids(_duplicates.iter().copied()).as_str().into()),
                    ("origins", Self::ids(origins.iter().chain(&widened).map(|origin| owner.ro(origin).block.0)).as_str().into()),
                    ("context", context.as_str().into()),
                    ("theirs", _their.join(" | ").as_str().into()),
                ]);
            }
        }
        if drops {
            self.contractions.push((proto, origins, ResumeArg::Failed));
        }
        if widens {
            self.contractions.push((proto, widened, ResumeArg::Type(CType::Type(LType::Double))));
        }
        if conflicting.is_empty() {
            return ctx;
        }
        let mut lowered = (*ctx).clone();
        for &(root, key) in &conflicting {
            lowered.values.forget(Loc::root(root), key);
        }
        lowered.values.settle();
        Rc::new(lowered)
    }

    /// Contract the queued origins of the running function that no code still to
    /// run relies on: the interpreter at `at`, or a frame returning, past where
    /// one was introduced. The versions their facts reach are forgotten, and each
    /// origin rebuilt without its fact. See Note [Contraction].
    fn contract(&mut self, owner: &mut Owner, state: &RunState<'src, 'intern>, at: Location) {
        for origin in self.single_use.take() {
            self.queue_contraction(owner, origin, ResumeArg::FieldLoad);
        }
        if !self.trimming.is_empty() || !self.deferred.is_empty() || !self.contractions.is_empty() {
            self.rebuild_queued(owner, state, &at);
            self.trim(owner, state, at);
        }
    }

    /// Report the hash keys of `ctx`, whose frame ends `at` a return or tail call. See Note
    /// [Single-use hash keys].
    fn frame_ends(&self, owner: &Owner, ctx: &Context, at: &'static str) {
        for key in ctx.hkeys.iter().filter(|key| !key.orphan()) {
            self.single_use.forgotten(owner, &mut key.clone(), at);
        }
    }

    /// Queue `origin` to be rebuilt resumed with `how`, unless it is queued already. See Note
    /// [Contraction].
    fn queue_contraction(&mut self, owner: &Owner, origin: Origin, how: ResumeArg) {
        if !self.contractions.iter().any(|(_, queued, _)| queued.iter().any(|known| Rc::ptr_eq(known, &origin))) {
            self.contractions.push((owner.ro(&origin).proto as LProto<'_, '_>, vec![origin], how));
        }
    }

    /// How a contraction rebuilt the origin at `pc` of the running function, if one did: code
    /// compiled there again takes the same answer. See Note [Contraction].
    fn decision(&self, owner: &Owner, pc: SubPc) -> Option<ResumeArg> {
        self.decided.get(&self.proto)?.get(&pc).cloned()
    }

    /// Rebuild the queued origins of the running function that nothing runs past, the interpreter
    /// at `at` or a frame returning: each becomes a thunk compiling the code from there again, and
    /// the blocks the code it replaced reached are to be trimmed. See Note [Contraction].
    fn rebuild_queued(&mut self, owner: &mut Owner, state: &RunState<'src, 'intern>, at: &Location) {
        let proto = self.proto;
        for (of, origins, how) in std::mem::take(&mut self.contractions) {
            if of != proto {
                self.contractions.push((of, origins, how));
                continue;
            }
            let _blocks = Self::ids(origins.iter().map(|origin| owner.ro(origin).block.0));
            let _how = match how {
                ResumeArg::Failed => "drop",
                ResumeArg::FieldLoad => "field",
                _ => "double",
            };
            // Relied on since, or rebuilt in code that has its own JIT code.
            let refused = if origins.iter().any(|origin| owner.ro(origin).used) {
                Some("used")
            } else if origins.iter().any(|origin| owner.ro(origin).rebuild.is_some() && self.compiled(owner.ro(origin).block)) {
                Some("compiled")
            } else if origins.iter().all(|origin| owner.ro(origin).rebuild.is_none()) {
                Some("rebuilt")
            } else {
                None
            };
            if let Some(_reason) = refused {
                #[cfg(feature = "tracing")]
                crate::tracing::instant("spec", "contract_refused", &[
                    ("line", self.traced_line(owner).into()),
                    ("origins", _blocks.as_str().into()),
                    ("how", _how.into()),
                    ("reason", _reason.into()),
                ]);
                continue;
            }
            let live: Vec<Origin> = origins.iter().filter(|origin| owner.ro(origin).rebuild.is_some()).cloned().collect();
            let past = |origin: &OriginState, Location(block, off): &Location| *block == origin.block && *off >= origin.offset;
            if live.iter().any(|origin| past(owner.ro(origin), at) || state.callstack.iter().filter_map(|entry| entry.returns_to()).any(|ret| past(owner.ro(origin), ret))) {
                #[cfg(feature = "tracing")]
                crate::tracing::instant("spec", "contract_deferred", &[
                    ("line", self.traced_line(owner).into()),
                    ("origins", _blocks.as_str().into()),
                    ("at", at.0.0.into()),
                ]);
                self.contractions.push((of, origins, how));
                continue;
            }
            let ours = |set: &Origins| owner.ro(set).iter().any(|origin| origins.iter().any(|known| Rc::ptr_eq(known, origin)));
            let carries = |ctx: &Context| ctx.values.all_facts().any(|fact| fact.origins().is_some_and(ours))
                || ctx.hkeys.iter().any(|hkey| hkey.origins.0.as_ref().is_some_and(ours))
                || ctx.hkeys.iter().any(|hkey| !hkey.orphan() && hkey.made.0.as_ref().is_some_and(ours));
            let versions = self.versions.get_mut(&proto).unwrap();
            let mut _forgotten: Vec<usize> = Vec::new();
            versions.retain(|(_, ctx), block| {
                let keep = !carries(ctx);
                if !keep {
                    _forgotten.push(block.0);
                }
                keep
            });
            _forgotten.sort_unstable();
            #[cfg(feature = "tracing")]
            crate::tracing::instant("spec", "contract", &[
                ("line", self.traced_line(owner).into()),
                ("origins", _blocks.as_str().into()),
                ("how", _how.into()),
                ("offsets", Self::ids(live.iter().map(|origin| owner.ro(origin).offset)).as_str().into()),
                ("forgotten", Self::ids(_forgotten.iter().copied()).as_str().into()),
            ]);
            for origin in live {
                let (block, offset) = (owner.ro(&origin).block, owner.ro(&origin).offset);
                self.trimming.push(Self::targets(&self.blocks[block.0].instructions[offset..]).collect());
                self.decided.entry(proto).or_default().insert(owner.ro(&origin).pc, how.clone());
                let rebuild = owner.rw(&origin).rebuild.take().unwrap();
                rebuild(self, owner, how.clone());
            }
        }
    }

    /// The residuals of `block` that code entering it at `from` runs: from there to its first jump
    /// (past it, only a frame returning into the block runs), or to a rebuild's jump in it if
    /// `from` is before that. See Note [Contraction].
    fn runnable(&self, block: BlockId, from: usize) -> &[Residual] {
        let residuals = &self.blocks[block.0].instructions;
        let end = match self.cuts.get(&block) {
            Some(&cut) if from < cut => cut.min(residuals.len()),
            _ => residuals.len(),
        };
        let from = from.min(end);
        let end = residuals[from..end].iter().position(|residual| matches!(residual, Residual::Jump(_) | Residual::PatchableJump(_))).map_or(end, |jump| from + jump + 1);
        &residuals[from..end]
    }

    /// The blocks `residuals` can go on to.
    fn targets(residuals: &[Residual]) -> impl Iterator<Item = BlockId> + '_ {
        residuals.iter().flat_map(|residual| -> SmallVec<[BlockId; 2]> {
            match residual {
                Residual::Jump(target) | Residual::PatchableJump(target) => smallvec::smallvec![*target],
                Residual::Branch { hot, cold } => smallvec::smallvec![*hot, *cold],
                Residual::Select(targets) => targets.iter().map(|(_, target)| *target).collect(),
                Residual::LuaCall { entry: CallEntry::Block(target), .. } | Residual::TailCall { entry: CallEntry::Block(target), .. } => smallvec::smallvec![*target],
                Residual::Uninline { entry, .. } => smallvec::smallvec![*entry],
                _ => SmallVec::new(),
            }
        })
    }

    /// Forget the versions of the blocks only code rebuilds replaced reached, which nothing that runs
    /// reaches any more, and defer those only what is running reaches, to check again at the next.
    /// A block's JIT code keeps alive only what it reaches when it is reached itself: every way into
    /// JIT code is an edge of the blocks. See Note [Contraction].
    fn trim(&mut self, owner: &Owner, state: &RunState<'src, 'intern>, at: Location) {
        type Blocks = std::collections::HashSet<BlockId, rustc_hash::FxBuildHasher>;
        // Where what runs goes on from: the code running and a frame returning from where they are.
        let running: Vec<(BlockId, usize)> = std::iter::once((at.0, at.1))
            .chain(state.callstack.iter().filter_map(|entry| entry.returns_to()).map(|ret| (ret.0, ret.1)))
            .chain(state.handlers.iter().map(|handler| (handler.after, 0)))
            .collect();
        // What the code rebuilds replaced since reached.
        let mut reached = Blocks::default();
        let mut work: Vec<BlockId> = std::mem::take(&mut self.trimming).into_iter().flatten().collect();
        while let Some(block) = work.pop() {
            if reached.insert(block) {
                work.extend(Self::targets(&self.blocks[block.0].instructions));
            }
        }
        // Of it, what code outside it jumps to, and what that reaches, stays: only a later rebuild
        // can cut it off, whose replaced code reaches it again.
        if !reached.is_empty() {
            let mut work: Vec<BlockId> = (0..self.blocks.len()).map(BlockId)
                .filter(|block| !reached.contains(block))
                .flat_map(|block| Self::targets(self.runnable(block, 0)).filter(|target| reached.contains(target)).collect::<Vec<_>>())
                .collect();
            let mut entered = Blocks::default();
            while let Some(block) = work.pop() {
                if entered.insert(block) {
                    work.extend(Self::targets(self.runnable(block, 0)).filter(|target| reached.contains(target)));
                }
            }
            reached.retain(|block| !entered.contains(block));
        }
        reached.extend(std::mem::take(&mut self.deferred));
        if reached.is_empty() {
            return;
        }
        // No other code jumps into what is left, so what is running reaches of it only from the
        // blocks it runs in, entering each where it does (`runnable`).
        let mut deferred = Blocks::default();
        let mut entered: std::collections::HashSet<(BlockId, usize), rustc_hash::FxBuildHasher> = Default::default();
        let mut work = running.clone();
        while let Some((block, from)) = work.pop() {
            if entered.insert((block, from)) {
                if reached.contains(&block) {
                    deferred.insert(block);
                }
                work.extend(Self::targets(self.runnable(block, from)).filter(|target| reached.contains(target)).map(|target| (target, 0)));
            }
        }
        let mut _dropped: Vec<usize> = Vec::new();
        for versions in self.versions.values() {
            for block in versions.values() {
                if reached.contains(block) && !deferred.contains(block) && self.unreachable.insert(*block) {
                    _dropped.push(block.0);
                }
            }
        }
        _dropped.sort_unstable();
        #[cfg(feature = "tracing")]
        crate::tracing::instant("spec", "unreachable", &[
            ("line", self.traced_line(owner).into()),
            ("reached", reached.len().into()),
            ("dropped", Self::ids(_dropped.iter().copied()).as_str().into()),
            ("deferred", deferred.len().into()),
            ("at", at.0.0.into()),
        ]);
        self.deferred = deferred;
        let _ = owner;
    }

    /// The functions each block reachable from `entry` is in, for the JIT's disassembly: the
    /// lines its function and the functions it is inlined into are defined at, outermost first,
    /// as `725-693` for 693's inlined into 725's. A version's are its context's inlined frames' and
    /// its own; any other block's, the block's whose code reaches it, as a function changes only
    /// at a version (a callee's entry, the code after its return), and `?` if none says.
    #[cfg(feature = "jit_disasm")]
    pub fn inline_chains(&self, entry: BlockId) -> HashMap<BlockId, String> {
        let line = |proto: LProto<'_, '_>| unsafe { (*proto).line_defined }.to_string();
        let chain = |proto: LProto<'_, '_>, ctx: &Context| {
            let mut lines: Vec<String> = ctx.inline.iter().map(|frame| line(frame.proto.cast())).collect();
            lines.push(line(proto));
            lines.join("-")
        };
        let mut versions: HashMap<BlockId, String> = HashMap::default();
        for (proto, at) in &self.versions {
            for ((_, ctx), block) in at {
                versions.insert(*block, chain(*proto, ctx));
            }
        }
        // The entry's, if it isn't a version: the nearest version whose code reaches it.
        let of_entry = versions.get(&entry).cloned().or_else(|| {
            let mut reaches: HashMap<BlockId, Vec<BlockId>> = HashMap::default();
            for (from, block) in self.blocks.iter().enumerate() {
                for target in Self::targets(&block.instructions) {
                    reaches.entry(target).or_default().push(BlockId(from));
                }
            }
            let mut seen = std::collections::HashSet::new();
            let mut work = std::collections::VecDeque::from([entry]);
            while let Some(block) = work.pop_front() {
                if let Some(of) = versions.get(&block) {
                    return Some(of.clone());
                }
                if seen.insert(block) {
                    work.extend(reaches.get(&block).into_iter().flatten().copied());
                }
            }
            None
        });
        let mut chains: HashMap<BlockId, String> = HashMap::default();
        let mut work = vec![(entry, of_entry.unwrap_or_else(|| "?".to_string()))];
        while let Some((block, of)) = work.pop() {
            if chains.contains_key(&block) || block.0 >= self.blocks.len() {
                continue;
            }
            chains.insert(block, of.clone());
            for target in Self::targets(&self.blocks[block.0].instructions) {
                let theirs = versions.get(&target).cloned().unwrap_or_else(|| of.clone());
                work.push((target, theirs));
            }
        }
        chains
    }

    /// `ids` as a comma separated list, for traces.
    fn ids(ids: impl Iterator<Item = usize>) -> String {
        ids.map(|id| id.to_string()).collect::<Vec<_>>().join(",")
    }

    /// The source line of the function being specialized, for traces.
    #[cfg(feature = "tracing")]
    fn traced_line(&self, owner: &Owner) -> u64 {
        Vm::info(self.proto).1 as u64
    }

    /// The inlined calls code in `ctx` is in, for the trace: each caller's line, at the block
    /// its call is in, then the running function's line, as `jit_disasm` names functions
    /// (`101@b5-71`).
    #[cfg(feature = "tracing")]
    fn traced_inline(&self, ctx: &Context) -> String {
        let line = |proto: LProto<'_, '_>| unsafe { (*proto).line_defined };
        let mut chain: Vec<String> = ctx.inline.iter().map(|frame| format!("{}@b{}", line(frame.proto.cast()), frame.call.0.0)).collect();
        chain.push(line(self.proto).to_string());
        chain.join("-")
    }

    /// `version`'s choice, for the trace (`spec`/`version`, see
    /// `tools/trace_sql.py`): with how many versions `pc` has after it, and
    /// how many of the requested context's shapes the join lost.
    #[cfg(feature = "tracing")]
    fn trace_version(&self, owner: &Owner, pc: Pc, requested: &Context, block: BlockId, outcome: &str, joined: Option<&Context>) {
        let versions = self.versions_at(owner, SubPc::new(pc), requested);
        let context = requested.tostring(owner);
        let joined_context = joined.map(|j| j.tostring(owner)).unwrap_or_default();
        let shapes_dropped = joined.map_or(0, |j| {
            (0..requested.types.len()).filter(|&i| matches!(requested.types[i], CType::Shape(..)) && !matches!(j.slot(i), CType::Shape(..))).count()
        });
        let origins = requested.values.rooted().map(|(root, fact)| {
            let from = fact.origins().map(|set| owner.ro(set).iter().map(|origin| format!("{}@{}", owner.ro(origin).block.0, owner.ro(origin).offset)).collect::<Vec<_>>().join(","));
            format!("{root:?} {fact:?} <- {}", from.unwrap_or_default())
        }).collect::<Vec<_>>().join("; ");
        crate::tracing::instant("spec", "version", &[
            ("line", self.traced_line(owner).into()),
            ("pc", pc.into()),
            ("outcome", outcome.into()),
            ("block", block.0.into()),
            ("versions", versions.into()),
            ("context", context.as_str().into()),
            ("joined", joined_context.as_str().into()),
            ("shapes_dropped", shapes_dropped.into()),
            ("origins", origins.as_str().into()),
        ]);
    }

    /// Every block, for the trace (`spec`/`block_summary`, see
    /// `tools/trace_sql.py`): its function's line (0 for a block no version
    /// names, as a thunk's layout), pc, context, residuals (how many, and as
    /// `code`, as the `graph` feature's dump shows them) and, with the JIT,
    /// hotness left and whether it has code.
    #[cfg(feature = "tracing")]
    pub fn trace_blocks(&self, owner: &Owner) {
        let mut lines: HashMap<BlockId, u64, rustc_hash::FxBuildHasher> = HashMap::default();
        for (proto, versions) in &self.versions {
            let line = Vm::info(*proto).1 as u64;
            lines.extend(versions.values().map(|&block| (block, line)));
        }
        for (id, block) in self.blocks.iter().enumerate() {
            let context = block.context.as_ref().map(|c| c.tostring(owner)).unwrap_or_default();
            let ids = |id: fn(&Residual) -> Option<u64>| block.instructions.iter().filter_map(id).map(|id| id.to_string()).collect::<Vec<_>>().join(",");
            let returns = ids(|residual| match residual { Residual::Ret(_, _, _, _, _, id, _) => Some(*id as u64), _ => None });
            let returned_from = ids(|residual| match residual { Residual::ReturnedFrom(from) => Some(from & UNKNOWN_RETURN as u64), _ => None });
            let code = block.instructions.iter().map(|residual| residual.to_string()).collect::<Vec<_>>().join("; ");
            let mut args: Vec<(&str, crate::tracing::TraceValue)> = vec![
                ("block", id.into()),
                ("line", lines.get(&BlockId(id)).copied().unwrap_or(0).into()),
                ("pc", block.pc.into()),
                ("residuals", block.instructions.len().into()),
                ("code", code.as_str().into()),
                ("context", context.as_str().into()),
                ("returns", returns.as_str().into()),
                ("returned_from", returned_from.as_str().into()),
                ("unreachable", (self.unreachable.contains(&BlockId(id)) as u64).into()),
            ];
            #[cfg(feature = "jit")]
            {
                args.push(("hotness", block.jit_info.hotness.get().into()));
                args.push(("jit_entry", (block.jit_info.entry.is_some() as u64).into()));
                args.push(("compiled", (self.jctx.blocks.contains_key(&BlockId(id)) as u64).into()));
            }
            crate::tracing::instant("spec", "block_summary", &args);
        }
    }

    /// The version of `pc` for exactly `ctx`, if there is one.
    pub fn find(&mut self, owner: &mut Owner, pc: SubPc, ctx: &Rc<Context>) -> Option<BlockId>
    {
        let mut ctx = ctx.clone();
        settle(&mut ctx);
        self.versions.get(&self.proto).unwrap().get(&(pc, ctx)).cloned()
    }

    /// Make the frames of the inlined calls code in `ctx` is in that aren't, ending `block`: the
    /// block the code goes on in, from `pc`, inside them, and its context. See Note [Inlined
    /// frames].
    /// Make the frames of the inlined calls `ctx` is in, before a residual observing them, `by`.
    /// See Note [Inlined frames].
    fn observe(&mut self, owner: &Owner, block: &mut BlockId, ctx: &mut Rc<Context>, pc: Pc, by: &str) {
        settle(ctx);
        if ctx.inline.iter().all(|frame| frame.made == Made::Yes) {
            return;
        }
        #[cfg(feature = "tracing")]
        crate::tracing::instant("spec", "frames_made", &[
            ("line", self.traced_line(owner).into()),
            ("pc", pc.into()),
            ("block", block.0.into()),
            ("by", by.into()),
        ]);
        let _ = (owner, by);
        (*block, *ctx) = self.make_frames(*block, pc, ctx);
    }

    fn make_frames(&mut self, block: BlockId, pc: Pc, ctx: &Context) -> (BlockId, Rc<Context>) {
        let mut made = ctx.clone();
        self.end_block(block);
        let moved: usize = made.inline.iter().filter(|frame| frame.made == Made::Base).map(InlineFrame::by).sum();
        if moved > 0 {
            self.blocks[block.0].instructions.push(Residual::Leave(moved as u16));
        }
        for frame in made.inline.iter_mut().filter(|frame| frame.made != Made::Yes) {
            self.blocks[block.0].instructions.push(frame.push());
            frame.made = Made::Yes;
            #[cfg(feature = "tracing")]
            crate::tracing::instant("spec", "frame_made", &[("site", frame.site().as_str().into())]);
        }
        let inside = self.new_block(pc);
        self.blocks[inside.0].cells = made.filled_cells();
        self.blocks[inside.0].promoted = made.promoted.clone();
        self.blocks[block.0].instructions.push(Residual::Jump(inside));
        (inside, Rc::new(made))
    }

    /// Compile on from where compiling an instruction went on to, if it went on.
    fn go_on(&mut self, owner: &mut Owner, compiled: Compiled) {
        if let Some((next, ctx, _, block)) = compiled {
            self.compile(owner, next, ctx, block);
        }
    }

    /// Compile the code from `pc`, in `ctx`, into `block_id` and the blocks it goes on in.
    pub fn compile(&mut self, owner: &mut Owner, mut pc: Pc, mut ctx: Rc<Context>, mut block_id: BlockId) -> Rc<Context> {
        debug_assert_eq!(ctx.types.len(), unsafe { (*self.proto).max_stack } as usize, "a context of another function's frame");
        loop {
            // Each instruction starts from what the last one left, settled. See Note [Value
            // classes].
            settle(&mut ctx);
            let inst = unsafe { self.proto.as_ref().unwrap().instructions.items[pc].clone() };
            // Only a call uses the top the instruction before left. See Note [Known top].
            if ctx.top.is_some() && !matches!(inst.0.Opcode(), Opcode::CALL | Opcode::TAILCALL) {
                Rc::make_mut(&mut ctx).top = None;
            }
            debug!("compile {pc} {:?} {:?}", inst.0.Opcode(), ctx);
            // An inlined call's return whose frame isn't made: the caller's code after the call goes
            // on here, the base moved back and the results moved to the call's slots. See Note
            // [Inlined frames].
            if let Some(frame) = ctx.inline.last() && inst.0.Opcode() == Opcode::RETURN && frame.made != Made::Yes {
                let (a, b) = crate::vm::AB::unpack(inst.0);
                let (a, b) = (a as usize, b as usize);
                // SAFETY: an inlined call's continuation lives as long as the code.
                let continuation = unsafe { &*frame.continuation };
                let (call, c) = (continuation.a as usize, continuation.c as usize);
                if let Rest::Next(next) = continuation.rest && b != 0 && c != 0 && c <= b {
                    let by = frame.by();
                    let (known, effects) = self.returned_context(owner, &ctx, continuation, a, b);
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(Residual::Leave(by as u16));
                    for slot in a..a + c - 1 {
                        let result = Rc::new(crate::generators::Move::new(&[call + 1 + slot, call + slot - a]));
                        self.blocks[block_id.0].instructions.push(Residual::ExecWindow(result));
                    }
                    let callee = self.proto;
                    self.set_current(continuation.proto as LProto<'_, '_>);
                    self.join_effects(owner, effects);
                    let after = self.new_block(next);
                    self.blocks[after.0].cells = known.filled_cells();
                    self.blocks[after.0].promoted = known.promoted.clone();
                    self.blocks[block_id.0].instructions.push(Residual::Jump(after));
                    self.compile(owner, next, Rc::new(known), after);
                    self.set_current(callee);
                    return ctx;
                }
            }
            // Any other return of an inlined call: from its frame, made. See Note [Inlined calls].
            if matches!(inst.0.Opcode(), Opcode::TAILCALL | Opcode::RETURN) && ctx.inline.iter().any(|frame| frame.made != Made::Yes) {
                #[cfg(feature = "tracing")]
                crate::tracing::instant("spec", "frames_made", &[
                    ("line", self.traced_line(owner).into()),
                    ("pc", pc.into()),
                    ("block", block_id.0.into()),
                    ("by", format!("{:?}", inst.0.Opcode()).as_str().into()),
                ]);
                (block_id, ctx) = self.make_frames(block_id, pc, &ctx);
            }
            // See Note [Conservative information].
            #[cfg(feature = "conservative_information")]
            {
                ctx = conservative::forget(ctx);
                #[cfg(feature = "tracing")]
                crate::tracing::instant("spec", "tick", &[
                    ("line", self.traced_line(owner).into()),
                    ("pc", pc.into()),
                    ("tick", conservative::TICKS.with(|ticks| ticks.get()).into()),
                ]);
            }
            let charged = seal(&ctx).map(|seal| (seal, block_id, self.blocks[block_id.0].instructions.len()));
            let compiled = match (self.decode(pc, &inst), inst.0.Opcode()) {
                (Some(generator), _) => self.compile_one(owner, SubPc::new(pc), ctx.clone(), generator, ResumeArg::Start, block_id),
                (None, Opcode::TAILCALL) => {
                    let (a, b) = crate::vm::AB::unpack(inst.0);
                    self.end_block(block_id);
                    // Its callee's entry has none of the frame's hash keys.
                    if ctx.inline.is_empty() {
                        self.frame_ends(owner, &ctx, "tail call");
                    }
                    let proto = self.proto;
                    let closes = !captured_slots(unsafe { &*proto }).is_empty();
                    let vararg = unsafe { (*proto).is_vararg != 0 };
                    let effects: *const Cell<Effects> = self.effects_of(proto);
                    // See Note [Tail calls].
                    let site = TailSite { calling: ctx.clone(), pc, a: a as usize, b: b as usize, closes, vararg, effects };
                    let thunk = self.make_tail_call_thunk(block_id, Rc::new(site), 0, true);
                    self.blocks[block_id.0].instructions.push(Residual::Thunk(thunk));
                    None
                },
                (None, Opcode::RETURN) => {
                    let (a, b) = crate::vm::AB::unpack(inst.0);
                    self.end_block(block_id);
                    let proto = unsafe { &*self.proto };
                    let closes = !captured_slots(proto).is_empty();
                    // What it returns, for the continuations of the calls it returns to. Of the
                    // callee's frame, a table's shape means nothing to them. See Note [Call
                    // continuations].
                    let returns = match b {
                        0 => UNKNOWN_RETURN,
                        b => {
                            let results = (a as usize..a as usize + b as usize - 1).map(|slot| match ctx.slot(slot) {
                                CType::Shape(of, _) => CType::Type(of),
                                ctype => ctype,
                            });
                            self.return_id(results.collect())
                        },
                    };
                    let effects: *const Cell<Effects> = self.effects_of(proto);
                    // An inlined callee's returns to the code after its call. See Note [Inlined calls].
                    if !ctx.inline.is_empty() {
                        let thunk = self.make_inline_return_thunk(block_id, ctx.clone(), a as usize, b, closes);
                        self.blocks[block_id.0].instructions.push(Residual::Thunk(thunk));
                    } else {
                        self.frame_ends(owner, &ctx, "return");
                        self.blocks[block_id.0].instructions.push(Residual::Ret(pc, a, b, closes, proto.is_vararg != 0, returns, effects));
                    }
                    None
                },
                (None, op) => unreachable!("{op:?}"),
            };
            // A sealed call's code spends its budget, and past it leaves at its next pc. See Note
            // [Sealed inlined calls].
            if let Some((seal, at, from)) = charged && let Some(budget) = seal.get() {
                let spent = self.blocks[at.0].instructions[from..].iter().map(cost).sum::<usize>();
                seal.set(Some(budget - spent as isize));
            }
            let Some((next, nctx, _, block)) = compiled else { return ctx };
            if self.leaves(&nctx) {
                let nctx = self.jumping(owner, nctx, next);
                self.end_block(block);
                let version = self.version(owner, next, nctx.clone());
                self.blocks[block.0].instructions.push(Residual::Jump(version));
                return nctx;
            }
            (pc, ctx, block_id) = (next, nctx, block);
        }
    }

    /// The generator of instruction `inst` at `pc`, if it is compiled by one: all but what the
    /// specializer lays out itself.
    fn decode(&self, pc: Pc, inst: &crate::chunk::Instruction) -> Option<Box<dyn NativeGen>> {
        match inst.0.Opcode() {
            op @ (Opcode::ADD | Opcode::SUB | Opcode::MUL | Opcode::DIV | Opcode::MOD | Opcode::POW) => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                debug!("{a} {b} {c}");
                Some(Box::new(emit_numeric(op, a as usize, b as usize, c as usize)))
            },
            op @ (Opcode::EQ | Opcode::LT | Opcode::LE) => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                debug!("{a} {b} {c}");
                Some(Box::new(emit_compare(op, a, b as usize, c as usize, pc + 1)))
            },
            Opcode::TEST => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                Some(Box::new(emit_test(a as usize, c, pc + 1)))
            },
            Opcode::TESTSET => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                Some(Box::new(emit_testset(a as usize, b as usize, c, pc + 1)))
            },
            Opcode::NOT => {
                let (a, b) = crate::vm::AB::unpack(inst.0);
                Some(Box::new(emit_not(a as usize, b as usize)))
            },
            Opcode::CLOSE => {
                let (a, _) = crate::vm::AB::unpack(inst.0);
                Some(Box::new(emit_close(a as usize)))
            },
            Opcode::TFORLOOP => {
                let (a, _, c) = crate::vm::ABC::unpack(inst.0);
                Some(Box::new(emit_tforloop(a as usize, c as usize, pc + 1)))
            },
            Opcode::VARARG => {
                let (a, b) = crate::vm::AB::unpack(inst.0);
                let params = unsafe { (*self.proto).param_count as usize };
                Some(Box::new(emit_vararg(a as usize, b as usize, params)))
            },
            Opcode::JMP => {
                let sbx = crate::vm::sBx::unpack(inst.0);
                Some(Box::new(emit_jmp(sbx, pc + 1)))
                //self.blocks[block_id].push(Residual::Jump(((pc as isize) + sbx as isize) as usize)); return ctx;
            },
            Opcode::UNM => {
                let (a, b) = crate::vm::AB::unpack(inst.0);
                Some(Box::new(emit_unm(a as usize, b as usize)))
            },
            Opcode::LEN => {
                let (a, b) = crate::vm::AB::unpack(inst.0);
                Some(Box::new(emit_len(a as usize, b as usize)))
            },
            Opcode::CONCAT => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                Some(Box::new(emit_concat(a as usize, b as usize, c as usize)))
            },
            Opcode::LOADK => {
                let (a, bx) = crate::vm::ABx::unpack(inst.0);
                let c: LValue<'src, 'intern> = unsafe { (&(&(*self.proto).constants.items)[bx as usize]).into() };
                Some(Box::new(emit_loadk(bx, c.typeof_(), a as usize)))
            },
            Opcode::LOADNIL => {
                let (a, b) = crate::vm::AB::unpack(inst.0);
                Some(Box::new(emit_loadnil(a as usize, b as usize)))
            },
            Opcode::LOADBOOL => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                Some(Box::new(emit_loadbool(a as usize, b != 0, c != 0, pc + 1)))
            },
            Opcode::MOVE => {
                let (a, b) = crate::vm::AB::unpack(inst.0);
                debug!("move {} {}", a, b);
                Some(Box::new(emit_move(a as usize, b as usize)))
            },
            Opcode::FORPREP => {
                let (a, sbx) = crate::vm::AsBx::unpack(inst.0);
                Some(Box::new(emit_forprep(a as usize, sbx, pc + 1)))
            },
            Opcode::FORLOOP => {
                let (a, sbx) = crate::vm::AsBx::unpack(inst.0);
                Some(Box::new(emit_forloop(a as usize, sbx, pc + 1)))
            },
            Opcode::GETUPVAL => {
                let (a, b) = crate::vm::AB::unpack(inst.0);
                Some(Box::new(emit_getupval(a as usize, b as usize)))
            },
            Opcode::SETUPVAL => {
                let (a, b) = crate::vm::AB::unpack(inst.0);
                Some(Box::new(emit_setupval(a as usize, b as usize)))
            },
            Opcode::CLOSURE => {
                let (a, bx) = crate::vm::ABx::unpack(inst.0);
                let proto = unsafe { &*self.proto };
                let count = proto.prototypes.items[bx as usize].upval_count as usize;
                let upvalues = proto.instructions.items[pc + 1..pc + 1 + count].iter()
                    .map(|pseudo| (pseudo.0.Opcode(), crate::vm::AB::unpack(pseudo.0).1 as usize))
                    .collect();
                Some(Box::new(emit_closure(a as usize, bx as usize, upvalues, pc + 1 + count)))
            },
            Opcode::SELF => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                Some(Box::new(emit_self(a as usize, b as usize, c as usize)))
            },
            Opcode::CALL => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                debug!("{} {} {}", a, b, c);
                // TODO: this should try to compile a new block and jump to it, and only
                // fallback to a trace exit if we need to run the fully generic code
                Some(Box::new(emit_call(a as usize, b as usize, c as usize)))
            },
            Opcode::GETGLOBAL => {
                let (a, bx) = crate::vm::ABx::unpack(inst.0);
                let kst = unsafe { &(&(*self.proto).constants.items)[bx as usize] };
                debug!("getglobal {} {} {:?}", a, bx, &kst);
                Some(Box::new(emit_getglobal(a as usize, bx as usize)))
            },
            Opcode::SETGLOBAL => {
                let (a, bx) = crate::vm::ABx::unpack(inst.0);
                let kst = unsafe { &(&(*self.proto).constants.items)[bx as usize] };
                Some(Box::new(emit_setglobal(a as usize, bx as usize)))
            },
            Opcode::GETTABLE => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                debug!("gettable {} {} {}", a, b, c);
                Some(Box::new(emit_gettable(a as usize, b as usize, c as usize)))
            },
            Opcode::SETTABLE => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                debug!("settable {} {} {}", a, b, c);
                Some(Box::new(emit_settable(a as usize, b as usize, c as usize)))
            },
            Opcode::NEWTABLE => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                Some(Box::new(emit_newtable(a as usize, b as usize, c as usize)))
            },
            Opcode::SETLIST => {
                let (a, b, c) = crate::vm::ABC::unpack(inst.0);
                Some(Box::new(emit_setlist(a as usize, b as usize, c as usize)))
            },
            _ => None,
        }
    }

    /// Where a jump in `ctx` to `target` goes: `target`, a version of a pc whose
    /// context accepts the jump's, once it forgets the types of registers
    /// holding no local (`forgotten`). See Note [Version compatibility].
    fn edge(&mut self, owner: &mut Owner, ctx: &Context, target: BlockId) -> BlockId {
        let Some(entered) = self.blocks[target.0].context.clone() else { return target };
        let pc = self.blocks[target.0].pc;
        let live = unsafe { self.proto.as_ref().unwrap() }.locals_in_scope(pc).unwrap_or(usize::MAX);
        let mut jumping = ctx.clone();
        forget_dead(owner, &mut jumping, live, None, &self.single_use);
        jumping.values.settle();
        // A jump may keep a register it wrote (`GetBlockKeeping`).
        assert!(entered.accepts(&jumping) || entered.accepts(ctx), "a jump in {} to a version for {}", jumping.tostring(owner), entered.tostring(owner));
        target
    }

    /// Before the residual ending a block: its GC safepoint, if it may have
    /// allocated since its last. See Note [Block safepoints].
    fn end_block(&mut self, block_id: BlockId) {
        let block = &mut self.blocks[block_id.0];
        if std::mem::take(&mut block.allocates) {
            block.instructions.push(Residual::GC);
        }
    }

    /// The context a jump in `ctx` to `dest_pc` carries: it forgets the types of
    /// every register not holding a local in scope there (`forgotten`), and the
    /// fragile facts about them, and which array a value of known type was
    /// loaded from, which lets paths that differ only in them share the target's
    /// version. See Note [Jumped-to contexts].
    fn jumping(&self, owner: &mut Owner, ctx: Rc<Context>, dest_pc: Pc) -> Rc<Context> {
        self.jumping_keeping(owner, ctx, dest_pc, None)
    }

    /// `jumping`, keeping what is known of register `kept`, which the jumping instruction wrote.
    /// See Note [Jumped-to contexts].
    fn jumping_keeping(&self, owner: &mut Owner, mut ctx: Rc<Context>, dest_pc: Pc, kept: Option<usize>) -> Rc<Context> {
        settle(&mut ctx);
        let in_scope = unsafe { self.proto.as_ref().unwrap() }.locals_in_scope(dest_pc);
        if let Some(in_scope) = in_scope.filter(|&in_scope| forgets(&ctx, in_scope)) {
            forget_dead(owner, Rc::make_mut(&mut ctx), in_scope, kept, &self.single_use);
        }
        // An element of a known type was guarded, or its array's kind is known:
        // what it was loaded from tells no more. Only the version jumped to is
        // found without it, so it still accepts the jump. See Note [Array kinds].
        let typed: Vec<usize> = (0..ctx.types.len())
            .filter(|&slot| ctx.slot(slot) != CType::Unknown && ctx.values.has_field(Loc::root(Root::Slot(slot as u16)), Label::ElementOf))
            .collect();
        if !typed.is_empty() {
            let known = Rc::make_mut(&mut ctx);
            for slot in typed {
                known.values.unlink(Loc::root(Root::Slot(slot as u16)), Label::ElementOf);
            }
        }
        // Nor what a quotient was divided from. See Note [Quotients].
        let quotients: Vec<(usize, Label)> = (0..ctx.types.len())
            .flat_map(|slot| ctx.values.labels(Loc::root(Root::Slot(slot as u16))).into_iter().filter(|label| matches!(label, Label::Quotient(_))).map(move |label| (slot, label)))
            .collect();
        if !quotients.is_empty() {
            let known = Rc::make_mut(&mut ctx);
            for (slot, label) in quotients {
                known.values.unlink(Loc::root(Root::Slot(slot as u16)), label);
            }
        }
        ctx
    }

    /// A new, empty block starting at `pc` (see `Block::pc`).
    pub fn new_block(&mut self, pc: Pc) -> BlockId {
        self.blocks.push(Block { proto: self.proto as usize, ..Block::new(pc) });
        BlockId(self.blocks.len() - 1)
    }

    /// The block a thunk forced at `thunk_pc` in `block` lays its code out in: its own, from the
    /// thunk on, unless its JIT code can only be stitched to a jump or the layout after it stays
    /// (not `appends`). Then it is a new block at `pc` the thunk becomes a jump to. See Note [Thunk
    /// stitching].
    fn reopen(&mut self, block: BlockId, thunk_pc: usize, pc: Pc, appends: bool) -> BlockId {
        if !appends || self.compiled(block) {
            let at = self.new_block(pc);
            self.jump_thunk(block, thunk_pc, at);
            at
        } else {
            self.blocks[block.0].instructions.truncate(thunk_pc);
            block
        }
    }

    /// Replace the thunk at `off` in `block` with a jump to `target`, and its
    /// JIT code too, if any, once `target` has some. See Note [Thunk stitching].
    pub fn jump_thunk(&mut self, block: BlockId, off: usize, target: BlockId) {
        self.blocks[block.0].instructions[off] = Residual::Jump(target);
        #[cfg(feature = "jit")]
        self.link_thunk(block, off, target);
    }

    /// Whether `block` has JIT code, so a thunk in it must be forced into a
    /// jump. See Note [Thunk stitching].
    fn compiled(&self, block: BlockId) -> bool {
        #[cfg(feature = "jit")]
        return self.jctx.blocks.contains_key(&block);
        #[cfg(not(feature = "jit"))]
        return false;
    }

    /// The thunk a `GuardDynamic` yield ends its block in. See Note [Dynamic guards].
    fn make_dynamic_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, test: Rc<dyn Window>, pc: SubPc, mut thunk_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            test.interp(owner, state);
            let passed = state.select == 1;
            let block = vm.reopen(block_id, thunk_pc, pc.0, true);
            vm.blocks[block.0].instructions.push(Residual::GuardDynamic(test.clone()));
            let (fail, pass) = if passed {
                let pass = vm.subblock(owner, pc.next_true(), thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Matched);
                let fail = vm.make_side_thunk(block, thunk_coro.clone(), pc.next_false(), thunk_ctx.clone(), ResumeArg::Failed);
                (Residual::Thunk(fail), Residual::Jump(pass))
            } else {
                let fail = vm.subblock(owner, pc.next_false(), thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Failed);
                let pass = vm.make_side_thunk(block, thunk_coro.clone(), pc.next_true(), thunk_ctx.clone(), ResumeArg::Matched);
                (Residual::Jump(fail), Residual::Thunk(pass))
            };
            vm.blocks[block.0].instructions.push(fail);
            vm.blocks[block.0].instructions.push(pass);
        })))
    }

    /// Whether the promote at `site` of the running function has, or may have, a version for
    /// `value`: one of the first `PROMOTE_SITE_VALUES` values it sees. See Note [Promoted values].
    fn promotes(&mut self, site: Pc, value: i32) -> bool {
        let values = self.promoted.entry((self.proto, site)).or_default();
        values.contains(&value) || (values.len() < PROMOTE_SITE_VALUES && values.insert(value))
    }

    /// The thunk a `Promote` of `slot` ends its block in: forced, it guards the
    /// slot equal to the integer it holds, and continues past the guard with
    /// that value promoted, the guard's other way promoting again. See Note [Promoted values].
    fn make_promote_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, slot: usize, pc: SubPc, mut thunk_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let LValue::Integer(value) = state.vals[state.base + slot].unbox() else { unreachable!("a promote's argument is an integer") };
            if !vm.promotes(pc.0, value) {
                let rest = vm.subblock(owner, pc.next_false(), thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Failed);
                vm.jump_thunk(block_id, thunk_pc, rest);
                return;
            }
            let test: Rc<dyn Window> = Rc::new(crate::generators::EqualsK::new(value, &[slot]));
            let block = vm.reopen(block_id, thunk_pc, pc.0, true);
            vm.blocks[block.0].instructions.push(Residual::GuardDynamic(test));
            // Past the guard, the slot holds the value too.
            let mut promoted = thunk_ctx.clone();
            Rc::make_mut(&mut promoted).promote(pc.0, value);
            Rc::make_mut(&mut promoted).values.learn(Loc::root(Root::Slot(slot as u16)), Known::Constant { value, origins: None });
            let pass = vm.subblock(owner, pc.next_true(), promoted, thunk_coro.clone(), ResumeArg::Integer(value));
            let fail = vm.make_side_thunk(block, thunk_coro.clone(), pc.next_false(), thunk_ctx.clone(), ResumeArg::Failed);
            vm.blocks[block.0].instructions.push(Residual::Thunk(fail));
            vm.blocks[block.0].instructions.push(Residual::Jump(pass));
        })))
    }

    /// A `GuardDynamic`'s side not yet taken, compiled and jumped to in its
    /// place when first taken. See Note [Dynamic guards].
    /// The thunk a `Narrow` of `slot`, a double, ends its block in. See Note
    /// [Narrowing].
    fn make_narrow_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, slot: usize, pc: SubPc, mut thunk_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let value = state.vals[state.base + slot];
            let whole = value.representation() == LType::Double && value.as_number().is_some_and(crate::lboxed::is_integer);
            if !whole {
                // Not narrowed, so not tried at runtime.
                let rest = vm.subblock(owner, pc.next_false(), thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Failed);
                vm.jump_thunk(block_id, thunk_pc, rest);
                return;
            }
            // Narrowed by an optimistic op: on its hot path the slot is an integer, on
            // its cold path still the double. See Note [Optimistic ops].
            let at = vm.new_block(pc.0);
            vm.jump_thunk(block_id, thunk_pc, at);
            let mut written = thunk_ctx.clone();
            Rc::make_mut(&mut written).effect(Effect::Write(slot));
            let mut narrowed = written.clone();
            Rc::make_mut(&mut narrowed).set_types(owner, vec![(slot, CType::Type(LType::Integer))], &vm.single_use);
            vm.blocks[at.0].instructions.push(Residual::ExecWindow(Rc::new(crate::generators::ToInteger::new(&[slot]))));
            let hot = vm.subblock(owner, pc.next_true(), narrowed, thunk_coro.clone(), ResumeArg::Matched);
            let cold = vm.new_block(pc.0);
            let side = vm.make_side_thunk(cold, thunk_coro.clone(), pc.next_false(), written, ResumeArg::Failed);
            vm.blocks[cold.0].instructions.push(Residual::Thunk(side));
            vm.blocks[at.0].instructions.push(Residual::Branch { hot, cold });
        })))
    }

    /// Widen slot `slot` of `block`, an integer, statically if a fact says it holds a
    /// whole constant: the constant is stored again in the double encoding, and its
    /// load queued to be rebuilt as a double. Whether it was. See Note [Widening].
    fn widen_constant(&mut self, owner: &mut Owner, ctx: &mut Rc<Context>, slot: usize, block: BlockId) -> bool {
        let Some(value) = ctx.constant(slot) else { return false };
        // Rebuilt from where the constant was loaded, as a double. See Note
        // [Contraction].
        if let Some(set) = ctx.values.fact(Loc::root(Root::Slot(slot as u16)), CONSTANT).and_then(Known::origins) {
            let origins: Vec<Origin> = owner.ro(set).iter().filter(|origin| owner.ro(origin).rebuild.is_some()).cloned().collect();
            let queued = |origin: &Origin| self.contractions.iter().any(|(_, queued, _)| queued.iter().any(|known| Rc::ptr_eq(known, origin)));
            let queues = !origins.is_empty() && !origins.iter().all(queued);
            #[cfg(feature = "tracing")]
            crate::tracing::instant("spec", "widen", &[
                ("line", self.traced_line(owner).into()),
                ("slot", slot.into()),
                ("block", block.0.into()),
                ("origins", owner.ro(set).iter().map(|origin| {
                    let o = owner.ro(origin);
                    format!("{}@{}{}", o.block.0, o.offset, if o.rebuild.is_some() { "" } else { " rebuilt" })
                }).collect::<Vec<_>>().join(",").as_str().into()),
                ("queued", (queues as u64).into()),
            ]);
            if queues {
                self.contractions.push((self.proto, origins, ResumeArg::Type(CType::Type(LType::Double))));
            }
        }
        self.blocks[block.0].instructions.push(Residual::ExecWindow(Rc::new(crate::generators::WidenK::new(value, &[slot]))));
        // The fact dropped by the write: its type says what it would, so no version
        // keeps it apart.
        let ctx = Rc::make_mut(ctx);
        ctx.effect(Effect::Write(slot));
        ctx.set_types(owner, vec![(slot, CType::Type(LType::Double))], &self.single_use);
        true
    }

    /// Where the yield of `coro` at `pc` in `ctx` introduces a fact: rebuilding
    /// truncates `block` there and resumes `coro` in `ctx`, without the fact.
    /// See Note [Contraction].
    fn origin(&self, block: BlockId, coro: Box<dyn NativeGen>, pc: SubPc, ctx: Rc<Context>) -> Origin {
        let offset = self.blocks[block.0].instructions.len();
        // Its function's, which needn't be the frame's it runs in: an inlined call's frame
        // needn't be made. See Note [Inlined frames].
        let proto = self.proto as LProto<'static, 'static>;
        // The origin becomes a thunk laying out the rebuilt code. See Note [Contraction].
        let rebuild = move |vm: &mut Specializer, owner: &mut Owner, how: ResumeArg| {
            let thunk = ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
                // Nothing returns into the residuals after it, which it truncates: the rebuild
                // waited until nothing ran past it.
                assert!(!state.callstack.iter().filter_map(|entry| entry.returns_to()).any(|ret| ret.0 == block && ret.1 > thunk_pc), "a frame returns past a rebuilt origin");
                let at = vm.reopen(block, thunk_pc, pc.0, true);
                if at == block && vm.cuts.get(&block).is_some_and(|&cut| cut > thunk_pc) {
                    vm.cuts.remove(&block);
                }
                vm.rebuilding.remove(&(block, offset));
                let running = vm.proto;
                vm.set_current(proto as LProto<'_, '_>);
                let compiled = vm.compile_one(owner, pc, ctx.clone(), coro.clone(), how.clone(), at);
                vm.go_on(owner, compiled);
                vm.set_current(running);
            })));
            // The earliest's of the origins sharing the residual. See Note [Contraction].
            if vm.rebuilding.get(&(block, offset)).is_some_and(|&earlier| earlier < pc.0) {
                return;
            }
            vm.rebuilding.insert((block, offset), pc.0);
            let residuals = &mut vm.blocks[block.0].instructions;
            if offset < residuals.len() {
                residuals[offset] = Residual::Thunk(thunk);
            } else {
                residuals.push(Residual::Thunk(thunk));
            }
            vm.cuts.insert(block, offset + 1);
        };
        Rc::new(TLCell::new(OriginState { rebuild: Some(Box::new(rebuild)), block, offset, proto, pc, used: false }))
    }

    /// The thunk a field load with no hash key ends its block in: forced, it lays the load out for
    /// whether the table in `place` lacks the field then. See Note [Single-use hash keys].
    fn make_field_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, place: usize, key: LConstant<'static, 'static>, pc: SubPc, mut thunk_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let at = vm.reopen(block_id, thunk_pc, pc.0, true);
            let LValue::Table(tab) = state.vals[state.base + place].unbox() else { unreachable!("a field load of a table") };
            let (bits, hash) = key_hash(&key);
            let lacks = tab.ro(owner).field(bits, hash).is_none();
            #[cfg(feature = "tracing")]
            crate::tracing::instant("spec", "field_layout", &[
                ("line", vm.traced_line(owner).into()),
                ("pc", pc.0.into()),
                ("lacks", (lacks as u64).into()),
            ]);
            // Each layout's code is its own, since their ops' hot and cold ways mean opposite things.
            let laid = if lacks { pc.next_true() } else { pc.next_false() };
            let compiled = vm.compile_one(owner, laid, thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Field(lacks, bits, hash), at);
            vm.go_on(owner, compiled);
        })))
    }

    /// The thunk an optimistic integer op's `Encoding` ends its block in: forced, it lays out the
    /// op as the integer one, from an origin its first overflow rebuilds it from, if its result
    /// fits for its operands' values, and else as the double one. See Note [Optimistic ops].
    fn make_encoding_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, pc: SubPc, mut thunk_ctx: Rc<Context>, fits: Fits) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let at = vm.reopen(block_id, thunk_pc, pc.0, true);
            let fit = (fits.0)(state);
            #[cfg(feature = "tracing")]
            crate::tracing::instant("spec", "encoding", &[
                ("line", vm.traced_line(owner).into()),
                ("pc", pc.0.into()),
                ("block", at.0.into()),
                ("encoding", if fit { "integer" } else { "double" }.into()),
            ]);
            let answer = if fit {
                vm.encoding = Some(vm.origin(at, thunk_coro.clone(), pc, thunk_ctx.clone()));
                ResumeArg::Type(CType::Type(LType::Integer))
            } else {
                ResumeArg::Type(CType::Type(LType::Double))
            };
            let compiled = vm.compile_one(owner, pc, thunk_ctx.clone(), thunk_coro.clone(), answer, at);
            vm.go_on(owner, compiled);
            vm.encoding = None;
        })))
    }

    /// An optimistic op's cold way, as `make_side_thunk`'s, which the first time it's taken also
    /// queues where the op's encoding was asked, if anywhere, to be rebuilt computing it in the
    /// double encoding. See Note [Optimistic ops].
    fn make_overflow_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, pc: SubPc, mut thunk_ctx: Rc<Context>, asked: Option<Origin>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let side = vm.subblock(owner, pc, thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Failed);
            vm.jump_thunk(block_id, thunk_pc, side);
            if !overflow_rebuilds() {
                return;
            }
            let Some(origin) = asked.clone().filter(|origin| owner.ro(origin).rebuild.is_some()) else { return };
            vm.queue_contraction(owner, origin, ResumeArg::Type(CType::Type(LType::Double)));
        })))
    }

    fn make_learn_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, slot: usize, pc: SubPc, mut thunk_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let LValue::Table(tab) = state.vals[state.base + slot].unbox() else { unreachable!("jit.learn of a table") };
            let mut keys: Vec<LConstant<'static, 'static>> = tab.ro(owner).hash.keys().filter_map(|key| match key.boxed().unbox() {
                // As the generator's constants, the intern arena outlives the code.
                LValue::InternedString(name) => Some(unsafe { core::mem::transmute::<LConstant<'_, '_>, LConstant<'static, 'static>>(crate::chunk::Constant::String(name)) }),
                _ => None,
            }).collect();
            keys.sort_by(|a, b| match (a, b) {
                (crate::chunk::Constant::String(a), crate::chunk::Constant::String(b)) => a.as_bytes().cmp(b.as_bytes()),
                _ => std::cmp::Ordering::Equal,
            });
            let rest = vm.subblock(owner, pc.next_true(), thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Keys(keys.into()));
            vm.jump_thunk(block_id, thunk_pc, rest);
        })))
    }

    /// The thunk a `LearnKind` of `slot` ends its block in: forced on a table whose array part is of
    /// one kind, a guard of it, past which the context knows it; else the code after it, knowing
    /// nothing more. See `jit.learn` in `library`.
    fn make_learn_kind_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, slot: usize, pc: SubPc, mut thunk_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let LValue::Table(tab) = state.vals[state.base + slot].unbox() else { unreachable!("jit.learn of a table's field") };
            let kind = tab.ro(owner).kind;
            const TYPES: [LType; 8] = [LType::Nil, LType::Bool, LType::String, LType::Closure, LType::Table, LType::Integer, LType::Double, LType::Userdata];
            let Some(of) = TYPES.into_iter().find(|t| t.bit() == kind).filter(|&t| t != LType::Nil) else {
                let rest = vm.subblock(owner, pc.next_false(), thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Failed);
                vm.jump_thunk(block_id, thunk_pc, rest);
                return;
            };
            let test: Rc<dyn Window> = Rc::new(KindIs::new(of, &[slot]));
            let block = vm.reopen(block_id, thunk_pc, pc.0, true);
            vm.blocks[block.0].instructions.push(Residual::GuardDynamic(test));
            let mut known = (*thunk_ctx).clone();
            known.learn_kind(Root::Slot(slot as u16), Kind::Of(of));
            let pass = vm.subblock(owner, pc.next_true(), Rc::new(known), thunk_coro.clone(), ResumeArg::Matched);
            let fail = vm.make_side_thunk(block, thunk_coro.clone(), pc.next_false(), thunk_ctx.clone(), ResumeArg::Failed);
            vm.blocks[block.0].instructions.push(Residual::Thunk(fail));
            vm.blocks[block.0].instructions.push(Residual::Jump(pass));
        })))
    }

    /// Trip `tab`'s watchpoint: it is no longer watched, its watch sites are unpublished, and each
    /// frame paused at a call goes on in code knowing no element. See Note [Watched tables].
    fn trip(&mut self, owner: &mut Owner, state: &mut RunState, tab: Tc<Table>) {
        tab.rw(owner).watched = false;
        self.tripped(owner, state, tab.0.to_addr());
    }

    /// Handle the watchpoints natives' stores tripped, if any. See Note [Watched tables].
    fn trip_pending(&mut self, owner: &mut Owner, state: &mut RunState) {
        if !crate::vm::TRIPPED.swap(false, std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        for table in crate::vm::PENDING_TRIPS.with(|pending| std::mem::take(&mut *pending.borrow_mut())) {
            self.tripped(owner, state, table);
        }
    }

    /// The table at `table` was tripped. See `trip`.
    fn tripped(&mut self, owner: &mut Owner, state: &mut RunState, table: u64) {
        self.frozen.retain(|_, frozen| frozen.0.to_addr() != table);
        for site in self.watches.remove(&table).unwrap_or_default() {
            let Location(block, off) = site.at;
            self.blocks[block.0].instructions[off] = Residual::Thunk(site.unwatched);
            #[cfg(feature = "jit")]
            self.unlink_thunk(block, off);
        }
        for i in 0..state.callstack.len() {
            let ret = match state.callstack[i].ret {
                Return::To(at) => match self.continuation_sites.get(&at).cloned() {
                    Some(site) if site.ctx.trips() => {
                        // The code of the function the frame runs, which needn't be the tripping one.
                        let block = self.new_block(self.blocks[at.0.0].pc);
                        self.blocks[block.0].proto = self.blocks[at.0.0].proto;
                        let mut ctx = (*site.ctx).clone();
                        ctx.effect(Effect::Trip);
                        let after = match site.after {
                            After::Version(pc, ctx) => {
                                let mut ctx = (*ctx).clone();
                                ctx.effect(Effect::Trip);
                                After::Version(pc, Rc::new(ctx))
                            },
                            after => after,
                        };
                        let thunk = self.make_continuation_thunk(block, Rc::new(ctx), site.captured, site.rest, site.a, site.c, after, None, 0, true);
                        self.blocks[block.0].instructions.push(Residual::Thunk(thunk));
                        Return::To(Location(block, 0))
                    },
                    _ => continue,
                },
                Return::Inlined(continuation) => {
                    let continuation = unsafe { &*(continuation as *const Continuation) };
                    if !continuation.caller.trips() {
                        continue;
                    }
                    let mut caller = continuation.caller.clone();
                    caller.effect(Effect::Trip);
                    let unwatched = Rc::new(Continuation { caller, ..continuation.clone() });
                    let at = Rc::as_ptr(&unwatched) as u64;
                    self.continuations.push(unwatched);
                    Return::Inlined(at)
                },
            };
            state.callstack[i].ret = ret;
        }
    }

    /// The thunk a watch site of the table in `slot` ends its block in: forced on a watched table,
    /// if `watches`, it is one of the table's watch sites, the code after it knowing the table is
    /// still watched; else, as the site a trip puts back, the code after it knowing nothing. See
    /// Note [Watched tables].
    fn make_watch_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, slot: usize, pc: SubPc, mut thunk_ctx: Rc<Context>, watches: bool, freezes: bool) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let boxed = state.vals[state.base + slot];
            let LValue::Table(tab) = boxed.unbox() else { unreachable!("a watch site of a table") };
            let site = (vm.proto as usize, pc.0);
            let watched = watches && vm.watch_versions.get(&site).is_none_or(|&versions| versions < MAX_VERSIONS) && {
                if freezes {
                    tab.rw(owner).watched = true;
                }
                tab.ro(owner).watched
            };
            if !watched {
                let rest = vm.subblock(owner, pc.next_false(), thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Failed);
                vm.jump_thunk(block_id, thunk_pc, rest);
                return;
            }
            *vm.watch_versions.entry(site).or_default() += 1;
            let unwatched = vm.make_watch_thunk(block_id, thunk_coro.clone(), slot, pc, thunk_ctx.clone(), false, false);
            vm.watches.entry(tab.0.to_addr()).or_default().push(WatchSite { at: Location(block_id, thunk_pc), unwatched });
            // SAFETY: as `ctypeof_`'s: the specializer is parameterized over the VM's own lifetimes,
            // which the thunk's signature doesn't say, and it outlives the table it roots.
            vm.frozen.insert(boxed.bits(), unsafe { core::mem::transmute::<Tc<Table<'_, '_>>, Tc<Table<'static, 'static>>>(tab.clone()) });
            // Which table it is, past a guard; another table fails it to a site of its own.
            let guard = vm.new_block(pc.0);
            vm.blocks[block_id.0].instructions[thunk_pc] = Residual::PatchableJump(guard);
            #[cfg(feature = "jit")]
            vm.link_thunk(block_id, thunk_pc, guard);
            let mut ctx = thunk_ctx.clone();
            Rc::make_mut(&mut ctx).values.learn(Loc::root(Root::Slot(slot as u16)), Known::Watched(boxed.bits()));
            let pass = vm.subblock(owner, pc.next_true(), ctx, thunk_coro.clone(), ResumeArg::Matched);
            let (coro, ctx) = (thunk_coro.clone(), thunk_ctx.clone());
            let other = ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, _: &mut Owner, _: &mut RunState, other_pc: usize| {
                let site = vm.new_block(pc.0);
                let thunk = vm.make_watch_thunk(site, coro.clone(), slot, pc, ctx.clone(), true, freezes);
                vm.blocks[site.0].instructions.push(Residual::Thunk(thunk));
                vm.jump_thunk(guard, other_pc, site);
            })));
            vm.blocks[guard.0].instructions.extend([
                Residual::GuardDynamic(Rc::new(crate::generators::IsValue::new(boxed.bits(), &[slot]))),
                Residual::Thunk(other),
                Residual::Jump(pass),
            ]);
        })))
    }

    /// The element of the table in `table` at RK `key`, as `ResumeArg::Element`, if the context
    /// knows which frozen table it is and the key, and the element is in its array part, not nil.
    /// See Note [Frozen tables].
    fn frozen_element(&self, owner: &Owner, ctx: &Context, table: usize, key: usize) -> Option<ResumeArg> {
        let Some(&Known::Watched(bits)) = ctx.values.fact(Loc::root(Root::Slot(table as u16)), WATCHED) else { return None };
        let tab = self.frozen.get(&bits)?;
        let k = if key & 0x100 != 0 {
            let crate::chunk::Constant::Number(n) = (unsafe { &(&(*self.proto).constants.items)[key & 0xff] }) else { return None };
            is_integer(n.0).then_some(n.0 as i64)?
        } else {
            ctx.constant(key)? as i64
        };
        let element = *tab.ro(owner).array.get(usize::try_from(k - 1).ok()?)?;
        if element.is_nil() {
            return None;
        }
        let value = element.unbox();
        let constant = match value {
            LValue::Integer(value) => i32::try_from(value).ok(),
            _ => None,
        };
        Some(ResumeArg::Element(element.bits(), value.ctypeof_(owner), constant))
    }

    fn make_side_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, pc: SubPc, mut thunk_ctx: Rc<Context>, arg: ResumeArg) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let side = vm.subblock(owner, pc, thunk_ctx.clone(), thunk_coro.clone(), arg.clone());
            vm.jump_thunk(block_id, thunk_pc, side);
        })))
    }

    /// The thunk a `Versions` ends its block in: forced, it lays out the code after with the
    /// count, at a point of its own: at the call's, the version found would be the one the
    /// thunk is in. See `jit.versions` in `library`.
    fn make_versions_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, pc: SubPc, mut thunk_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let count = vm.versions_entering(owner, block_id);
            let rest = vm.subblock(owner, pc.next_true(), thunk_ctx.clone(), thunk_coro.clone(), ResumeArg::Integer(count as i32));
            vm.jump_thunk(block_id, thunk_pc, rest);
        })))
    }

    /// The most versions the running function has at the point of a version code reaching
    /// `block` was entered at: those it has there, apart from those the trimming found
    /// unreachable and those a queued contraction will forget. See `jit.versions` in `library`.
    fn versions_entering(&self, owner: &Owner, block: BlockId) -> usize {
        let mut from: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
        for (id, at) in self.blocks.iter().enumerate() {
            for target in Self::targets(&at.instructions) {
                from.entry(target).or_default().push(BlockId(id));
            }
        }
        // Back from `block` to the versions code reaching it was entered at.
        let mut entries: Vec<BlockId> = Vec::new();
        let mut seen: std::collections::HashSet<BlockId> = std::collections::HashSet::new();
        let mut work = vec![block];
        while let Some(at) = work.pop() {
            if !seen.insert(at) {
                continue;
            }
            if self.blocks[at.0].context.is_some() {
                entries.push(at);
            } else {
                work.extend(from.get(&at).into_iter().flatten().copied());
            }
        }
        let queued = |set: &Origins| owner.ro(set).iter().any(|origin| {
            self.contractions.iter().any(|(of, queued, _)| *of == self.proto && queued.iter().any(|known| Rc::ptr_eq(known, origin)))
        });
        let doomed = |ctx: &Context| ctx.values.all_facts().any(|fact| fact.origins().is_some_and(queued))
            || ctx.hkeys.iter().any(|hkey| hkey.origins.0.as_ref().is_some_and(queued));
        let versions = self.versions.get(&self.proto).unwrap();
        entries.iter().filter_map(|entry| versions.iter().find(|(_, block)| **block == *entry).map(|(key, _)| key)).map(|(at, ctx)| {
            versions.iter().filter(|((there, theirs), block)| there == at && theirs.same_point(ctx) && !self.unreachable.contains(*block) && !doomed(theirs)).count()
        }).max().unwrap_or(0)
    }

    /// The thunk a `Guard(idx, t)` (`expected` `CType::Type(t)`) or a
    /// `GuardCType(idx, expected)` ends its block in when the context can't
    /// answer it.
    /// With `field`, the slot was just loaded from that hash key's field, of no
    /// stable type (`FieldType`), whose type is the one found too. See Note
    /// [Field types].
    /// A thunk finding out the type of STACK[idx] for a guard of `expected`.
    /// A function found gets its identity guarded too, unless the chain of
    /// thunks this one is in guards `identities` of them already, `MAX_VERSIONS`
    /// (Note [Call sites]).
    fn make_discovery_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, idx: usize, expected: CType, field: Option<HashRef>, pc: SubPc, mut thunk_ctx: Rc<Context>, appends: bool, identities: usize) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);

        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            // Each forcing stitches the thunk where it was forced, in `block_id`: one
            // thunk can be the failure of more than one guard there.
            let mut block_id = block_id;
            // The thunk was forced, so now we know the runtime value and if it
            // will pass the guard or not.
            // Instead of emitting a guard against `expected`, we can instead just fill in the real
            // type and guard the rest of the generator execution under that as a new block
            // version: if there was a guard against an unknown value and the type would fail, we
            // can be pretty confident that the bytecode operator will try more type guards until
            // it finds the correct one for the type we filled in, and the intermediate guards will
            // be statically false and so not emit any more thunks. Maybe this messes up if
            // bytecode operators don't fully resolve types in a total order? But you can just
            // like, not do that. If needed, there's a jankier version of this that filters the
            // remainder of thunk_coro to hoist specifically the successful type guard for idx in
            // our git history.
            //
            // A number's type is its encoding, found a step down the lattice at a
            // time: see Note [Integers].
            let mut thunk_coro  = thunk_coro.clone();
            let found_field = state.vals[state.base + idx].unbox().typeof_();
            let found = CType::Type(found_field);
            // An element of an array part whose kind is the element's
            // representation: the array's kind is tested in place of the
            // element's, and is known after. See Note [Array kinds].
            // The runtime kind of the array the element was loaded from, its table read the most
            // direct way. See Note [Reaching values].
            let element_of = [Label::ElementOf];
            let table = Loc { root: Root::Slot(idx as u16), path: &element_of };
            let reach = thunk_ctx.reach(table);
            let array = reach.value(owner, state).map(|value| {
                let LValue::Table(tab) = value.unbox() else { unreachable!("an element of an array part not of a table") };
                tab.ro(owner).kind
            });
            let kind_of = array.filter(|kind| *kind == found_field.bit()).is_some();
            // A value the context knows is a number only has its encoding tested.
            let guard = if kind_of {
                Residual::GuardDynamic(match reach {
                    Reach::Slot(slot) => Rc::new(KindIs::new(found_field, &[slot as usize])),
                    Reach::Cell { index, .. } | Reach::Upvalue { index, .. } => Rc::new(UpvalKindIs::new(index, found_field, &[])),
                    Reach::Closure { slot, index } => Rc::new(CalledUpvalKindIs::new(index, found_field, &[slot as usize])),
                    Reach::Native(_) | Reach::Unknown => unreachable!("an array read through no slot or upvalue"),
                })
            } else if thunk_ctx.types[idx] == CType::Number {
                Residual::NumericGuard { idx, expected: found_field }
            } else {
                Residual::Guard { idx, expected: found_field }
            };
            let mut forced_ctx = thunk_ctx.clone();;
            let mut forced_mut = Rc::make_mut(&mut forced_ctx);
            forced_mut.types[idx] = found.clone();
            if kind_of {
                forced_mut.values.learn(table, Known::Kind(Kind::Of(found_field)));
            }
            // An array of two representations or more stays mixed.
            if array.is_some_and(|kind| kind.count_ones() > 1) {
                forced_mut.values.learn(table, Known::Kind(Kind::Mixed));
            }
            // A slot holding an upvalue's value tells of the upvalue: the type the
            // guard found, and past a function's identity guard below, which
            // function. See Note [Fragile information].
            if let Some(href) = field {
                Rc::make_mut(&mut forced_mut.hkeys)[href.0 as usize].known_type = Some(CType::Type(found_field));
            }
            let holds = forced_mut.holds(idx);
            if let Some(upvalue) = &holds {
                forced_mut.learn_upvalue(upvalue.clone(), found.clone());
            }
            // A slot holding a field's or a global's value tells of it too. See Note [Field facts].
            forced_mut.learn_held(idx, field, found.clone());
            debug!("forcing thunk with {} == {}", found, expected);
            // Continued as a guard the context answers would be, so the ways
            // finding out and knowing share the subblock.
            let (next, arg) = navigate(pc, &expected, &found);
            // TODO: search for if we already have a compatible block
            block_id = vm.reopen(block_id, thunk_pc, pc.0, appends);
            vm.blocks[block_id.0].instructions.push(guard);
            // If we're in the success block and the guarded value is a function, we can
            // also try to emit a guard to specialize the function value as well. This lets us
            // specialize code like `local print = print; print("xyz");`. Up to MAX_VERSIONS
            // of them: past that, the value is only a function. See Note [Call sites].
            let idx_ctype = Some(state.vals[state.base + idx].unbox().ctypeof_(owner))
                .filter(|ctype| matches!(ctype, CType::NativeFunction(_) | CType::LuaFunction(_)))
                .filter(|_| identities < MAX_VERSIONS);
            let identities = identities + idx_ctype.is_some() as usize;
            // Push the same thunk down for the next value that fails the guard
            let fail_thunk = vm.make_discovery_thunk(block_id, thunk_coro.clone(), idx, expected.clone(), field, pc, thunk_ctx.clone(), false, identities);
            vm.blocks[block_id.0].instructions.push(Residual::Thunk(fail_thunk.clone()));
            if let Some(CType::NativeFunction(nf)) = &idx_ctype {
                // We know this original value has the correct native function, and so can compile
                // a block for it immediately.
                forced_mut.types[idx] = idx_ctype.clone().unwrap();
                if let Some(upvalue) = holds {
                    forced_mut.learn_upvalue(upvalue, idx_ctype.clone().unwrap());
                }
                forced_mut.learn_held(idx, field, idx_ctype.clone().unwrap());
                let guard_block = vm.subblock(owner, next, forced_ctx, thunk_coro, arg);
                // However future executions may have change the native function out from under us.
                // Emit a guard for the pointer identity: if it passes we're fine, but if it fails
                // we have to do this all over again with the newly observed type (up to our block
                // limit).
                let call = nf.get_ptr();
                vm.blocks[block_id.0].instructions.push(Residual::NativeGuard { idx, ptr: call });
                // TODO: this fail thunk could be a bit more efficient, where it doesn't actually
                // need to re-emit the Guard against Closure - but also it's unlikely to matter
                // much.
                vm.blocks[block_id.0].instructions.push(Residual::Thunk(fail_thunk));
                vm.blocks[block_id.0].instructions.push(Residual::Jump(guard_block));
            } else if let Some(&CType::LuaFunction(proto)) = idx_ctype.as_ref() {
                // Likewise we can do the same thing with statically known Lua functions
                forced_mut.types[idx] = idx_ctype.clone().unwrap();
                if let Some(upvalue) = holds {
                    forced_mut.learn_upvalue(upvalue, idx_ctype.clone().unwrap());
                }
                forced_mut.learn_held(idx, field, idx_ctype.clone().unwrap());
                let guard_block = vm.subblock(owner, next, forced_ctx, thunk_coro, arg);
                let proto = proto.cast();
                vm.blocks[block_id.0].instructions.push(Residual::LuaGuard { idx, ptr: proto });
                vm.blocks[block_id.0].instructions.push(Residual::Thunk(fail_thunk));
                vm.blocks[block_id.0].instructions.push(Residual::Jump(guard_block));
            } else {
                let guard_block = vm.subblock(owner, next, forced_ctx, thunk_coro, arg);
                vm.blocks[block_id.0].instructions.push(Residual::Jump(guard_block));
            }

            debug!("after compiling thunk, blocks look like {:?}", vm.blocks);
        })))
    }

    /// The thunk an inlined callee's RETURN A B ends its block in: run, it lays out the return to
    /// the code after the call its frame's entry continues, and a jump to it. See Note [Inlined
    /// calls].
    fn make_inline_return_thunk(&self, block_id: BlockId, mut ctx: Rc<Context>, a: usize, b: u16, closes: bool) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let Some(&CallstackEntry { ret: Return::Inlined(continuation), .. }) = state.callstack.last() else {
                unreachable!("an inlined call's return outside its frame")
            };
            // SAFETY: a continuation lives as long as the specializer does.
            let continuation = unsafe { &*(continuation as *const Continuation) };
            let block = vm.reopen(block_id, thunk_pc, vm.blocks[block_id.0].pc, true);
            let after = vm.inline_return(owner, &ctx, continuation, a, b as usize);
            // A count of results known statically moves them as window ops in the caller's frame,
            // missing ones nil: values the JIT's window only renames. Every result up to the top
            // moves as a return's do.
            let moves = b == 0;
            let mut layout = vec![Residual::InlineReturn { a: a as u16, b, closes, call: continuation.a, moves }];
            if moves {
                layout.push(Residual::Arrive { a: continuation.a, c: continuation.c });
            } else {
                let (call, c, returned) = (continuation.a as usize, continuation.c as usize, b as usize - 1);
                for i in 0..if c == 0 { returned } else { c - 1 } {
                    let result: Rc<dyn Window> = if i < returned {
                        Rc::new(crate::generators::Move::new(&[call + 1 + a + i, call + i]))
                    } else {
                        Rc::new(crate::generators::LoadNil::new(&[call + i]))
                    };
                    layout.push(Residual::ExecWindow(result));
                }
                if c == 0 {
                    layout.push(Residual::ExecWindow(Rc::new(SetTop::new(call + returned, &[]))));
                }
            }
            layout.push(Residual::Jump(after));
            vm.blocks[block.0].instructions.extend(layout);
        })))
    }

    /// The caller's code after the inlined call `continuation` continues, for a return in the
    /// callee's code, in `ctx`, of RETURN A B: compiled from the caller's context before the call,
    /// less what the callee's code may have done to it, with the results' types. See Note [Inlined
    /// calls].
    fn inline_return(&mut self, owner: &mut Owner, ctx: &Context, continuation: &Continuation, a: usize, b: usize) -> BlockId {
        if continuation.sealed.get().is_none() {
            continuation.sealed.set(Some(seal_budget()));
        }
        let (known, effects) = self.returned_context(owner, ctx, continuation, a, b);
        let callee = self.proto;
        #[cfg(feature = "tracing")]
        let (_callee, _known) = (self.traced_line(owner), known.tostring(owner));
        self.set_current(continuation.proto as LProto<'_, '_>);
        self.join_effects(owner, effects);
        let after = continuation.rest.block(self, owner, Rc::new(known));
        #[cfg(feature = "tracing")]
        crate::tracing::instant("spec", "inline_return", &[
            ("line", self.traced_line(owner).into()),
            ("callee", _callee.into()),
            ("after", continuation.rest.pc().into()),
            ("block", after.0.into()),
            ("context", _known.as_str().into()),
        ]);
        self.set_current(callee);
        after
    }

    /// The caller's context after the inlined call `continuation`, for a return in the callee's
    /// code, in `ctx`, of RETURN A B, and what the callee's code may have done to the caller's: the
    /// caller's context before the call, less that, with the results' types. See Note [Inlined
    /// calls].
    fn returned_context(&mut self, owner: &mut Owner, ctx: &Context, continuation: &Continuation, a: usize, b: usize) -> (Context, Effects) {
        let effects = ctx.inline.last().expect("an inlined call's frame").effects;
        let caller = &continuation.caller;
        let mut known = caller.clone();
        // Its frames as the callee's code made them. See Note [Inlined frames].
        for (frame, now) in known.inline.iter_mut().zip(&ctx.inline) {
            frame.made = now.made;
        }
        // The hash keys the callee leaves, in the witnesses it shared: the caller's own it kept
        // are the caller's again, and any other, of the callee's frame or put in place of one of
        // the caller's, is free. See Note [Inlined calls].
        // A parameter still holding the table it was passed has its hash keys the caller's slot's.
        let frame = ctx.inline.last().expect("an inlined call's frame");
        let passed = |slot: usize| frame.owner(ctx, slot);
        let mut gained: Vec<(usize, HashRef)> = Vec::new();
        let single_use = self.single_use.clone();
        known.hkeys = ctx.hkeys.iter().enumerate().map(|(i, hkey)| match caller.hkeys.get(i) {
            // Its field's type as the callee left it: a store through another register holding
            // the table may have changed it, moving the witness to the table's new epoch.
            Some(mine) if !hkey.orphan() && hkey.idx == OUTER && !mine.orphan() => HashKey { known_type: hkey.known_type.clone(), origins: hkey.origins.clone(), ..mine.clone() },
            _ if !hkey.orphan() && hkey.place == Place::Register && let Some(owner) = passed(hkey.idx) => {
                let mut theirs = hkey.clone();
                theirs.idx = owner;
                theirs.clear_checks();
                gained.push((owner, HashRef(i as u8)));
                theirs
            },
            _ => {
                let mut free = hkey.clone();
                // A hash key of the callee's own slot ends with its frame. See Note [Single-use
                // hash keys].
                if !hkey.orphan() && hkey.idx != OUTER {
                    single_use.forgotten(owner, &mut free, "inline return");
                }
                free.known_type = None;
                free.clear_checks();
                free
            },
        }).collect::<Vec<_>>().into();
        // A callee's version knowing fewer hash keys than the caller had (Note [Version
        // compatibility]) leaves fewer: the caller's past them are free, as the callee may have
        // put its own there.
        for i in known.hkeys.len()..caller.hkeys.len() {
            let mut free = caller.hkeys[i].clone();
            free.known_type = None;
            free.clear_checks();
            Rc::make_mut(&mut known.hkeys).push(free);
        }
        // A shape keeps the caller's hash keys that came back as they were, and gains its slot's.
        let unchanged = |href: &HashRef| {
            let (mine, back) = (caller.hkeys.get(href.0 as usize), known.hkeys.get(href.0 as usize));
            mine.zip(back).is_some_and(|(mine, back)| !back.orphan() && mine.idx == back.idx && mine.key == back.key && mine.place == back.place && mine.chain == back.chain)
        };
        for slot in 0..known.types.len() {
            let CType::Shape(of, hrefs) = &known.types[slot] else { continue };
            let mut kept: SmallVec<[HashRef; 4]> = hrefs.iter().filter(|href| unchanged(href)).cloned().collect();
            for &(owner, href) in &gained {
                if owner == slot && !kept.contains(&href) {
                    kept.push(href);
                }
            }
            known.types[slot] = if kept.is_empty() { CType::Type(*of) } else { CType::Shape(*of, kept) };
        }
        // A chain of the caller's whose hash keys didn't all come back goes.
        known.fix_shaped_chains();
        // The fields of the closure called that are sealed cells stay so. See Note [Upvalue paths].
        let fields: Vec<[Label; 1]> = (0..unsafe { (*self.proto).upval_count }).map(|n| [Label::Upvalue(n)]).collect();
        let values = &known.values;
        let sealed: Vec<[Label; 1]> = continuation.closure.iter()
            .flat_map(|&closure| fields.iter().filter(move |path| values.sealed_field(Loc { root: closure, path: &path[..] })).copied())
            .collect();
        effects.apply(owner, &mut known, &continuation.captured, &self.single_use);
        // See Note [Upvalue paths].
        let (call, c) = (continuation.a as usize, continuation.c as usize);
        let returned = (b != 0).then(|| b - 1);
        let count = if c == 0 { returned.unwrap_or(0) } else { c - 1 };
        // A field open onto a slot stays open: what it holds is the slot's. Any other holds what the
        // callee's upvalue does, until a write to a slot a cell may be open onto. See Note [Value
        // classes].
        let map: Vec<(Loc, Loc)> = continuation.closure.into_iter()
            .flat_map(|closure| fields.iter().enumerate().map(move |(n, path)| (Loc { root: closure, path }, Loc::root(Root::Upvalue(n as u8)))))
            .filter(|&(field, _)| !known.values.open_field(field))
            .chain((0..count.min(returned.unwrap_or(0))).map(|i| (Loc::root(Root::Slot((call + i) as u16)), Loc::root(Root::Slot((a + i) as u16)))))
            // A callee's globals are its caller's. See Note [Field facts].
            .chain(ctx.values.roots().filter(|root| matches!(root, Root::Global(_))).map(|root| (Loc::root(root), Loc::root(root))))
            // So are the slots below it it named, but the call's own, which its results overwrite.
            // See Note [Inlined calls].
            .chain(ctx.values.roots().filter_map(|root| {
                let Root::Outer(below) = root else { return None };
                let caller = match (below as usize).checked_sub(call + 1) {
                    Some(further) => Root::Outer(further as u16),
                    None if (below as usize) < 2 => return None,
                    None => Root::Slot((call + 1 - below as usize) as u16),
                };
                Some((Loc::root(caller), Loc::root(root)))
            }))
            .collect();
        known.values.overlay(&ctx.closing(0), &map);
        for path in &sealed {
            known.values.seal_field(Loc { root: continuation.closure.expect("a closure"), path });
        }
        // What it learned of the values it was passed, the caller's places holding them learn:
        // the same values, of which the caller knows the rest. See Note [Inlined calls].
        for &(n, root) in &continuation.args {
            for fact in ctx.values.facts(Loc::root(Root::Arg(n))) {
                known.values.learn(Loc::root(root), fact.clone());
            }
        }
        let slots = known.types.len();
        for i in (0..count).filter(|i| call + i < slots) {
            known.types[call + i] = match returned {
                Some(returned) if i < returned => match ctx.slot(a + i) {
                    CType::Shape(of, _) => CType::Type(of),
                    ctype => ctype,
                },
                Some(_) => CType::Type(LType::Nil),
                None => CType::Unknown,
            };
        }
        known.top = if c == 0 { returned.map(|returned| call + returned) } else { None };
        // A parameter the callee's code never wrote holds what it was passed still: its slot past
        // the results holds the caller's value. See Note [Inlined calls].
        for &(n, root) in &continuation.args {
            let slot = call + 1 + n as usize;
            if slot >= call + count && slot < slots && ctx.values.members(Loc::root(Root::Arg(n))).contains(&Root::Slot(n as u16)) {
                known.values.assign(Root::Slot(slot as u16), Loc::root(root));
                known.types[slot] = match ctx.slot(n as usize) {
                    CType::Shape(of, _) => CType::Type(of),
                    ctype => ctype,
                };
            }
        }
        known.values.settle();
        (known, effects)
    }

    /// The thunk a call to R(A) of the context `calling`, continuing at
    /// `after` (as `After::block`), ends its block in, or, not `appends`, a guard's failure is: run,
    /// it lays out a call for the function in R(A), guarding its identity and
    /// chaining a thunk for the next onto the guard's failure, while its chain
    /// guards fewer than `MAX_VERSIONS` (`identities`); past that, or for what
    /// isn't a function, a generic call. With a `continuation`, the context
    /// before the call less the callee's frame, the caller's captured slots
    /// below it, and the pc after it, a Lua function's call continues at a thunk
    /// specializing it to the return. See Notes [Call sites], [Call
    /// continuations] and [Call effects].
    /// Whether the call thunk of R(A) with B at `pc` in the context `calling`, of `value`, inlines
    /// its callee from the first, as `make_call_thunk` decides: with a continuation, past fewer
    /// than `MAX_VERSIONS` identity guards (`identities`). See Note [Inlined calls].
    fn inlines_first(&self, owner: &Owner, calling: &Context, value: LBoxed<'_, '_>, pc: SubPc, a: usize, b: usize, continues: bool, identities: usize) -> bool {
        let LValue::LClosure(lclos) = value.unbox() else { return false };
        if !continues || !(matches!(calling.types[a], CType::LuaFunction(_)) || identities < MAX_VERSIONS) {
            return false;
        }
        let proto = lclos.ro(owner).prototype;
        if !inlines(calling, unsafe { &*self.proto }, unsafe { &*proto }, a) {
            return false;
        }
        let mut known = Self::inline_frame(calling, proto as LProto<'static, 'static>, Location(BlockId(0), 0), self.proto as LProto<'static, 'static>, a, b);
        known.inline = Vec::new();
        let decided = self.inlined.get(&(self.proto, pc, proto)).is_some_and(|decided| decided.iter().any(|decided| decided.accepts(&known)))
            && !self.gave_up(self.proto, pc, proto);
        decided || makes_iterator(unsafe { &*self.proto }, pc.0, a)
    }

    /// A call thunk's call, from code in `calling` at `pc`, laid out in `block`: the frames of the
    /// inlined calls it is in made first, the block it goes on in, and the contexts at the call,
    /// before it (`continuation`'s) and after it (`after`'s) knowing them made. See Note [Inlined
    /// frames].
    fn calls_from(&mut self, block: BlockId, pc: SubPc, calling: &Rc<Context>, continuation: &Option<(Rc<Context>, Rc<[usize]>, Rest)>, after: &After) -> (BlockId, Rc<Context>, Option<(Rc<Context>, Rc<[usize]>, Rest)>, After) {
        if calling.inline.iter().all(|frame| frame.made == Made::Yes) {
            return (block, calling.clone(), continuation.clone(), after.clone());
        }
        let (block, made) = self.make_frames(block, pc.0, calling);
        let remade = |ctx: &Rc<Context>| {
            let mut ctx = (**ctx).clone();
            for (frame, made) in ctx.inline.iter_mut().zip(&made.inline) {
                frame.made = made.made;
            }
            Rc::new(ctx)
        };
        let continuation = continuation.as_ref().map(|(before, captured, rest)| (remade(before), captured.clone(), rest.clone()));
        let after = match after {
            After::Version(next, ctx) => After::Version(*next, remade(ctx)),
            After::Block(_) => unreachable!("a call whose frames weren't made continuing at a block"),
        };
        (block, made, continuation, after)
    }

    fn make_call_thunk(&self, block_id: BlockId, mut calling: Rc<Context>, pc: SubPc, a: usize, b: usize, c: usize, after: After, continuation: Option<(Rc<Context>, Rc<[usize]>, Rest)>, identities: usize, appends: bool) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut calling);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let block = vm.reopen(block_id, thunk_pc, vm.blocks[block_id.0].pc, appends);
            // Any call but one inlined observes the frames of the inlined calls it is in, made
            // here. See Note [Inlined frames].
            let inlined = vm.inlines_first(owner, &calling, state.vals[state.base + a], pc, a, b, continuation.is_some(), identities);
            let (block, calling, continuation, after) = match inlined {
                true => (block, calling.clone(), continuation.clone(), after.clone()),
                false => vm.calls_from(block, pc, &calling, &continuation, &after),
            };
            let mut block = block;
            let (a16, b16, c16) = (a as u16, b as u16, c as u16);
            let next = |vm: &Specializer, block: BlockId| Residual::Thunk(vm.make_call_thunk(block, calling.clone(), pc, a, b, c, after.clone(), continuation.clone(), identities + 1, false));
            let mut layout = vec![];
            match state.vals[state.base + a].unbox() {
                LValue::LClosure(lclos) if matches!(calling.types[a], CType::LuaFunction(_)) || identities < MAX_VERSIONS => {
                    let proto = lclos.ro(owner).prototype;
                    if !matches!(calling.types[a], CType::LuaFunction(_)) {
                        layout.push(Residual::LuaGuard { idx: a, ptr: proto.cast() });
                        layout.push(next(vm, block));
                    }
                    // A call a continuation decided to inline in a context its callee's entry
                    // accepts this one's in inlines from the first, as does one making a generic
                    // for's iterator. See Note [Inlined calls].
                    if let Some((ctx, captured, rest)) = &continuation
                        && inlines(&calling, unsafe { &*vm.proto }, unsafe { &*proto }, a)
                    {
                        let callee = proto as LProto<'static, 'static>;
                        let call = Location(block, vm.blocks[block.0].instructions.len() + layout.len());
                        let entry = Self::inline_frame(&calling, callee, call, vm.proto as LProto<'static, 'static>, a, b);
                        let mut known = entry.clone();
                        known.inline = Vec::new();
                        let decided = vm.inlined.get(&(vm.proto, pc, proto)).is_some_and(|decided| decided.iter().any(|decided| decided.accepts(&known)))
                            && !vm.gave_up(vm.proto, pc, proto);
                        if decided || makes_iterator(unsafe { &*vm.proto }, pc.0, a) {
                            vm.blocks[block.0].instructions.extend(layout);
                            let mut continuation = vm.continuation(&calling, ctx, captured, rest, &after, a, c);
                            continuation.site = Some(Rc::new(InlineCall { block, off: call.1, pc, callee, calling: calling.clone(), b }));
                            let shift = vm.inline_call(owner, state, block, callee, a, b, entry, continuation);
                            vm.blocks[block.0].instructions.push(Residual::PatchableJump(shift));
                            return;
                        }
                    }
                    let (stack, vararg) = unsafe { ((*proto).max_stack, (*proto).is_vararg != 0) };
                    let entry = Rc::new(entry_context(&calling, unsafe { &*proto }, a, b));
                    let off = vm.blocks[block.0].instructions.len() + layout.len();
                    layout.push(Residual::LuaCall { entry: CallEntry::Context(entry), a: a16, b: b16, c: c16, stack, vararg, callee: proto as LProto<'static, 'static> });
                    if let Some((ctx, captured, rest)) = &continuation {
                        // See Notes [Call continuations] and [Inlined calls].
                        let call = InlineCall { block, off, pc, callee: proto as LProto<'static, 'static>, calling: calling.clone(), b };
                        layout.push(Residual::Thunk(vm.make_continuation_thunk(block, ctx.clone(), captured.clone(), rest.clone(), a, c, after.clone(), Some(Rc::new(call)), 0, true)));
                        // Where its returns go on. See Note [Watched tables].
                        vm.continuation_sites.insert(Location(block, off + 1), ContinuationSite { ctx: { let mut ctx = ctx.clone(); settle(&mut ctx); ctx }, captured: captured.clone(), rest: rest.clone(), a, c, after: after.clone() });
                        vm.blocks[block.0].instructions.extend(layout);
                        return;
                    }
                    layout.push(Residual::Arrive { a: a16, c: c16 });
                    // See Note [Call effects].
                    vm.join_effects(owner, Effects::OPAQUE);
                },
                // An error raised in it continues after it. See Note [Errors].
                LValue::NClosure(nf) if nf.is_protected_call() && identities < MAX_VERSIONS => {
                    layout.push(Residual::NativeGuard { idx: a, ptr: nf.get_ptr() });
                    layout.push(next(vm, block));
                    let after = after.block(vm, owner);
                    layout.extend(Self::protected_call(a, b, c, after));
                    layout.push(Residual::Jump(after));
                    vm.blocks[block.0].instructions.extend(layout);
                    vm.join_effects(owner, Effects::OPAQUE);
                    return;
                },
                LValue::NClosure(nf) if identities < MAX_VERSIONS => {
                    layout.push(Residual::NativeGuard { idx: a, ptr: nf.get_ptr() });
                    layout.push(next(vm, block));
                    // Past the guard, a native with a generator is compiled by it, as an opcode is,
                    // and the code after the call is a version. See Note [Native generators].
                    if let (Some(generator), After::Version(..)) = (nf.generator(), &after) {
                        vm.blocks[block.0].instructions.extend(layout);
                        let compiled = vm.compile_one(owner, pc, calling.clone(), generator(nf, a, b, c), ResumeArg::Start, block);
                        if let Some((next, ctx, _, block)) = compiled {
                            let ctx = vm.jumping(owner, ctx, next);
                            let version = After::Version(next, ctx).block(vm, owner);
                            vm.blocks[block.0].instructions.push(Residual::Jump(version));
                        }
                        return;
                    }
                    // Past the guard the native is known: it runs as its window op if
                    // the call's arguments have the types the op assumes. See Note
                    // [Native windows].
                    let window = native_op(&calling, &nf, a, b, c)
                        .filter(|(end, op)| (a + 1..*end).all(|slot| op.args.accepts(&calling.slot(slot))));
                    // What the code after an effect-free call knows: its context before the
                    // call, but for the callee's frame, and a window op's result.
                    let mut known = continuation.as_ref().map(|(before, _, rest)| ((**before).clone(), rest.clone()));
                    if let Some((_, op)) = window {
                        layout.push(Residual::ExecWindow(op.window));
                        if c == 0 {
                            layout.push(Residual::ExecWindow(Rc::new(SetTop::new(a + 1, &[]))));
                        }
                        if let Some((known, _)) = &mut known {
                            known.types[a] = op.result;
                            known.top = (c == 0).then_some(a + 1);
                        }
                    } else {
                        layout.push(Residual::NativeCall { nf: nf.native(), a: a16, b: b16, c: c16 });
                        // A native may allocate (a table, a string).
                        layout.push(Residual::GC);
                        if let Some((known, _)) = &mut known {
                            known.top = None;
                        }
                        // See Note [Call effects].
                        if !nf.is_pure() {
                            vm.join_effects(owner, Effects::OPAQUE);
                            known = None;
                        }
                    }
                    // See Note [Library natives].
                    if let Some((known, rest)) = known {
                        let after = match rest {
                            Rest::Next(pc) => {
                                let known = vm.jumping(owner, Rc::new(known), pc);
                                After::Version(pc, known).block(vm, owner)
                            },
                            rest => rest.block(vm, owner, Rc::new(known)),
                        };
                        layout.push(Residual::Jump(after));
                        vm.blocks[block.0].instructions.extend(layout);
                        return;
                    }
                },
                _ => {
                    layout.push(Residual::Call { a: a16, b: b16, c: c16 });
                    layout.push(Residual::Arrive { a: a16, c: c16 });
                    // It may call a native, which may allocate.
                    layout.push(Residual::GC);
                    // See Note [Call effects].
                    vm.join_effects(owner, Effects::OPAQUE);
                },
            }
            layout.push(Residual::Jump(after.block(vm, owner)));
            vm.blocks[block.0].instructions.extend(layout);
        })))
    }

    /// What inlining the callee entered at its version `entry` would cost, as its first call ran it,
    /// returning from block `exit`: its code from `entry` that reaches `exit`, as far as it is
    /// compiled, or `None` if that code loops, or none of it from `entry` does. See Note [Inlined
    /// calls].
    fn inline_cost(&self, owner: &Owner, entry: BlockId, exit: BlockId, callee: LProto<'static, 'static>) -> Option<InlineCost> {
        type Blocks = std::collections::HashSet<BlockId, rustc_hash::FxBuildHasher>;
        // The blocks code goes on to within the callee's, its calls of other functions apart: all
        // of each block's code, as the call ran it, a rebuild's cut in it or not.
        let flow = |block: BlockId| -> SmallVec<[BlockId; 4]> {
            self.blocks[block.0].instructions.iter().flat_map(|res| -> SmallVec<[BlockId; 2]> {
                match res {
                    Residual::Jump(target) | Residual::PatchableJump(target) => smallvec::smallvec![*target],
                    Residual::Branch { hot, cold } => smallvec::smallvec![*hot, *cold],
                    Residual::Select(targets) => targets.iter().map(|(_, target)| *target).collect(),
                    _ => SmallVec::new(),
                }
            }).collect()
        };
        let mut reached = Blocks::default();
        // Each reached block's predecessors among them.
        let mut from: HashMap<BlockId, SmallVec<[BlockId; 2]>, rustc_hash::FxBuildHasher> = HashMap::default();
        let mut work = vec![entry];
        while let Some(block) = work.pop() {
            if reached.insert(block) {
                for target in flow(block) {
                    from.entry(target).or_default().push(block);
                    work.push(target);
                }
            }
        }
        // Those that reach the exit the call took, back from it.
        let mut path = Blocks::default();
        let mut work: Vec<BlockId> = reached.contains(&exit).then_some(exit).into_iter().collect();
        while let Some(block) = work.pop() {
            if path.insert(block) {
                work.extend(from.get(&block).into_iter().flatten().copied());
            }
        }
        // A cycle among them is a loop.
        let mut done = Blocks::default();
        let mut active = Blocks::default();
        fn cycles(block: BlockId, path: &Blocks, flow: &dyn Fn(BlockId) -> SmallVec<[BlockId; 4]>, done: &mut Blocks, active: &mut Blocks) -> bool {
            if done.contains(&block) {
                return false;
            }
            if !active.insert(block) {
                return true;
            }
            let found = flow(block).into_iter().filter(|target| path.contains(target)).any(|target| cycles(target, path, flow, done, active));
            active.remove(&block);
            done.insert(block);
            found
        }
        // The decision, for the trace: what it measured, or why it didn't.
        #[cfg(feature = "tracing")]
        let traced = |why: &str, measured: Option<InlineCost>| crate::tracing::instant("spec", "inline_cost", &[
            ("line", self.traced_line(owner).into()),
            ("callee", (unsafe { (*callee).line_defined } as u64).into()),
            ("entry", entry.0.into()),
            ("blocks", path.len().into()),
            ("cost", measured.map_or(0, |m| m.cost).into()),
            ("reused", measured.map_or(0, |m| m.reused).into()),
            ("found", measured.map_or(0, |m| m.found).into()),
            ("inlines", u64::from(measured.is_some_and(InlineCost::inlines)).into()),
            ("why", why.into()),
        ]);
        // With none from the entry, what the call ran isn't compiled as it ran: not measured, it
        // doesn't inline.
        if !path.contains(&entry) {
            #[cfg(feature = "tracing")]
            traced("unmeasured", None);
            return None;
        }
        if cycles(entry, &path, &flow, &mut done, &mut active) {
            #[cfg(feature = "tracing")]
            traced("loops", None);
            return None;
        }
        let mut measured = InlineCost { cost: 0, reused: 0, found: 0 };
        // With `LUNACY_CREDIT_ALL_GUARDS`, to compare, every hash key's guard is credited, whatever
        // table it is of.
        static CREDITS_ALL: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LUNACY_CREDIT_ALL_GUARDS").is_some());
        // The path's blocks, each after every block of it that goes on to it: it has no cycle.
        fn ordered(block: BlockId, path: &Blocks, flow: &dyn Fn(BlockId) -> SmallVec<[BlockId; 4]>, seen: &mut Blocks, order: &mut Vec<BlockId>) {
            if seen.insert(block) {
                for target in flow(block).into_iter().filter(|target| path.contains(target)) {
                    ordered(target, path, flow, seen, order);
                }
                order.push(block);
            }
        }
        let mut order = Vec::new();
        ordered(entry, &path, &flow, &mut Blocks::default(), &mut order);
        order.reverse();
        // Which argument each slot holds as each block is entered, where every way in agrees: a
        // parameter's own at the entry, moved and overwritten as the residuals declare.
        let (slots, params) = unsafe { ((*callee).max_stack as usize, (*callee).param_count as usize) };
        let mut entered: HashMap<BlockId, Vec<Option<u8>>, rustc_hash::FxBuildHasher> = HashMap::default();
        entered.insert(entry, (0..slots).map(|slot| (slot < params).then_some(slot as u8)).collect());
        for &block in &order {
            let mut held = entered.remove(&block).unwrap_or_else(|| vec![None; slots]);
            let mut overwrite = |held: &mut Vec<Option<u8>>, slot: usize| if let Some(arg) = held.get_mut(slot) { *arg = None };
            // The slots the block loaded from upvalues, still holding what they loaded.
            let mut upvalued: SmallVec<[usize; 4]> = SmallVec::new();
            for res in &self.blocks[block.0].instructions {
                measured.cost += cost(res);
                match res {
                    Residual::Emit(op) => {
                        for (&slot, _) in op.operands().iter().zip(op.accesses()).filter(|(_, access)| access.writes()) {
                            upvalued.retain(|held| *held != slot);
                            overwrite(&mut held, slot);
                        }
                    }
                    Residual::ExecWindow(w) => {
                        // A hash key of a table the caller passed is one the caller's facts can
                        // stand for; any other's, the inlined code initializes as the callee's
                        // does.
                        match w.name() {
                            _ if *CREDITS_ALL => {}
                            "HrefInit" | "HrefInitIndex" if w.operands().first().is_some_and(|&table| held.get(table).copied().flatten().is_some()) => measured.reused += 1,
                            "HrefInit" | "HrefInitIndex" | "HrefInitAt" => measured.found += 1,
                            _ => {}
                        }
                        let loads = matches!(w.name(), "GetUpval" | "HeldUpval" | "NativeUpval");
                        let moved = (w.name() == "Move").then(|| held.get(w.operands()[0]).copied().flatten()).flatten();
                        for (&slot, _) in w.operands().iter().zip(w.accesses()).filter(|(_, access)| access.writes()) {
                            upvalued.retain(|held| *held != slot);
                            if loads {
                                upvalued.push(slot);
                            }
                            overwrite(&mut held, slot);
                            if let Some(arg) = moved && slot < held.len() {
                                held[slot] = Some(arg);
                            }
                        }
                    }
                    Residual::Exec(exec) => {
                        if exec.name == "href_init_miss" {
                            measured.found += 1;
                        }
                        match &exec.writes {
                            Some(written) => written.iter().for_each(|&slot| overwrite(&mut held, slot)),
                            None => held.iter_mut().for_each(|arg| *arg = None),
                        }
                    }
                    Residual::LuaCall { a, .. } | Residual::Call { a, .. } | Residual::NativeCall { a, .. } | Residual::Arrive { a, .. } | Residual::Arrived { a, .. } => {
                        (*a as usize..slots).for_each(|slot| overwrite(&mut held, slot));
                    }
                    Residual::Enter(_) | Residual::Leave(_) | Residual::Inline { .. } | Residual::Uninline { .. } | Residual::TailCall { .. } => {
                        held.iter_mut().for_each(|arg| *arg = None);
                    }
                    Residual::Guard { idx, .. } | Residual::NativeGuard { idx, .. } | Residual::LuaGuard { idx, .. } if upvalued.contains(idx) => measured.reused += 1,
                    Residual::GuardWitness { .. } | Residual::HashGuard { .. } if *CREDITS_ALL => measured.reused += 1,
                    _ => {}
                }
            }
            for target in flow(block).into_iter().filter(|target| path.contains(target)) {
                match entered.get_mut(&target) {
                    Some(theirs) => theirs.iter_mut().zip(&held).for_each(|(theirs, mine)| if theirs != mine { *theirs = None }),
                    None => { entered.insert(target, held.clone()); }
                }
            }
        }
        #[cfg(feature = "tracing")]
        traced("measured", Some(measured));
        let _ = (owner, callee);
        Some(measured)
    }

    /// The entry context of the inlined call `call` of R(A) with B in `calling`, of `callee`, by
    /// the function `proto`. See Note [Inlined calls].
    fn inline_frame(calling: &Context, callee: LProto<'static, 'static>, call: Location, proto: LProto<'static, 'static>, a: usize, b: usize) -> Context {
        // A table parameter's hash keys are its caller's slot's. See Note [Inlined calls].
        let params = unsafe { (*callee).param_count } as usize;
        let passed = (0..params).filter_map(|param| match calling.slot(a + 1 + param) {
            CType::Shape(_, hrefs) => hrefs.first().map(|href| calling.hkeys[href.0 as usize].idx).filter(|&owner| owner < a)
                .map(|owner| (param as u16, owner as u16)),
            _ => None,
        }).collect();
        let frame = InlineFrame {
            call, proto, a: a as u16, effects: Effects::NONE, passed, made: Made::Base,
            b: b as u16, params: unsafe { (*callee).param_count }, stack: unsafe { (*callee).max_stack }, continuation: std::ptr::null(),
        };
        inline_entry(calling, unsafe { &*callee }, a, b, frame)
    }

    /// The code after the inlined call of R(A) with C in `calling`, by the running function: the
    /// context before the call `caller`, less the callee's frame (`captured` its slots below the call
    /// its closures captured), continuing as `rest`. See Note [Inlined calls].
    fn continuation(&self, calling: &Context, caller: &Context, captured: &Rc<[usize]>, rest: &Rest, after: &After, a: usize, c: usize) -> Continuation {
        Continuation {
            proto: self.proto as LProto<'static, 'static>,
            caller: caller.clone(),
            captured: captured.clone(),
            a: a as u16,
            c: c as u16,
            // A place below the call holding the callee's closure. See Note [Upvalue paths].
            closure: calling.values.members(Loc::root(Root::Slot(a as u16))).into_iter().find(|root| !matches!(root, Root::Slot(slot) if *slot as usize >= a)),
            // What the callee learns of its arguments' values. See Note [Inlined calls].
            args: (a + 1..calling.types.len()).flat_map(|arg| {
                calling.values.members(Loc::root(Root::Slot(arg as u16))).into_iter()
                    .filter(|root| !matches!(root, Root::Slot(slot) if *slot as usize >= a))
                    .map(move |root| ((arg - a - 1) as u8, root))
            }).collect(),
            rest: rest.clone(),
            after: after.clone(),
            sealed: Rc::new(Cell::new(None)),
            site: None,
        }
    }

    /// Whether `ctx` is the code of a sealed inlined call past its budget, which leaves for its
    /// callee's own version. With `LUNACY_GIVE_UP_INLINE` set, to compare, the call is given up
    /// there instead, and its code goes on compiling inline, no longer sealed. See Note [Sealed
    /// inlined calls].
    fn leaves(&mut self, ctx: &Context) -> bool {
        static INLINE: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LUNACY_GIVE_UP_INLINE").is_some());
        if !sealed(ctx) {
            return false;
        }
        if !*INLINE {
            return true;
        }
        // SAFETY: an inlined call's continuation lives as long as the code.
        let continuation = unsafe { &*ctx.inline.last().expect("a sealed inlined call's frame").continuation };
        self.give_up_inlining(continuation);
        continuation.sealed.set(Some(isize::MAX));
        false
    }

    /// Whether the call at `pc` of `caller`, of `callee`, was given up inlining. See Note [Sealed
    /// inlined calls].
    fn gave_up(&self, caller: LProto<'src, 'intern>, pc: SubPc, callee: LProto<'src, 'intern>) -> bool {
        self.uninlined.contains(&callee) || self.uninlined_sites.contains(&(caller, pc, callee))
    }

    /// Call `continuation`'s callee from now on, wherever it is inlined: each of its calls' sites'
    /// jump into the inlined code a call thunk again, exiting its JIT code to it, and the callee
    /// never inlined again: with `LUNACY_GIVE_UP_SITE`, only its own call, never inlined there again.
    /// Unless `LUNACY_NO_GIVE_UP` is set, to compare. See Note [Sealed inlined calls].
    fn give_up_inlining(&mut self, continuation: &Continuation) {
        static GIVES_UP: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LUNACY_NO_GIVE_UP").is_none());
        static SITE_ONLY: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LUNACY_GIVE_UP_SITE").is_some());
        let Some(site) = continuation.site.clone().filter(|_| *GIVES_UP) else { return };
        let callee = site.callee as LProto<'_, '_>;
        if *SITE_ONLY {
            self.uninlined_sites.insert((continuation.proto as LProto<'_, '_>, site.pc, callee));
            self.give_up_site(continuation);
            return;
        }
        if !self.uninlined.insert(callee) {
            return;
        }
        // Its code grew past what inlining it pays for here, so it may at its other calls too.
        let calls: Vec<Rc<Continuation>> = self.continuations.iter()
            .filter(|other| other.site.as_ref().is_some_and(|site| site.callee as LProto<'_, '_> == callee))
            .cloned()
            .collect();
        for call in calls {
            self.give_up_site(&call);
        }
    }

    /// Call `continuation`'s inlined call from now on: its site's jump into the inlined code a call
    /// thunk again, exiting its JIT code to it. See Note [Sealed inlined calls].
    fn give_up_site(&mut self, continuation: &Continuation) {
        let Some(site) = continuation.site.clone() else { return };
        let Some(&Residual::PatchableJump(inlined)) = self.blocks[site.block.0].instructions.get(site.off) else { return };
        // The inlined code, which the site replaced no longer reaches, trimmed as a rebuild's
        // replaced code is, unless `LUNACY_NO_GIVE_UP_TRIM` is set, to compare. See Note
        // [Contraction].
        static TRIMS: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("LUNACY_NO_GIVE_UP_TRIM").is_none());
        if *TRIMS {
            self.trimming.push(vec![inlined]);
        }
        let before = (Rc::new(continuation.caller.clone()), continuation.captured.clone(), continuation.rest.clone());
        let thunk = self.make_call_thunk(site.block, site.calling.clone(), site.pc, continuation.a as usize, site.b, continuation.c as usize, continuation.after.clone(), Some(before), 0, true);
        self.blocks[site.block.0].instructions[site.off] = Residual::Thunk(thunk);
        #[cfg(feature = "jit")]
        self.unlink_thunk(site.block, site.off);
        #[cfg(feature = "tracing")]
        crate::tracing::instant("spec", "uninlined", &[
            ("block", site.block.0.into()),
            ("off", site.off.into()),
            ("pc", site.pc.0.into()),
            ("callee", (unsafe { (*site.callee).line_defined } as u64).into()),
        ]);
    }

    /// The block a sealed inlined call's code in `ctx` goes on in at `pc`: its frame made a call's
    /// of its callee's own version at `pc`, which returns to the code after the call. See Note
    /// [Sealed inlined calls].
    fn uninline(&mut self, owner: &mut Owner, pc: Pc, ctx: &Rc<Context>) -> BlockId {
        let frame = ctx.inline.last().expect("a sealed inlined call's frame").clone();
        // SAFETY: an inlined call's continuation lives as long as the code.
        let continuation = unsafe { &*frame.continuation };
        self.give_up_inlining(continuation);
        let (entry, witnesses) = self.destination(owner, pc, ctx);
        // The block is the caller's. Only its first residual runs in the callee's frame, and that
        // one doesn't use the running function.
        let Rest::Next(next) = continuation.rest else { unreachable!("a sealed call continuing in its instruction") };
        let block = self.new_block(next - 1);
        self.blocks[block.0].proto = continuation.proto as usize;
        // A frame only entered is made first, with the frames it is in.
        let entered: usize = ctx.inline.iter().filter(|frame| frame.made != Made::Yes).map(InlineFrame::by).sum();
        if entered > 0 {
            self.blocks[block.0].instructions.push(Residual::Leave(entered as u16));
            for frame in ctx.inline.iter().filter(|frame| frame.made != Made::Yes) {
                self.blocks[block.0].instructions.push(frame.push());
            }
        }
        self.blocks[block.0].instructions.push(Residual::Uninline { entry, a: frame.a, witnesses });
        // The code after the call, as after any call. The frames it is in are made by then.
        let made = |ctx: &Context| {
            let mut ctx = ctx.clone();
            ctx.inline.iter_mut().for_each(|frame| frame.made = Made::Yes);
            Rc::new(ctx)
        };
        let caller = made(&continuation.caller);
        let after = match &continuation.after {
            After::Version(next, ctx) => After::Version(*next, made(ctx)),
            After::Block(_) => unreachable!("a sealed call continuing at a block"),
        };
        let (captured, rest, a, c) = (continuation.captured.clone(), continuation.rest.clone(), continuation.a as usize, continuation.c as usize);
        let off = self.blocks[block.0].instructions.len();
        let thunk = self.make_continuation_thunk(block, caller.clone(), captured.clone(), rest.clone(), a, c, after.clone(), None, 0, true);
        self.blocks[block.0].instructions.push(Residual::Thunk(thunk));
        let mut caller = caller;
        settle(&mut caller);
        self.continuation_sites.insert(Location(block, off), ContinuationSite { ctx: caller, captured, rest, a, c, after });
        block
    }

    /// The callee's own version a sealed inlined call's code in `ctx` goes on in at `pc`, and where
    /// each witness of the inlined code's moves to in its region: one of its own versions there
    /// whose hash keys the code knows, if one accepts what it knows of them, else a new version
    /// knowing no hash keys. See Note [Sealed inlined calls].
    fn destination(&mut self, owner: &mut Owner, pc: Pc, ctx: &Context) -> (BlockId, Rc<[(u8, u8)]>) {
        let own = standalone(ctx, unsafe { (*self.proto).upval_count });
        let subpc = SubPc::new(pc);
        let candidates: Vec<(Rc<Context>, BlockId)> = self.versions.get(&self.proto).unwrap().iter()
            .filter(|((epc, ectx), block)| *epc == subpc && ectx.inline.is_empty() && ectx.promoted == own.promoted && !self.unreachable.contains(block))
            .map(|((_, ectx), block)| (ectx.clone(), *block))
            .collect();
        let best = candidates.iter()
            .filter_map(|(ectx, block)| {
                let map = matched(&ectx.hkeys, &ctx.hkeys)?;
                let mine = renumbered(&own, &ctx.hkeys, &map, ectx.hkeys.len());
                ectx.accepts(&mine).then(|| (ectx.distance(&mine), *block, map))
            })
            .min_by_key(|(distance, block, _)| (*distance, block.0));
        let reused = best.is_some();
        let (block, map) = match best {
            Some((_, block, map)) => {
                self.found(block);
                (block, map)
            }
            None => (self.version(owner, pc, Rc::new(renumbered(&own, &ctx.hkeys, &[], 0))), Vec::new()),
        };
        #[cfg(feature = "tracing")]
        crate::tracing::instant("spec", "destination", &[
            ("line", self.traced_line(owner).into()),
            ("pc", pc.into()),
            ("reused", u64::from(reused).into()),
            ("block", block.0.into()),
            ("moved", map.len().into()),
            ("map", map.iter().map(|(from, to)| format!("{from}->{to}")).collect::<Vec<_>>().join(" ").as_str().into()),
            ("versions", candidates.len().into()),
        ]);
        let _ = reused;
        (block, map.into())
    }

    /// The block an inlined call of R(A) with B, of `callee`, made in `block`, moves to the
    /// callee's frame in, then goes on to its version for `entry`, its returns continuing
    /// `continuation`. See Note [Inlined calls].
    fn inline_call(&mut self, owner: &mut Owner, state: &mut RunState<'_, '_>, block: BlockId, callee: LProto<'static, 'static>, a: usize, b: usize, mut entry: Context, continuation: Continuation) -> BlockId {
        entry.values.settle();
        // The outermost function's frame holds the callee's.
        let outermost = entry.inline.first().expect("an inlined call's frame").proto;
        if unsafe { (*outermost).frame_size.grow(inline_offset(&entry) + (*callee).max_stack as usize) } {
            state.fit_frames(owner);
            #[cfg(feature = "jit")]
            self.jctx.frame_grew(outermost as usize, unsafe { (*outermost).frame_size.get() });
        }
        #[cfg(feature = "tracing")]
        let (_line, _entry, _after, _site) = (self.traced_line(owner), entry.tostring(owner), continuation.rest.pc(), entry.inline.last().expect("an inlined call's frame").site());
        let continuation = Rc::new(continuation);
        let pointer = Rc::as_ptr(&continuation);
        self.continuations.push(continuation);
        let caller = self.proto;
        self.set_current(callee as LProto<'_, '_>);
        self.versions.entry(self.proto).or_insert_with(|| HashMap::default());
        // Its code from the call's block, its frame entered, and made already if it was passed a
        // variable number of arguments. See Note [Inlined frames].
        let shift = self.new_block(self.blocks[block.0].pc);
        let mut entry = entry;
        let frame = entry.inline.last_mut().expect("an inlined call's frame");
        frame.continuation = pointer;
        #[cfg(feature = "tracing")]
        crate::tracing::instant("spec", "frame_entered", &[("site", frame.site().as_str().into())]);
        if frame.b == 0 {
            frame.made = Made::Yes;
            #[cfg(feature = "tracing")]
            crate::tracing::instant("spec", "frame_made", &[("site", frame.site().as_str().into())]);
            self.blocks[shift.0].instructions.push(Residual::Inline { a: frame.a, b: 0, stack: frame.stack, continuation: frame.continuation });
        } else {
            self.blocks[shift.0].instructions.push(Residual::Enter(frame.by() as u16));
            for slot in frame.b as usize - 1..frame.stack as usize {
                self.blocks[shift.0].instructions.push(Residual::ExecWindow(Rc::new(crate::generators::LoadNil::new(&[slot]))));
            }
        }
        self.compile(owner, 0, Rc::new(entry), shift);
        self.set_current(caller);
        #[cfg(feature = "tracing")]
        crate::tracing::instant("spec", "inline", &[
            ("site", _site.as_str().into()),
            ("line", _line.into()),
            ("callee", (unsafe { (*callee).line_defined } as u64).into()),
            ("after", _after.into()),
            ("call_block", block.0.into()),
            ("shift", shift.0.into()),
            ("entry", shift.0.into()),
            ("context", _entry.as_str().into()),
        ]);
        shift
    }

    /// The thunk a Lua function's call continues at, in `block_id`, or, not
    /// `appends`, a continuation guard's failure is: run, just after a return,
    /// it lays out a guard on that return, chaining a thunk for the next onto
    /// its failure, and on its success the call's results, of the count the
    /// return gives, and a version of the code after the call at `pc` knowing
    /// their types and the callee's effects, from `ctx`, the context before the
    /// call less the callee's frame (`captured` its slots below the call's that
    /// its closures captured); while its chain guards fewer than `MAX_VERSIONS`
    /// (`identities`). Past that, or for a return that doesn't know what it
    /// returns, the results, and `after` (as `After::block`). See Notes [Call continuations] and
    /// [Call effects].
    fn make_continuation_thunk(&self, block_id: BlockId, mut ctx: Rc<Context>, captured: Rc<[usize]>, rest: Rest, a: usize, c: usize, after: After, inline: Option<Rc<InlineCall>>, identities: usize, appends: bool) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            // The call it continues, laid out just before it, inlined from now on: this return,
            // from its frame, continues as any other. See Note [Inlined calls].
            #[cfg(feature = "tracing")]
            if let Some(call) = &inline {
                let refused = if vm.compiled(call.block) {
                    Some("compiled")
                } else if !matches!(vm.blocks[call.block.0].instructions.get(call.off), Some(Residual::LuaCall { .. })) {
                    Some("relaid")
                } else if !inlines(&call.calling, unsafe { &*vm.proto }, unsafe { &*call.callee }, a) {
                    Some("policy")
                } else {
                    None
                };
                if let Some(reason) = refused {
                    crate::tracing::instant("spec", "inline_refused", &[
                        ("line", vm.traced_line(owner).into()),
                        ("callee", (unsafe { (*call.callee).line_defined } as u64).into()),
                        ("call_block", call.block.0.into()),
                        ("reason", reason.into()),
                    ]);
                }
            }
            if let Some(call) = &inline
                && !vm.compiled(call.block)
                && let Some(&Residual::LuaCall { entry: CallEntry::Block(entry), .. }) = vm.blocks[call.block.0].instructions.get(call.off)
                && inlines(&call.calling, unsafe { &*vm.proto }, unsafe { &*call.callee }, a)
                && !vm.gave_up(vm.proto, call.pc, call.callee as LProto<'_, '_>)
                && state.returned & !0xffff_ffff == crate::vm::RETURNED
                && vm.inline_cost(owner, entry, Location::unpack(crate::vm::PackedLocation::from_bits(state.returned_at as usize)).0, call.callee).is_some_and(InlineCost::inlines)
            {
                let entry = Self::inline_frame(&call.calling, call.callee, Location(call.block, call.off), vm.proto as LProto<'static, 'static>, a, call.b);
                let mut decided = entry.clone();
                decided.inline = Vec::new();
                vm.inlined.entry((vm.proto, call.pc, call.callee as LProto<'_, '_>)).or_default().push(decided);
                let mut continuation = vm.continuation(&call.calling, &ctx, &captured, &rest, &after, a, c);
                continuation.site = Some(call.clone());
                let shift = vm.inline_call(owner, state, call.block, call.callee, a, call.b, entry, continuation);
                vm.blocks[call.block.0].instructions[call.off] = Residual::PatchableJump(shift);
            }
            let block = vm.reopen(block_id, thunk_pc, vm.blocks[block_id.0].pc, appends);
            let (a16, c16) = (a as u16, c as u16);
            let returned = state.returned;
            let results = (returned & !0xffff_ffff == crate::vm::RETURNED && identities < MAX_VERSIONS)
                .then(|| vm.returns.get((returned & UNKNOWN_RETURN as u64) as usize).cloned())
                .flatten();
            let mut layout = vec![];
            match results {
                Some(results) => {
                    // What the callee did, which the caller's code after the call does
                    // too. See Note [Call effects].
                    let effects = Effects(((returned & 0xffff_ffff) >> crate::vm::EFFECTS_SHIFT) as u16);
                    vm.join_effects(owner, effects);
                    let mut known = (*ctx).clone();
                    effects.apply(owner, &mut known, &captured, &vm.single_use);
                    let count = if c == 0 { results.len() } else { c - 1 };
                    let slots = known.types.len();
                    for i in (0..count).filter(|i| a + i < slots) {
                        known.types[a + i] = results.get(i).cloned().unwrap_or(CType::Type(LType::Nil));
                    }
                    if c == 0 {
                        known.top = Some(a + results.len());
                    }
                    // Not `jumping`: the code after the call is reached by falling through,
                    // and the results are usually in temporaries it reads.
                    let version = rest.block(vm, owner, Rc::new(known));
                    layout.push(Residual::ReturnedFrom(returned));
                    layout.push(Residual::Thunk(vm.make_continuation_thunk(block, ctx.clone(), captured.clone(), rest.clone(), a, c, after.clone(), None, identities + 1, false)));
                    layout.push(Residual::Arrived { a: a16, c: c16, returned: results.len() as u16 });
                    layout.push(Residual::Jump(version));
                },
                None => {
                    layout.push(Residual::Arrive { a: a16, c: c16 });
                    layout.push(Residual::Jump(after.block(vm, owner)));
                    // See Note [Call effects].
                    vm.join_effects(owner, Effects::OPAQUE);
                },
            }
            vm.blocks[block.0].instructions.extend(layout);
        })))
    }

    /// The thunk a TAILCALL ends its block in, or, not `appends`, a guard's
    /// failure is: run, it lays out a tail call of the Lua function in R(A),
    /// guarding its identity and chaining a thunk for the next onto the guard's
    /// failure, while its chain guards fewer than `MAX_VERSIONS`
    /// (`identities`); a call of a native, guarded likewise, and a return of its
    /// results; past that, or for what isn't a function, a generic call and a
    /// return of its results. See Note [Tail calls].
    /// The layout of a protected call (`pcall`) in R(A) with B and C, an error
    /// raised in it continuing at `after`: its handler pushed, a call of R(A+1)
    /// with the rest of the arguments, and on its return the handler popped and
    /// true before its results. See Note [Errors].
    fn protected_call(a: usize, b: usize, c: usize, after: BlockId) -> Vec<Residual> {
        if b == 1 {
            return vec![Residual::Exec(ResidualExec::new("pcall_argument", Rc::new(|_owner, state| {
                state.raise(LBoxed::box_lvalue(LValue::OwnedString(crate::gc::Gc::string(b"bad argument #1 to 'pcall' (value expected)"))));
            })))];
        }
        // One fewer argument, and one fewer result, but for none (C = 1) or all
        // (C = 0) of them.
        let (callee_b, callee_c) = (b.saturating_sub(1), if c <= 1 { c } else { c - 1 });
        let c16 = c as u16;
        vec![
            Residual::Exec(ResidualExec::new("pcall", Rc::new(move |_owner, state| {
                // Frames JIT code called are the callstack's too. See Note [Frame ops].
                let handler = crate::vm::Handler { depth: state.callstack.len() + state.jit_depth, slot: state.base + a, c: c16, after };
                state.handlers.push(handler);
            }))),
            Residual::Call { a: a as u16 + 1, b: callee_b as u16, c: callee_c as u16 },
            Residual::Arrive { a: a as u16 + 1, c: callee_c as u16 },
            Residual::Exec(ResidualExec::new("pcall_return", Rc::new(move |_owner, state| {
                state.handlers.pop();
                state.vals[state.base + a] = LBoxed::from_bool(true);
            }))),
            // It may call a native, which may allocate.
            Residual::GC,
        ]
    }

    fn make_tail_call_thunk(&self, block_id: BlockId, site: Rc<TailSite>, identities: usize, appends: bool) -> ThunkRef {
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let block = vm.reopen(block_id, thunk_pc, vm.blocks[block_id.0].pc, appends);
            let TailSite { ref calling, pc, a, b, closes, vararg, effects } = *site;
            let (a16, b16) = (a as u16, b as u16);
            let next = |vm: &Specializer| Residual::Thunk(vm.make_tail_call_thunk(block, site.clone(), identities + 1, false));
            // The results of what it calls, every one, returned.
            let ret = Residual::Ret(pc, a as u8, 0, closes, vararg, UNKNOWN_RETURN, effects);
            let mut layout = vec![];
            match state.vals[state.base + a].unbox() {
                LValue::LClosure(lclos) if matches!(calling.types[a], CType::LuaFunction(_)) || identities < MAX_VERSIONS => {
                    let proto = lclos.ro(owner).prototype;
                    if !matches!(calling.types[a], CType::LuaFunction(_)) {
                        layout.push(Residual::LuaGuard { idx: a, ptr: proto.cast() });
                        layout.push(next(vm));
                    }
                    let entry = Rc::new(entry_context(calling, unsafe { &*proto }, a, b));
                    let callee_effects: *const Cell<Effects> = vm.effects_of(proto.cast());
                    layout.push(Residual::TailCall { entry: CallEntry::Context(entry), a: a16, b: b16, closes, vararg, effects, callee_effects });
                },
                // Returning its results, or false and the error. See Note [Errors].
                LValue::NClosure(nf) if nf.is_protected_call() && identities < MAX_VERSIONS => {
                    layout.push(Residual::NativeGuard { idx: a, ptr: nf.get_ptr() });
                    layout.push(next(vm));
                    let after = vm.new_block(vm.blocks[block.0].pc);
                    vm.blocks[after.0].instructions.push(ret.clone());
                    layout.extend(Self::protected_call(a, b, 0, after));
                    layout.push(ret);
                    vm.join_effects(owner, Effects::OPAQUE);
                },
                LValue::NClosure(nf) if identities < MAX_VERSIONS => {
                    layout.push(Residual::NativeGuard { idx: a, ptr: nf.get_ptr() });
                    layout.push(next(vm));
                    layout.push(Residual::NativeCall { nf: nf.native(), a: a16, b: b16, c: 0 });
                    // A native may allocate (a table, a string).
                    layout.push(Residual::GC);
                    // What a native declares it returns, for the continuations of the calls it
                    // returns to. See Note [Call continuations].
                    let returns = declared_result(&nf, calling, a, b).map_or(UNKNOWN_RETURN, |result| vm.return_id(vec![result]));
                    layout.push(Residual::Ret(pc, a as u8, 0, closes, vararg, returns, effects));
                    if !nf.is_pure() {
                        vm.join_effects(owner, Effects::OPAQUE);
                    }
                },
                _ => {
                    layout.push(Residual::Call { a: a16, b: b16, c: 0 });
                    layout.push(Residual::Arrive { a: a16, c: 0 });
                    // It may call a native, which may allocate.
                    layout.push(Residual::GC);
                    layout.push(ret);
                    vm.join_effects(owner, Effects::OPAQUE);
                },
            }
            vm.blocks[block.0].instructions.extend(layout);
        })))
    }

    /// The thunk hash key `href`, of register `idx`, is found at. Forced, it finds the key in the
    /// table at the hash key's place and lays out its `href_init` and the guard of its field's
    /// type, continuing the generator with the field known, or, for an `__index`'s hash key, the
    /// thunk of the hash key after it (`next`). A load (`chains`) of a key its table lacks, or has
    /// nil, in a table whose metatable has an `__index` table goes on down the chain; any other key
    /// a load can't find, or a store's table lacks, continues the generator without it, in
    /// `fail_ctx`. See Notes [Field types] and [Table metatables].
    fn make_href_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, idx: usize, href: HashRef, pc: SubPc, mut thunk_ctx: Rc<Context>, appends: bool, chains: bool, next: Option<HashRef>, mut fail_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        settle(&mut fail_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            // Each forcing stitches the thunk where it was forced, in `block_id`.
            let mut block_id = block_id;
            let thunk_coro = thunk_coro.clone();
            let mut ctx = thunk_ctx.clone();
            let place = ctx.hkeys[href.0 as usize].place;
            debug!("forcing href thunk for {idx} {href:?} {:?}", ctx.hkeys[href.0 as usize]);
            let key = LCanon::new((&ctx.hkeys[href.0 as usize].key).into(), state.intern);
            let receiver = state.vals[state.base + idx];
            let tab = match ctx.table_at(place, receiver.unbox().typeof_() == LType::Userdata) {
                (at, Some(link)) => linked_table(owner, state, at, link),
                (at, None) => register_table(owner, state, at, receiver),
            };
            let entry = tab.as_ref().and_then(|tab| { let hash = &tab.ro(owner).hash; hash.get_index_of(&key).map(|index| (index, *hash.get_index(index).unwrap().1)) });
            let nil = entry.is_none_or(|(_, val)| val.is_nil());
            // A nil field is no field: a load goes on down the chain. See Note [Table
            // metatables].
            let chained = chains && next.is_none() && nil
                && ctx.chain_depth(href) < MAX_CHAIN
                && tab.as_ref().is_some_and(|tab| tab.index_table(owner, &state.index_key).is_some());
            // A load never finds nil through a hash key: another table reaching it may
            // have a metatable.
            let usable = match next {
                None if chains => !nil || chained,
                _ => entry.is_some(),
            };
            if !usable {
                let fail_block = vm.new_block(pc.0);
                let compiled = vm.compile_one(owner, pc.next_false(), fail_ctx.clone(), thunk_coro, ResumeArg::Failed, fail_block);
                vm.go_on(owner, compiled);
                vm.jump_thunk(block_id, thunk_pc, fail_block);
                return;
            }
            let (index, val) = entry.unwrap_or((0, LBoxed::NIL));
            debug!("href forced by {place:?} -> {val:?}");
            // The field's type in this table, which the guard after `href_init` checks in every
            // table reaching the code. See Note [Field types].
            let found = val.unbox().typeof_();
            let receiver = state.vals[state.base + idx].unbox().typeof_();
            let ctx_mut = Rc::make_mut(&mut ctx);
            {
                let hkey = &mut Rc::make_mut(&mut ctx_mut.hkeys)[href.0 as usize];
                hkey.known_type = Some(CType::Type(found));
                hkey.chain = None;
                // Initialize the hkey after discovery with a cleared hazard for the index
                hkey.clear_checks();
                hkey.check(idx);
            }
            // A chain it had before goes.
            ctx_mut.fix_shaped_chains();
            let kbits = LCanon::constant(&ctx_mut.hkeys[href.0 as usize].key).boxed().bits();
            // The receiver's shape now has this hash key.
            if place.own_register() {
                if let CType::Shape(_, existing) = &mut ctx_mut.types[idx] {
                    if !existing.contains(&href) {
                        existing.push(href)
                    }
                } else {
                    ctx_mut.types[idx] = CType::Shape(receiver, vec![href].into());
                }
            }
            let at = PackedHref::pack(href, index);
            // A chained load whose table lacks the key expects it to stay missing.
            let miss = chained && entry.is_none() && match place {
                Place::Register => receiver == LType::Table,
                Place::Index(_) => true,
                _ => false,
            };
            Rc::make_mut(&mut ctx_mut.hkeys)[href.0 as usize].missing = miss;
            let (_, hash) = key_hash(&ctx_mut.hkeys[href.0 as usize].key);
            // `HrefInit` in a table found from the register. Exits as `HrefInitAt`'s. See Note [Table
            // metatables].
            windowed!(writes HrefInitOf, [at: PackedHref, key: u64], [AT: TableAt], |owner, state, base| (of) {
                let tab = register_table(owner, state, AT, of);
                href_init_at(owner, state, tab, at, key)
            } cold {
                match register_table(owner, state, AT, of) {
                    Some(tab) => href_init_slow(owner, state, tab, at, key),
                    None => 1,
                }
            });

            // `HrefInit` for a key the table was found without, as an object lacks its class's
            // methods. It makes no witness. Exit 0 if the table found from the register lacks the
            // key or there is no table there, and 1 if it has the key. See Note [Table metatables].
            windowed!(writes HrefInitMissOf, [at: PackedHref, key: u64, hash: u64], [AT: TableAt], |owner, state, base| (of) {
                register_table(owner, state, AT, of).is_some_and(|tab| !lacks(owner, &tab, key, hash))
            } cold {
                match register_table(owner, state, AT, of) {
                    Some(tab) => 1 - href_init_slow(owner, state, tab, at, key),
                    None => 0,
                }
            });

            // `HrefInitMissOf` of a table found through `__index` hash key `link`.
            windowed!(writes HrefInitMissAt, [at: PackedHref, key: u64, hash: u64, link: HashRef], [AT: TableAt], |owner, state, base| () {
                linked_table(owner, state, AT, link).is_some_and(|tab| !lacks(owner, &tab, key, hash))
            } cold {
                match linked_table(owner, state, AT, link) {
                    Some(tab) => 1 - href_init_slow(owner, state, tab, at, key),
                    None => 0,
                }
            });

            fn init<const AT: TableAt>(miss: bool, at: PackedHref, key: u64, hash: u64, idx: usize, link: Option<HashRef>) -> Rc<dyn Window> {
                match (link, miss) {
                    (None, false) => Rc::new(HrefInitOf::<AT>::new(at, key, &[idx])),
                    (None, true) => Rc::new(HrefInitMissOf::<AT>::new(at, key, hash, &[idx])),
                    (Some(link), false) => Rc::new(HrefInitAt::<AT>::new(at, key, link, &[])),
                    (Some(link), true) => Rc::new(HrefInitMissAt::<AT>::new(at, key, hash, link, &[])),
                }
            }

            let href_init: Rc<dyn Window> = match ctx_mut.table_at(place, receiver == LType::Userdata) {
                (TableAt::Table, None) if !miss => Rc::new(HrefInit::new(at, kbits, &[idx])),
                (TableAt::UserdataIndex, None) => Rc::new(HrefInitIndex::<false>::new(at, kbits, &[idx])),
                (TableAt::UserdataMetatable, None) => Rc::new(HrefInitIndex::<true>::new(at, kbits, &[idx])),
                (table_at, link) => with_at!(table_at, init(miss, at, kbits, hash, idx, link)),
            };
            let href_init = Residual::ExecWindow(href_init);
            block_id = vm.reopen(block_id, thunk_pc, pc.0, appends);
            vm.blocks[block_id.0].instructions.push(href_init);
            let typed = vm.new_block(pc.0);
            let missing_key = vm.new_block(pc.0);
            // A `MISS` init's exit 0 is missing the key.
            let targets = if miss { vec![("missing_key", missing_key), ("has_key", typed)] } else { vec![("has_key", typed), ("missing_key", missing_key)] };
            vm.blocks[block_id.0].instructions.push(Residual::Select(targets));
            if chained {
                // Its own field is none or nil, which a guard checks where it has the key,
                // and the chain goes on at its metatable's `__index`, then the key in the
                // table that is. See Note [Table metatables].
                let index_key: LConstant<'_, '_> = crate::chunk::Constant::String(crate::vm::intern_bytes(state.intern, b"__index"));
                // As the generator's constants, the intern arena outlives the code.
                let index_key: LConstant<'static, 'static> = unsafe { core::mem::transmute(index_key) };
                let own_key: LConstant<'static, 'static> = unsafe { core::mem::transmute(ctx_mut.hkeys[href.0 as usize].key.clone()) };
                let link = ctx_mut.alloc_hkey(HashKey { place: Place::Metatable(href), known_type: Some(CType::Unknown), ..HashKey::new(idx, index_key) });
                let found_at = ctx_mut.alloc_hkey(HashKey { place: Place::Index(link), known_type: Some(CType::Unknown), ..HashKey::new(idx, own_key) });
                Rc::make_mut(&mut ctx_mut.hkeys)[href.0 as usize].chain = Some(found_at);
                let chain = vm.new_block(pc.0);
                let link_thunk = vm.make_href_thunk(chain, thunk_coro.clone(), idx, link, pc, ctx.clone(), true, true, Some(found_at), fail_ctx.clone());
                vm.blocks[chain.0].instructions.push(Residual::Thunk(link_thunk));
                let refind = vm.make_href_thunk(typed, thunk_coro.clone(), idx, href, pc, thunk_ctx.clone(), false, chains, None, fail_ctx.clone());
                vm.blocks[typed.0].instructions.push(Residual::GuardWitness { href, expected: LType::Nil });
                vm.blocks[typed.0].instructions.push(Residual::Thunk(refind));
                vm.blocks[typed.0].instructions.push(Residual::Jump(chain));
                vm.blocks[missing_key.0].instructions.push(Residual::Jump(chain));
                return;
            }
            // A table reaching it without the key: found again, down its chain or not at all.
            let refind = vm.make_href_thunk(missing_key, thunk_coro.clone(), idx, href, pc, thunk_ctx.clone(), false, chains, next, fail_ctx.clone());
            vm.blocks[missing_key.0].instructions.push(Residual::Thunk(refind));
            vm.guard_witness(owner, typed, thunk_coro, idx, href, found, pc, ctx, chains, next, fail_ctx.clone());
        })))
    }

    /// End `block` in a `GuardWitness` of `href`'s field for `expected`, its pass continuing the
    /// generator with the field known to be of that type, or, for an `__index`'s hash key, the
    /// thunk of the hash key after it (`next`), and its failure finding the field's type and
    /// guarding that in turn: a load's field found nil, or an `__index` no longer a table, is
    /// found again instead. See Notes [Field types] and [Table metatables].
    fn guard_witness(&mut self, owner: &mut Owner, block: BlockId, thunk_coro: Box<dyn NativeGen>, idx: usize, href: HashRef, expected: LType, pc: SubPc, ctx: Rc<Context>, chains: bool, next: Option<HashRef>, fail_ctx: Rc<Context>) {
        let mut typed_ctx = ctx.clone();
        Rc::make_mut(&mut Rc::make_mut(&mut typed_ctx).hkeys)[href.0 as usize].known_type = Some(CType::Type(expected));
        // An integer found here is an origin, unless this guard was rebuilt from one already. See
        // Note [Field types].
        let rebuilt = self.decided.get(&self.proto).is_some_and(|decided| decided.contains_key(&pc));
        let origin = (expected == LType::Integer && !rebuilt).then(|| {
            let offset = self.blocks[block.0].instructions.len();
            let (coro, ctx, fail_ctx) = (thunk_coro.clone(), ctx.clone(), fail_ctx.clone());
            let rebuild = move |vm: &mut Specializer, _owner: &mut Owner, _how: ResumeArg| {
                vm.blocks[block.0].instructions.truncate(offset);
                let guard = vm.make_field_guard_thunk(block, coro, idx, href, pc, ctx, chains, next, fail_ctx);
                vm.blocks[block.0].instructions.push(Residual::Thunk(guard));
                vm.cuts.insert(block, offset + 1);
            };
            Rc::new(TLCell::new(OriginState { rebuild: Some(Box::new(rebuild)), block, offset, proto: self.proto as LProto<'static, 'static>, pc, used: false }))
        });
        Rc::make_mut(&mut Rc::make_mut(&mut typed_ctx).hkeys)[href.0 as usize].origins = FieldOrigins(origin.map(|origin| Rc::new(TLCell::new(vec![origin]))));
        let pass = match next {
            Some(next) => {
                let pass = self.new_block(pc.0);
                let thunk = self.make_href_thunk(pass, thunk_coro.clone(), idx, next, pc, typed_ctx, true, true, None, fail_ctx.clone());
                self.blocks[pass.0].instructions.push(Residual::Thunk(thunk));
                pass
            },
            None => self.subblock(owner, pc.next_true(), typed_ctx, thunk_coro.clone(), ResumeArg::HashRef(href, CType::Type(expected))),
        };
        let fail = self.make_field_guard_thunk(block, thunk_coro, idx, href, pc, ctx, chains, next, fail_ctx);
        self.blocks[block.0].instructions.push(Residual::GuardWitness { href, expected });
        self.blocks[block.0].instructions.push(Residual::Thunk(fail));
        self.blocks[block.0].instructions.push(Residual::Jump(pass));
    }

    /// The thunk finding `href`'s field's type, in `block`, and guarding that (`guard_witness`):
    /// a guard's failure, or a guard rebuilt from an origin. A load's field found nil, or an
    /// `__index`'s hash key, is found again instead. See Note [Field types].
    fn make_field_guard_thunk(&self, block: BlockId, thunk_coro: Box<dyn NativeGen>, idx: usize, href: HashRef, pc: SubPc, mut ctx: Rc<Context>, chains: bool, next: Option<HashRef>, mut fail_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut ctx);
        settle(&mut fail_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let witness = state.hash_witnesses[state.witness_base + href.0 as usize];
            let found = unsafe { *witness.value.cast::<LBoxed<'_, '_>>() }.unbox().typeof_();
            debug!("field of {href:?} found {found}");
            let again = vm.new_block(pc.0);
            vm.jump_thunk(block, thunk_pc, again);
            if (chains && found == LType::Nil) || next.is_some() {
                let refind = vm.make_href_thunk(again, thunk_coro.clone(), idx, href, pc, ctx.clone(), true, chains, next, fail_ctx.clone());
                vm.blocks[again.0].instructions.push(Residual::Thunk(refind));
                return;
            }
            vm.guard_witness(owner, again, thunk_coro.clone(), idx, href, found, pc, ctx.clone(), chains, next, fail_ctx.clone());
        })))
    }

    fn make_epoch_check(&mut self, owner: &mut Owner, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, tab: usize, href: HashRef, pc: SubPc, thunk_ctx: Rc<Context>, success_block: BlockId, chains: bool) {
        // In order to assert that an href is still valid, we need to check that the witnessed
        // epoch is still the same: if so, all of its keys still have the same type as the
        // cached hashkey, and no additional hashkeys were inserted (which may otherwise cause
        // keys to shadow metatable keys, or resize the hashtable and invalidate pointers).
        // The epoch check block is behind a thunk, because since we dynamically track table
        // epoches in our witness table they only ever would fail if a table transitions its type
        // inside a block, which is unlikely to happen very often.
        let thunk_coro = thunk_coro.clone();
        self.blocks[block_id.0].instructions.push(thunk_ctx.recheck(tab, href));
        // Build the thunk for if we fail the epoch check
        let fail_thunk = ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            debug!("hit epoch fail thunk");
            // The epoch is different, but the actual key type might still be the same.
            // Do another check for the key type, where if it still holds we can update the
            // witness epoch and jump back to the success block.
            let check_block = vm.new_block(pc.0);
            vm.jump_thunk(block_id, thunk_pc, check_block);
            let expected = thunk_ctx.hkeys[href.0 as usize].known_type.clone().expect("a live hash key");
            let update_href_thunk = vm.make_href_thunk(check_block, thunk_coro.clone(), tab, href.clone(), pc, thunk_ctx.clone(), false, chains, None, thunk_ctx.clone());
            // A field of no stable type has nothing to check it still has. A missing key has no
            // witness to repair. Either is found again. See Note [Field types].
            let (CType::Type(expected), false) = (expected, thunk_ctx.hkeys[href.0 as usize].missing) else {
                vm.blocks[check_block.0].instructions.push(Residual::Thunk(update_href_thunk));
                return;
            };
            let key = LCanon::constant(&thunk_ctx.hkeys[href.0 as usize].key).boxed().bits();
            vm.blocks[check_block.0].instructions.push(Residual::HashGuard { tab, href: href.clone(), key, expected });
            vm.blocks[check_block.0].instructions.push(Residual::Thunk(update_href_thunk));
            vm.blocks[check_block.0].instructions.push(Residual::Exec(ResidualExec::new("epoch_repair", Rc::new(move |owner, state| {
                // Re-init the witness and jump back to success block
                // The entry may have moved with the epoch: find its value again
                // by its index. See Note [Hash witnesses].
                // The table may be another, which `HashGuard` found the key in.
                let t = state.hash_part_at(owner, tab).expect("a table `HashGuard` found the key in");
                let epoch = t.ro(owner).epoch;
                debug!("repairing {:?} epoch", href);
                let witness = &mut state.hash_witnesses[state.witness_base + href.0 as usize];
                let value = t.rw(owner).hash.get_index_mut(witness.index).unwrap().1 as *mut LBoxed<'_, '_>;
                witness.value = value.cast();
                witness.epoch = epoch;
                witness.table = t.0.to_addr();
            }))));
            vm.blocks[check_block.0].instructions.push(Residual::Jump(success_block));
        })));
        self.blocks[block_id.0].instructions.push(Residual::Thunk(fail_thunk));
    }

    /// The outermost function whose frame holds the running one's, and the slots its frame takes
    /// with `slots` more past the running function's registers. See Note [Arithmetic metamethods].
    fn reserved_end(&self, ctx: &Context, slots: usize) -> (LProto<'static, 'static>, usize) {
        let outermost = ctx.inline.first().map_or(self.proto as LProto<'static, 'static>, |frame| frame.proto);
        (outermost, inline_offset(ctx) + unsafe { (*self.proto).max_stack } as usize + slots)
    }

    /// The thunk a `Reserve` of `slots` ends its block in: forced, the frames of the function
    /// holding the running one's have room for them, and the code after it knows them. See Note
    /// [Arithmetic metamethods].
    fn make_reserve_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, slots: usize, pc: SubPc, mut thunk_ctx: Rc<Context>) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let (outermost, end) = vm.reserved_end(&thunk_ctx, slots);
            if unsafe { (*outermost).frame_size.grow(end) } {
                state.fit_frames(owner);
                #[cfg(feature = "jit")]
                vm.jctx.frame_grew(outermost as usize, unsafe { (*outermost).frame_size.get() });
            }
            let from = unsafe { (*vm.proto).max_stack } as usize;
            let mut ctx = thunk_ctx.clone();
            reserve(&mut ctx, from, slots);
            let rest = vm.subblock(owner, pc.next_true(), ctx, thunk_coro.clone(), ResumeArg::Integer(from as i32));
            vm.jump_thunk(block_id, thunk_pc, rest);
        })))
    }

    /// The thunk a `MetaKey` of `event` for the table in `slot` ends its block in. Forced, the code
    /// after it knows the event's hash key in the table's metatable, checked first unless nothing
    /// could have changed it since. That is found through a hash key of the table that already
    /// reaches its metatable, else, or if `fresh`, through the table's keyless hash key, its witness
    /// made again. See Note [Arithmetic metamethods].
    fn make_metamethod_thunk(&self, block_id: BlockId, thunk_coro: Box<dyn NativeGen>, slot: usize, event: &'static [u8], pc: SubPc, mut thunk_ctx: Rc<Context>, appends: bool, fresh: bool) -> ThunkRef {
        // What it is forced in is settled. See Note [Value classes].
        settle(&mut thunk_ctx);
        ThunkRef(Rc::new(RefCell::new(move |vm: &mut Specializer, owner: &mut Owner, state: &mut RunState, thunk_pc: usize| {
            let block = vm.reopen(block_id, thunk_pc, pc.0, appends);
            let name: LConstant<'_, '_> = crate::chunk::Constant::String(crate::vm::intern_bytes(state.intern, event));
            // As the generator's constants, the intern arena outlives the code.
            let name: LConstant<'static, 'static> = unsafe { core::mem::transmute(name) };
            let mut ctx = thunk_ctx.clone();
            let shape: SmallVec<[HashRef; 4]> = match &ctx.types[slot] {
                CType::Shape(_, hrefs) => hrefs.clone(),
                _ => SmallVec::new(),
            };
            let live = |ctx: &Context, h: HashRef| !ctx.hkeys[h.0 as usize].orphan();
            // A userdata's: at its metatable, found from the register. Found before, it is checked.
            if matches!(ctx.types[slot], CType::Type(LType::Userdata) | CType::Shape(LType::Userdata, _)) {
                let at = |h: &&HashRef| ctx.hkeys[h.0 as usize].place == Place::UserdataMetatable && ctx.hkeys[h.0 as usize].key == name;
                if let Some(&handler) = shape.iter().find(at).filter(|_| !fresh) {
                    let known = ctx.hkeys[handler.0 as usize].known_type.clone().expect("a live hash key");
                    let mut holds = ctx.clone();
                    Rc::make_mut(&mut Rc::make_mut(&mut holds).hkeys)[handler.0 as usize].check(slot);
                    let after = vm.subblock(owner, pc.next_true(), holds, thunk_coro.clone(), ResumeArg::HashRef(handler, known));
                    if !ctx.hkeys[handler.0 as usize].checked(slot) {
                        let again = Residual::Thunk(vm.make_metamethod_thunk(block, thunk_coro.clone(), slot, event, pc, ctx.clone(), false, true));
                        vm.blocks[block.0].instructions.push(ctx.recheck(slot, handler));
                        vm.blocks[block.0].instructions.push(again);
                    }
                    vm.blocks[block.0].instructions.push(Residual::Jump(after));
                    return;
                }
                // Reserved until its thunk finds it, as any hash key: a miss leaves the index free.
                let handler = match shape.iter().find(at) {
                    Some(&handler) => handler,
                    None => Rc::make_mut(&mut ctx).alloc_hkey(HashKey { place: Place::UserdataMetatable, ..HashKey::new(slot, name) }),
                };
                let find = vm.make_href_thunk(block, thunk_coro.clone(), slot, handler, pc, ctx.clone(), true, false, None, ctx.clone());
                vm.blocks[block.0].instructions.push(Residual::Thunk(find));
                return;
            }
            let in_metatable = |ctx: &Context, base: HashRef, key: Option<&LConstant>| (0..ctx.hkeys.len()).map(|i| HashRef(i as u8))
                .find(|&h| live(ctx, h) && ctx.hkeys[h.0 as usize].place == Place::Metatable(base) && key.is_none_or(|key| &ctx.hkeys[h.0 as usize].key == key));
            let refind = |vm: &Specializer, ctx: &Rc<Context>| Residual::Thunk(vm.make_metamethod_thunk(block, thunk_coro.clone(), slot, event, pc, ctx.clone(), false, true));
            // Found before: its hash keys checked, each one's table found through the one before.
            let cached = (!fresh).then(|| shape.iter().find_map(|&base| in_metatable(&ctx, base, Some(&name)).map(|h| (base, h)))).flatten();
            if let Some((base, handler)) = cached {
                let known = ctx.hkeys[handler.0 as usize].known_type.clone().expect("a live hash key");
                let mut holds = ctx.clone();
                for h in [base, handler] {
                    Rc::make_mut(&mut Rc::make_mut(&mut holds).hkeys)[h.0 as usize].check(slot);
                }
                let after = vm.subblock(owner, pc.next_true(), holds, thunk_coro.clone(), ResumeArg::HashRef(handler, known));
                for h in [base, handler].into_iter().filter(|h| !ctx.hkeys[h.0 as usize].checked(slot)) {
                    let again = refind(vm, &ctx);
                    vm.blocks[block.0].instructions.push(ctx.recheck(slot, h));
                    vm.blocks[block.0].instructions.push(again);
                }
                vm.blocks[block.0].instructions.push(Residual::Jump(after));
                return;
            }
            // Through a hash key already reaching the metatable, the place its other hash keys
            // are at, checked; else through the table's keyless hash key, its witness made here.
            let reaching = (!fresh).then(|| shape.iter().copied().find(|&base| in_metatable(&ctx, base, None).is_some())).flatten();
            let base = match reaching {
                Some(base) => {
                    if !ctx.hkeys[base.0 as usize].checked(slot) {
                        let again = refind(vm, &ctx);
                        vm.blocks[block.0].instructions.push(ctx.recheck(slot, base));
                        vm.blocks[block.0].instructions.push(again);
                    }
                    base
                },
                None => {
                    let keyless = shape.iter().copied().find(|&h| ctx.hkeys[h.0 as usize].key == crate::chunk::Constant::Nil);
                    let ctx = Rc::make_mut(&mut ctx);
                    let base = keyless.unwrap_or_else(|| {
                        let base = ctx.alloc_hkey(HashKey { known_type: Some(CType::Unknown), ..HashKey::new(slot, crate::chunk::Constant::Nil) });
                        match &mut ctx.types[slot] {
                            CType::Shape(_, hrefs) => hrefs.push(base),
                            ty => *ty = CType::Shape(LType::Table, vec![base].into()),
                        }
                        base
                    });
                    Rc::make_mut(&mut ctx.hkeys)[base.0 as usize].check(slot);
                    vm.blocks[block.0].instructions.push(Residual::ExecWindow(Rc::new(HrefTable::new(base.0, &[slot]))));
                    base
                },
            };
            let handler = match in_metatable(&ctx, base, Some(&name)) {
                Some(handler) => handler,
                // Reserved until its thunk finds it, as any hash key: a miss leaves the index free.
                None => Rc::make_mut(&mut ctx).alloc_hkey(HashKey { place: Place::Metatable(base), ..HashKey::new(slot, name) }),
            };
            let find = vm.make_href_thunk(block, thunk_coro.clone(), slot, handler, pc, ctx.clone(), true, false, None, ctx.clone());
            vm.blocks[block.0].instructions.push(Residual::Thunk(find));
        })))
    }

    /// Compile what generator `coro` yields from `pc`, resumed with `arg`, in `block_id` and the
    /// blocks it goes on in.
    pub fn compile_one(&mut self, owner: &mut Owner, mut pc: SubPc, mut ctx: Rc<Context>, mut coro: Box<dyn NativeGen>, mut arg: ResumeArg, mut block_id: BlockId) -> Compiled
    {
        // Where the constant being loaded was, for its fact's origin.
        let mut loading: Option<Origin> = None;
        loop {
            let mut state = Pin::new(&mut *coro).resume(arg);
            arg = ResumeArg::Start;
            'machine: loop {
            // See Note [Conservative information].
            #[cfg(feature = "conservative_information")]
            if matches!(state, CoroutineState::Yielded(_)) {
                conservative::tick();
            }
            // See Note [Value classes].
            if !changes_only(&state) {
                settle(&mut ctx);
            }
            match state {
                CoroutineState::Yielded(YieldOp::TypeofK(k)) => {
                    let proto = self.proto;
                    arg = ResumeArg::Type(constant_ctype(unsafe { &(&(*proto).constants.items)[k] }));
                },
                CoroutineState::Yielded(YieldOp::IntegerK(k)) => {
                    let proto = self.proto;
                    let crate::chunk::Constant::Number(n) = (unsafe { &(&(*proto).constants.items)[k] }) else { unreachable!() };
                    assert!(is_integer(n.0), "{} isn't an integer", n.0);
                    arg = ResumeArg::Integer(n.0 as i32);
                },
                CoroutineState::Yielded(YieldOp::IntegralK(k)) => {
                    let proto = self.proto;
                    arg = if integral_constant(unsafe { &(&(*proto).constants.items)[k] }) { ResumeArg::Matched } else { ResumeArg::Failed };
                },
                CoroutineState::Yielded(YieldOp::NumberK(k)) => {
                    let proto = self.proto;
                    let crate::chunk::Constant::Number(n) = (unsafe { &(&(*proto).constants.items)[k] }) else { unreachable!() };
                    // Its NaN canonicalized, as boxing it would.
                    // See Note [Arithmetic NaNs].
                    arg = ResumeArg::Number(if n.0.is_nan() { f64::NAN } else { n.0 });
                },
                CoroutineState::Yielded(YieldOp::BoxedK(k)) => {
                    let proto = self.proto;
                    arg = ResumeArg::Boxed(LBoxed::from(unsafe { &(&(*proto).constants.items)[k] }).bits());
                },
                op @ CoroutineState::Yielded(YieldOp::Typeof(idx) | YieldOp::TypeofRk(idx)) => {
                    if let CoroutineState::Yielded(YieldOp::TypeofRk(key)) = op {
                        let proto = self.proto;
                        if (key & 0x100)!=0 {
                            let k_const = key & (0xff);
                            arg = ResumeArg::Type(constant_ctype(unsafe { &(&(*proto).constants.items)[k_const as usize] }));
                            break 'machine;
                        }
                    }

                    let ctype = &ctx.types[idx];
                    arg = ResumeArg::Type(ctype.clone());
                },
                CoroutineState::Yielded(YieldOp::UpdateHashRef(href, ref ty)) => {
                    // A store of a value of unknown type keeps the field's old type:
                    // there's a chance the unknown static type is in fact still our old
                    // type and we just didn't know, and if there is a runtime mismatch
                    // the next access's epoch check and `HashGuard` find it, as the store
                    // left the witness at the old epoch (`Retype::Unknown`).
                    let hkey = &mut Rc::make_mut(&mut Rc::make_mut(&mut ctx).hkeys)[href.0 as usize];
                    if let Some(ty) = *ty {
                        // An integer field made a double: the code that found it an integer goes.
                        // See Note [Field types].
                        if let (Some(CType::Type(LType::Integer)), LType::Double, Some(origins)) = (&hkey.known_type, ty, hkey.origins.0.take()) {
                            let origins = owner.ro(&origins).clone();
                            let mut by_proto: Vec<(LProto<'src, 'intern>, Vec<Origin>)> = Vec::new();
                            for origin in origins.into_iter().filter(|origin| owner.ro(origin).rebuild.is_some()) {
                                let of = self.blocks[owner.ro(&origin).block.0].proto as LProto<'src, 'intern>;
                                match by_proto.iter_mut().find(|(known, _)| *known == of) {
                                    Some((_, set)) => set.push(origin),
                                    None => by_proto.push((of, vec![origin])),
                                }
                            }
                            for (of, set) in by_proto {
                                self.contractions.push((of, set, ResumeArg::Failed));
                            }
                        }
                        let hkey = &mut Rc::make_mut(&mut Rc::make_mut(&mut ctx).hkeys)[href.0 as usize];
                        hkey.known_type = Some(CType::Type(ty));
                        hkey.origins = FieldOrigins::default();
                    }
                    // If we updated an href, then we also need to set optimization hazards for any
                    // potentially aliased ones. We also need to invalidate this stack slot as
                    // well.
                    state = CoroutineState::Yielded(YieldOp::SetHazards(None, Some(href)));
                    arg = ResumeArg::Failed;
                    continue 'machine;
                },
                CoroutineState::Yielded(YieldOp::IsMetamethod(k)) => {
                    let proto = self.proto;
                    let constant = unsafe { &(&(*proto).constants.items)[k] };
                    let named = matches!(constant, crate::chunk::Constant::String(s) if crate::vm::METAMETHODS.contains(&s.as_bytes()));
                    arg = if named { ResumeArg::Matched } else { ResumeArg::Failed };
                },
                CoroutineState::Yielded(ref yielded @ (YieldOp::HashKey(..) | YieldOp::HashKeyNamed(..))) => {
                    let proto = self.proto;
                    // The key: a constant, or one known by its value.
                    let (place, chains, named) = match yielded {
                        YieldOp::HashKey(place, key, chains) => (*place, *chains, ((key & 0x100) != 0).then(|| unsafe { (&(*proto).constants.items)[key & 0xff].clone() })),
                        YieldOp::HashKeyNamed(place, key, chains) => (*place, *chains, Some(key.clone())),
                        _ => unreachable!(),
                    };
                    // Only cache string keys
                    let Some(k_val) = named.as_ref().filter(|k_val| matches!(k_val, crate::chunk::Constant::String(_)))
                    else {
                        pc = pc.next_false();
                        arg = ResumeArg::Failed;
                        break 'machine;
                    };
                    // The table's existing hash keys: its shape's.
                    let existing: SmallVec<[HashRef; 4]> = match &ctx.types[place] {
                        CType::Type(LType::Table | LType::Userdata) => SmallVec::new(),
                        CType::Shape(_, existing) => existing.clone(),
                        _ => panic!("HashKey should only be used on a table or a userdata"),
                    };
                    debug!("hashkey on existing {existing:?}");
                    // A field's: a shape also holds the hash keys of its userdata's metatable.
                    if let Some(cached) = existing.into_iter().find(|cached| ctx.hkeys[cached.0 as usize].place == Place::Register && &ctx.hkeys[cached.0 as usize].key == k_val) {
                        debug!("using cached href {:?}", cached);
                        // See Note [Single-use hash keys].
                        if let Some(made) = &ctx.hkeys[cached.0 as usize].made.0 {
                            for origin in owner.ro(made).clone() {
                                owner.rw(&origin).used = true;
                            }
                        }
                        #[cfg(feature = "tracing")]
                        crate::tracing::instant("spec", "hkey_reuse", &[
                            ("origin", ctx.hkeys[cached.0 as usize].origin.into()),
                            ("line", self.traced_line(owner).into()),
                            ("pc", pc.0.into()),
                            ("block", block_id.0.into()),
                        ]);
                        let chain = ctx.chain_of(cached);
                        let tail = *chain.last().unwrap();
                        let tail_type = ctx.hkeys[tail.0 as usize].known_type.clone().expect("a live hash key");
                        // A store sets the register's own field, never one down its
                        // chain. See Note [Table metatables].
                        if !chains && chain.len() > 1 {
                            pc = pc.next_false();
                            arg = ResumeArg::Failed;
                            break 'machine;
                        }
                        // A load never finds nil, or a field of no stable type, through a
                        // hash key: it finds it again, down the chain or not at all.
                        if chains && (!matches!(tail_type, CType::Number | CType::Type(_)) || tail_type == CType::Type(LType::Nil)) {
                            let refind = self.make_href_thunk(block_id, coro.clone(), place, cached, pc, ctx.clone(), true, true, None, ctx.clone());
                            self.end_block(block_id);
                            self.blocks[block_id.0].instructions.push(Residual::Thunk(refind));
                            return None;
                        }
                        // A cached href. Unless nothing could have invalidated it
                        // since it was last checked, it needs an epoch check first,
                        // which continues into blocks assuming it still holds; a
                        // chain's, every one of its hash keys'.
                        arg = ResumeArg::HashRef(tail, tail_type);
                        if chain.iter().all(|h| ctx.hkeys[h.0 as usize].checked(place)) {
                            // Nothing could have invalidated it: no check needed.
                            pc = pc.next_true();
                            debug!("using cached hkey without hazards");
                            break 'machine;
                        }
                        // After a passing epoch check, later accesses need no check
                        // until something may invalidate it again.
                        let mut holds_ctx = ctx.clone();
                        for h in &chain {
                            Rc::make_mut(&mut Rc::make_mut(&mut holds_ctx).hkeys)[h.0 as usize].check(place);
                        }
                        let holds_block = self.subblock(owner, pc.next_true(), holds_ctx.clone(), coro.clone(), arg);
                        if chain.len() == 1 {
                            self.make_epoch_check(owner, block_id, coro.clone(), place, cached.clone(), pc, ctx.clone(), holds_block, chains);
                        } else {
                            // Each in turn, each one's table found through the ones before it;
                            // any failing finds the key again. See Note [Table metatables].
                            for &h in &chain {
                                let refind = self.make_href_thunk(block_id, coro.clone(), place, cached, pc, ctx.clone(), false, true, None, ctx.clone());
                                self.blocks[block_id.0].instructions.push(ctx.recheck(place, h));
                                self.blocks[block_id.0].instructions.push(Residual::Thunk(refind));
                            }
                        }

                        self.end_block(block_id);
                        self.blocks[block_id.0].instructions.push(Residual::Jump(holds_block));
                        return None;
                    }
                    // A load of a table's field makes a hash key unless a contraction found it
                    // unprofitable here. See Note [Single-use hash keys].
                    let field = chains && matches!(ctx.types[place], CType::Type(LType::Table) | CType::Shape(LType::Table, _));
                    if field && self.decision(owner, pc) == Some(ResumeArg::FieldLoad) {
                        arg = ResumeArg::FieldLoad;
                        break 'machine;
                    }
                    let asked = ctx.clone();
                    // We need these HashKeys to not have a lifetime, so that they can be
                    // captured by the generator: we only ever store the generator in the
                    // LClosure they came from, which is 'src 'lifetime, and so this is safe.
                    let k_val: &LConstant<'static, 'static> = unsafe { core::mem::transmute(k_val) };
                    // At the field's index for its slot, which every path through the code
                    // gives it, if no other hash key is there; else at a free one, or a new one.
                    // See Note [Field types].
                    let href;
                    let fixed = self.key_index(&ctx, place, k_val);
                    let orphan = ctx.hkeys.iter().enumerate().position(|(_, hkey)| hkey.orphan());
                    if let Some(i) = fixed.filter(|&i| ctx.hkeys.get(i).is_none_or(|hkey| hkey.orphan())) {
                        href = HashRef(i as u8);
                        let ctx = Rc::make_mut(&mut ctx);
                        while ctx.hkeys.len() <= i {
                            Rc::make_mut(&mut ctx.hkeys).push(HashKey { idx: OUTER, ..HashKey::new(OUTER, k_val.clone()) });
                        }
                        Rc::make_mut(&mut ctx.hkeys)[i] = HashKey::new(place, k_val.clone());
                    } else if let Some(i) = orphan {
                        href = HashRef(i as u8);
                        let ctx = Rc::make_mut(&mut ctx);
                        Rc::make_mut(&mut ctx.hkeys)[i] = HashKey::new(place, k_val.clone());
                    } else {
                        warn!("allocating new hkey for {:?} {:?}", place, &k_val);
                        let hr: u8 = ctx.hkeys.len().try_into().expect("too many hrefs");
                        href = HashRef(hr);
                        let hkey = HashKey::new(place, k_val.clone());
                        #[cfg(debug_assertions)]
                        assert_eq!(ctx.hkeys.iter().filter(|exist| **exist == hkey).next(), None);
                        Rc::make_mut(&mut Rc::make_mut(&mut ctx).hkeys).push(hkey);
                    }
                    #[cfg(feature = "tracing")]
                    {
                        static ORIGINS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
                        let origin = ORIGINS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        Rc::make_mut(&mut Rc::make_mut(&mut ctx).hkeys)[href.0 as usize].origin = origin;
                        let inline = self.traced_inline(&ctx);
                        let key = match k_val {
                            crate::chunk::Constant::String(s) => String::from_utf8_lossy(s.as_bytes()).into_owned(),
                            other => format!("{other:?}"),
                        };
                        crate::tracing::instant("spec", "hkey_new", &[
                            ("origin", origin.into()),
                            ("line", self.traced_line(owner).into()),
                            ("pc", pc.0.into()),
                            ("block", block_id.0.into()),
                            ("key", key.as_str().into()),
                            ("inline", inline.as_str().into()),
                            ("load", (field as u64).into()),
                        ]);
                    }
                    self.end_block(block_id);
                    if field {
                        let made = self.origin(block_id, coro.clone(), pc, asked);
                        Rc::make_mut(&mut Rc::make_mut(&mut ctx).hkeys)[href.0 as usize].made = FieldOrigins(Some(Rc::new(TLCell::new(vec![made]))));
                    }
                    let thunk_coro = coro.clone();
                    let thunk_ctx = ctx.clone();
                    let witness = Residual::Thunk(self.make_href_thunk(block_id, thunk_coro, place, href.clone(), pc, thunk_ctx.clone(), true, chains, None, thunk_ctx));
                    self.blocks[block_id.0].instructions.push(witness);
                    return None;
                },
                CoroutineState::Yielded(YieldOp::MetaKey(slot, event)) => {
                    // Found as the code runs, which interns the event's name.
                    let thunk = Residual::Thunk(self.make_metamethod_thunk(block_id, coro.clone(), slot, event, pc, ctx.clone(), true, false));
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(thunk);
                    return None;
                },
                CoroutineState::Yielded(YieldOp::Reserve(slots)) => {
                    let from = unsafe { (*self.proto).max_stack } as usize;
                    // Room in the frame already: the slots are known now, as a thunk would find them.
                    let (outermost, end) = self.reserved_end(&ctx, slots);
                    if unsafe { (*outermost).frame_size.get() } >= end {
                        reserve(&mut ctx, from, slots);
                        pc = pc.next_true();
                        arg = ResumeArg::Integer(from as i32);
                        break 'machine;
                    }
                    let thunk = Residual::Thunk(self.make_reserve_thunk(block_id, coro.clone(), slots, pc, ctx.clone()));
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(thunk);
                    return None;
                },
                CoroutineState::Yielded(YieldOp::Release(from)) => {
                    let ctx = Rc::make_mut(&mut ctx);
                    for slot in from..ctx.types.len() {
                        ctx.effect(Effect::Write(slot));
                    }
                    ctx.types.truncate(from);
                    ctx.values.release(from);
                },
                CoroutineState::Yielded(YieldOp::GuardRk(rk, ref expected)) => {
                    let proto = self.proto;
                    if (rk & 0x100)!=0 {
                        let r_const = rk & (0xff);
                        let ty = constant_ctype_for(unsafe { &(&(*proto).constants.items)[r_const as usize] }, &CType::Type(*expected));
                        debug!("GuardRk constant {:?} {:?}", ty, expected);
                        // Constants always have known types
                        if CType::Type(*expected).accepts(&ty) {
                            pc = pc.next_true();
                            arg = ResumeArg::MatchedConst(r_const);
                        } else {
                            pc = pc.next_false();
                            arg = ResumeArg::Failed;
                        }
                        break 'machine;
                    } else {
                        debug!("GuardRk dynamic {:?} {:?}", rk, expected);
                        state = CoroutineState::Yielded(YieldOp::Guard(rk as usize, expected.clone()));
                        continue 'machine;
                    }
                },
                CoroutineState::Yielded(YieldOp::GuardCType(rk, ref expected)) => {
                    let known = if (rk & 0x100) != 0 {
                        let proto = self.proto;
                        constant_ctype_for(unsafe { &(&(*proto).constants.items)[rk & 0xff] }, expected)
                    } else {
                        ctx.types[rk].clone()
                    };
                    // Known if `known` is `expected` or below it, or can't be: else
                    // found out at runtime.
                    if expected.accepts(&known) || !known.accepts(expected) {
                        (pc, arg) = navigate(pc, expected, &known);
                        if (rk & 0x100) != 0 && arg == ResumeArg::Matched {
                            arg = ResumeArg::MatchedConst(rk & 0xff);
                        }
                    } else {
                        // See Note [Widening].
                        Rc::make_mut(&mut ctx).used(rk);
                        let thunk = Residual::Thunk(self.make_discovery_thunk(block_id, coro.clone(), rk, expected.clone(), None, pc, ctx.clone(), true, 0));
                        self.end_block(block_id);
                        self.blocks[block_id.0].instructions.push(thunk);
                        return None;
                    }
                },
                CoroutineState::Yielded(YieldOp::FieldKey(place, key)) => {
                    let proto = self.proto;
                    let key: LConstant<'static, 'static> = unsafe { core::mem::transmute((&(*proto).constants.items)[key & 0xff].clone()) };
                    let thunk = Residual::Thunk(self.make_field_thunk(block_id, coro.clone(), place, key, pc, ctx.clone()));
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(thunk);
                    return None;
                },
                CoroutineState::Yielded(YieldOp::Encoding(_)) if let Some(how) = self.decision(owner, pc) => {
                    arg = how;
                },
                CoroutineState::Yielded(YieldOp::Encoding(fits)) => {
                    // Decided by its operands the first time it runs. See Note [Optimistic ops].
                    let thunk = Residual::Thunk(self.make_encoding_thunk(block_id, coro.clone(), pc, ctx.clone(), fits));
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(thunk);
                    return None;
                },
                CoroutineState::Yielded(YieldOp::Created(_slot)) => {
                    #[cfg(feature = "watchpoints")]
                    Rc::make_mut(&mut ctx).values.learn(Loc::root(Root::Slot(_slot as u16)), Known::Unwatched);
                },
                CoroutineState::Yielded(YieldOp::Quotient(slot, of, by)) => {
                    Rc::make_mut(&mut ctx).values.link(Loc::root(Root::Slot(slot as u16)), Label::Quotient(by), Loc::root(Root::Slot(of as u16)));
                },
                CoroutineState::Yielded(YieldOp::QuotientOf(slot)) => {
                    arg = ctx.quotient(slot).map_or(ResumeArg::Failed, |(of, by)| ResumeArg::Quotient(of, by));
                },
                // A slot holding what a move into it would: the move is nothing.
                CoroutineState::Yielded(YieldOp::HoldsValue(dest, src)) => {
                    let holds = dest == src || ctx.values.members(Loc::root(Root::Slot(src as u16))).contains(&Root::Slot(dest as u16));
                    arg = if holds { ResumeArg::Matched } else { ResumeArg::Failed };
                },
                // The closure an inlined call whose frame isn't made calls, if known. See Note
                // [Inlined frames].
                CoroutineState::Yielded(YieldOp::Reach(root)) => {
                    arg = ResumeArg::Reach(ctx.reach(Loc::root(root)));
                },
                CoroutineState::Yielded(yielded @ (YieldOp::OptimisticExec(_) | YieldOp::OptimisticEmit(_))) => {
                    if let YieldOp::OptimisticExec(op) = &yielded && op.closure() {
                        self.observe(owner, &mut block_id, &mut ctx, pc.0, "OptimisticExec");
                    }
                    let (operands, accesses, residual): (SmallVec<[usize; 4]>, _, _) = match yielded {
                        YieldOp::OptimisticExec(op) => (op.operands().into(), op.accesses(), Residual::ExecWindow(op)),
                        YieldOp::OptimisticEmit(op) => (op.operands().into(), op.accesses(), Residual::Emit(op)),
                        _ => unreachable!(),
                    };
                    // Its outputs are written whichever path it takes. See Note [Optimistic ops].
                    for (&slot, access) in operands.iter().zip(accesses) {
                        if access.writes() {
                            Rc::make_mut(&mut ctx).effect(Effect::Write(slot));
                        }
                    }
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(residual);
                    let hot = self.subblock(owner, pc.next_true(), ctx.clone(), coro.clone(), ResumeArg::Matched);
                    let cold = self.new_block(pc.0);
                    // Its overflow rebuilds it from where its encoding was asked. See Note
                    // [Optimistic ops].
                    let asked = self.encoding.take();
                    let side = self.make_overflow_thunk(cold, coro.clone(), pc.next_false(), ctx.clone(), asked);
                    self.blocks[cold.0].instructions.push(Residual::Thunk(side));
                    self.blocks[block_id.0].instructions.push(Residual::Branch { hot, cold });
                    return None;
                },
                CoroutineState::Yielded(YieldOp::NativeWindowArgs(a, b, c)) => {
                    arg = match native_window(&ctx, a, b, c) {
                        Some((end, op)) => ResumeArg::WindowArgs(end, op.args.clone()),
                        None => ResumeArg::Failed,
                    };
                },
                CoroutineState::Yielded(YieldOp::Decided(passed)) => {
                    (pc, arg) = if passed { (pc.next_true(), ResumeArg::Matched) } else { (pc.next_false(), ResumeArg::Failed) };
                },
                CoroutineState::Yielded(YieldOp::Promote(slot)) => match ctx.constant(slot) {
                    Some(value) if self.promotes(pc.0, value) => {
                        ctx.rely(owner, slot);
                        Rc::make_mut(&mut ctx).promote(pc.0, value);
                        pc = pc.next_true();
                        arg = ResumeArg::Integer(value);
                    }
                    Some(_) => {
                        pc = pc.next_false();
                        arg = ResumeArg::Failed;
                    }
                    None if self.promoted.get(&(self.proto, pc.0)).is_some_and(|values| values.len() >= PROMOTE_SITE_VALUES) => {
                        pc = pc.next_false();
                        arg = ResumeArg::Failed;
                    }
                    None => {
                        let thunk = Residual::Thunk(self.make_promote_thunk(block_id, coro.clone(), slot, pc, ctx.clone()));
                        self.end_block(block_id);
                        self.blocks[block_id.0].instructions.push(thunk);
                        return None;
                    }
                },
                CoroutineState::Yielded(YieldOp::GuardDynamic(test)) => {
                    assert!(test.accesses().iter().all(|access| *access == Access::Read), "{}: a guard's test has no outputs", test.name());
                    if cfg!(feature = "no_dynamic_guards") {
                        pc = pc.next_false();
                        arg = ResumeArg::Failed;
                    } else {
                        // Its thunk lays out the guard.
                        if test.closure() {
                            self.observe(owner, &mut block_id, &mut ctx, pc.0, "GuardDynamic");
                        }
                        let thunk = Residual::Thunk(self.make_dynamic_thunk(block_id, coro.clone(), test, pc, ctx.clone()));
                        self.end_block(block_id);
                        self.blocks[block_id.0].instructions.push(thunk);
                        return None;
                    }
                },
                CoroutineState::Yielded(YieldOp::Watching(slot, _)) if ctx.values.fact(Loc::root(Root::Slot(slot as u16)), WATCHED).is_some() => {
                    pc = pc.next_true();
                    arg = ResumeArg::Matched;
                },
                CoroutineState::Yielded(YieldOp::Watching(slot, freezes)) => {
                    if freezes {
                        Rc::make_mut(&mut ctx).effect(Effect::Watch);
                        // See Note [Call effects].
                        self.join_effects(owner, Effects::WATCH);
                    }
                    let thunk = self.make_watch_thunk(block_id, coro.clone(), slot, pc, ctx.clone(), true, freezes);
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(Residual::Thunk(thunk));
                    return None;
                },
                CoroutineState::Yielded(YieldOp::FrozenElement(table, key)) => {
                    arg = self.frozen_element(owner, &ctx, table, key).unwrap_or(ResumeArg::Failed);
                },
                CoroutineState::Yielded(YieldOp::Discovered(slot, bits, ctype, constant)) => {
                    let ctx = Rc::make_mut(&mut ctx);
                    ctx.set_types(owner, vec![(slot, ctype)], &self.single_use);
                    let at = Loc::root(Root::Slot(slot as u16));
                    if let Some(value) = constant {
                        ctx.values.learn(at, Known::Constant { value, origins: None });
                    }
                    ctx.values.learn(at, Known::Value(bits));
                },
                CoroutineState::Yielded(YieldOp::KnownInteger(slot)) => {
                    arg = match ctx.constant(slot) {
                        Some(value) => {
                            ctx.rely(owner, slot);
                            ResumeArg::Integer(value)
                        }
                        None => ResumeArg::Failed,
                    };
                },
                CoroutineState::Yielded(YieldOp::ValueOf(slot)) => {
                    arg = match ctx.values.fact(Loc::root(Root::Slot(slot as u16)), VALUE) {
                        Some(&Known::Value(bits)) => ResumeArg::Boxed(bits),
                        _ => ResumeArg::Failed,
                    };
                },
                // A table known unwatched is checked no more, and without watchpoints none is
                // watched. See Note [Watched tables].
                #[cfg(not(feature = "watchpoints"))]
                CoroutineState::Yielded(YieldOp::Trip(_)) => {
                    pc = pc.next_true();
                    arg = ResumeArg::Matched;
                },
                #[cfg(feature = "watchpoints")]
                CoroutineState::Yielded(YieldOp::Trip(Some(slot))) if ctx.values.fact(Loc::root(Root::Slot(slot as u16)), UNWATCHED).is_some() => {
                    pc = pc.next_true();
                    arg = ResumeArg::Matched;
                },
                #[cfg(feature = "watchpoints")]
                CoroutineState::Yielded(YieldOp::Trip(of)) => {
                    // Its cold way, the table watched, goes on knowing no element. See Note
                    // [Watched tables].
                    let check: Rc<dyn Window> = match of {
                        Some(slot) => Rc::new(TripCheck::new(&[slot])),
                        None => Rc::new(TripCheckGlobal::new(&[])),
                    };
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(Residual::ExecWindow(check));
                    let mut passed = (*ctx).clone();
                    if let Some(slot) = of {
                        passed.values.learn(Loc::root(Root::Slot(slot as u16)), Known::Unwatched);
                    }
                    let hot = self.subblock(owner, pc.next_true(), Rc::new(passed), coro.clone(), ResumeArg::Matched);
                    let cold = self.new_block(pc.0);
                    let mut unwatched = (*ctx).clone();
                    unwatched.effect(Effect::Trip);
                    let side = self.make_side_thunk(cold, coro.clone(), pc.next_false(), Rc::new(unwatched), ResumeArg::Matched);
                    self.blocks[cold.0].instructions.extend([Residual::Tripped(of), Residual::Thunk(side)]);
                    self.blocks[block_id.0].instructions.push(Residual::Branch { hot, cold });
                    return None;
                },
                CoroutineState::Yielded(YieldOp::Learn(slot)) => {
                    let thunk = self.make_learn_thunk(block_id, coro.clone(), slot, pc, ctx.clone());
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(Residual::Thunk(thunk));
                    return None;
                },
                CoroutineState::Yielded(YieldOp::LearnKind(slot)) => {
                    if ctx.kind(Root::Slot(slot as u16)).is_some() {
                        pc = pc.next_true();
                        arg = ResumeArg::Matched;
                    } else {
                        let thunk = self.make_learn_kind_thunk(block_id, coro.clone(), slot, pc, ctx.clone());
                        self.end_block(block_id);
                        self.blocks[block_id.0].instructions.push(Residual::Thunk(thunk));
                        return None;
                    }
                },
                CoroutineState::Yielded(YieldOp::Guard(idx, expected)) => {
                    debug!("guard {:?} == {:?}", ctx.types[idx], expected);
                    let ctype = &ctx.types[idx];
                    let expected_ctype = CType::Type(expected);

                    if expected_ctype.accepts(ctype) {
                        // Statically true: pump the success path
                        pc = pc.next_true();
                        arg = ResumeArg::Matched;
                    }
                    else if !ctype.accepts(&expected_ctype) {
                        // Statically false: pump the fail path
                        pc = pc.next_false();
                        arg = ResumeArg::Failed;
                    } else {
                        // Dynamic branch: create a thunk that will discovery the type of the
                        // guarded value when forced, and fork the coroutine for the observed case.
                        // See Note [Widening].
                        Rc::make_mut(&mut ctx).used(idx);
                        let thunk_coro = coro.clone();
                        let thunk_ctx = ctx.clone();
                        debug!("emitting discovery thunk");
                        let thunk = Residual::Thunk(self.make_discovery_thunk(block_id, thunk_coro, idx, CType::Type(expected), None, pc, thunk_ctx, true, 0));
                        self.end_block(block_id);
                        self.blocks[block_id.0].instructions.push(thunk);
                        return None;
                    }
                }
                CoroutineState::Yielded(YieldOp::Exec(func)) => {
                    match &func.writes {
                        Some(slots) => for &slot in slots {
                            Rc::make_mut(&mut ctx).effect(Effect::Write(slot));
                        },
                        None => Rc::make_mut(&mut ctx).effect(Effect::WriteAny),
                    }
                    if func.frame {
                        self.observe(owner, &mut block_id, &mut ctx, pc.0, func.name);
                    }
                    self.blocks[block_id.0].instructions.push(Residual::Exec(func));
                },
                CoroutineState::Yielded(YieldOp::ExecWindow(w)) => {
                    // See Note [Window memory].
                    let w = match w.cells() {
                        Some(_) if !ctx.inline.is_empty() => w.with_apart(apart_below(&ctx)),
                        _ => w,
                    };
                    if w.closure() {
                        self.observe(owner, &mut block_id, &mut ctx, pc.0, w.name());
                    }
                    for (&slot, access) in w.operands().iter().zip(w.accesses()) {
                        if access.writes() {
                            Rc::make_mut(&mut ctx).effect(Effect::Write(slot));
                        }
                    }
                    self.blocks[block_id.0].instructions.push(Residual::ExecWindow(w));
                },
                CoroutineState::Yielded(YieldOp::Emit(op)) => {
                    for (&slot, access) in op.operands().iter().zip(op.accesses()) {
                        if access.writes() {
                            Rc::make_mut(&mut ctx).effect(Effect::Write(slot));
                        }
                    }
                    self.blocks[block_id.0].instructions.push(Residual::Emit(op));
                },
                CoroutineState::Yielded(YieldOp::NativeCall { nf, a, b, c }) => {
                    self.observe(owner, &mut block_id, &mut ctx, pc.0, "NativeCall");
                    self.blocks[block_id.0].instructions.push(Residual::NativeCall { nf: nf.native(), a: a as u16, b: b as u16, c: c as u16 });
                    // A native may allocate (a table, a string).
                    self.blocks[block_id.0].allocates = true;
                    // See Note [Call effects].
                    if !nf.is_pure() {
                        Effects::OPAQUE.apply(owner, Rc::make_mut(&mut ctx), &captured_slots(unsafe { &*self.proto }), &self.single_use);
                        self.join_effects(owner, Effects::OPAQUE);
                    }
                    // Its results, and its frame above them, overwrote every register from `a` on.
                    let clobbered: Vec<(usize, CType)> = (a..ctx.types.len()).map(|idx| (idx, CType::Unknown)).collect();
                    for &(idx, _) in &clobbered {
                        Rc::make_mut(&mut ctx).effect(Effect::Write(idx));
                    }
                    Rc::make_mut(&mut ctx).set_types(owner, clobbered, &self.single_use);
                    Rc::make_mut(&mut ctx).top = None;
                },
                CoroutineState::Yielded(YieldOp::Captures(closure, upvalues)) => {
                    // See Note [Upvalue paths].
                    let ctx = Rc::make_mut(&mut ctx);
                    for (n, (from, index)) in upvalues.into_iter().enumerate() {
                        let at = Loc::root(Root::Slot(closure as u16));
                        if from == Opcode::MOVE {
                            ctx.values.alias(at, Label::Upvalue(n as u8), index as u16);
                        } else {
                            ctx.values.link(at, Label::Upvalue(n as u8), Loc::root(Root::Upvalue(index as u8)));
                        }
                    }
                },
                CoroutineState::Yielded(YieldOp::Close(from)) => {
                    let ctx = Rc::make_mut(&mut ctx);
                    ctx.values = ctx.closing(from);
                },
                CoroutineState::Yielded(YieldOp::Copy(dest, src)) => {
                    // A copy's class tells more than its slots' type only of a value that can
                    // have fields or a kind, or is a known constant. See Note [Value classes].
                    let plain = matches!(ctx.slot(src), CType::Number | CType::Type(LType::Nil | LType::Bool | LType::String | LType::Integer | LType::Double));
                    if dest != src && (!plain || ctx.constant(src).is_some()) {
                        Rc::make_mut(&mut ctx).values.assign(Root::Slot(dest as u16), Loc::root(Root::Slot(src as u16)));
                    }
                    // A copy of a table is checked where the table is.
                    if dest != src && ctx.hkeys.iter().any(|hkey| hkey.checked(src) != hkey.checked(dest)) {
                        for hkey in Rc::make_mut(&mut Rc::make_mut(&mut ctx).hkeys) {
                            if hkey.checked(src) {
                                hkey.check(dest);
                            } else {
                                hkey.hazards.remove(dest);
                            }
                        }
                    }
                },
                CoroutineState::Yielded(YieldOp::UpvalueHolds(upvalue, slot)) => {
                    // See Note [Upvalue paths].
                    let ctx = Rc::make_mut(&mut ctx);
                    let at = Loc::root(Root::Upvalue(upvalue as u8));
                    ctx.values.assign(Root::Upvalue(upvalue as u8), Loc::root(Root::Slot(slot as u16)));
                    if let Some(ctype) = ctx.value_type(slot) {
                        ctx.values.learn(at, Known::Type(ctype));
                    }
                },
                CoroutineState::Yielded(YieldOp::CellHolds(cell, slot)) => {
                    Rc::make_mut(&mut ctx).values.assign(Root::Cell(cell as u8), Loc::root(Root::Slot(slot as u16)));
                },
                CoroutineState::Yielded(YieldOp::Effect(effect)) => {
                    Rc::make_mut(&mut ctx).effect(effect);
                    // See Note [Call effects].
                    self.join_effects(owner, Effects::of(effect));
                },
                CoroutineState::Yielded(YieldOp::ArrayKind(table)) => {
                    arg = match ctx.array_kind(table) {
                        Some(kind) => ResumeArg::Type(kind.ctype()),
                        None => ResumeArg::Failed,
                    };
                },
                CoroutineState::Yielded(YieldOp::IsElementOf(slot, table)) => {
                    // The table in slot `table`, wherever else it is.
                    let path = [Label::ElementOf];
                    let loaded = ctx.values.same(Loc { root: Root::Slot(slot as u16), path: &path }, Loc::root(Root::Slot(table as u16)));
                    arg = if loaded { ResumeArg::Matched } else { ResumeArg::Failed };
                },
                // The running closure's own upvalue, which a guard can read the table of;
                // through the slot, a kind found out is the upvalue's too (`learn_kind`).
                CoroutineState::Yielded(YieldOp::Subject(slot)) => {
                    // Another place than the slot survives a load into the slot.
                    let own = Root::Slot(slot as u16);
                    let other = || ctx.values.members(Loc::root(own)).into_iter().find(|&root| root != own);
                    arg = ResumeArg::Subject(ctx.holds(slot).map(Root::Upvalue).or_else(other).unwrap_or(own));
                },
                CoroutineState::Yielded(YieldOp::ArrayType(slot, table)) => {
                    let kind = ctx.kind(table);
                    let ctx = Rc::make_mut(&mut ctx);
                    ctx.set_types(owner, vec![(slot, kind.map_or(CType::Unknown, Kind::ctype))], &self.single_use);
                    // A load into its table's slot has overwritten the table there.
                    if kind.is_none() && table != Root::Slot(slot as u16) {
                        ctx.values.link(Loc::root(Root::Slot(slot as u16)), Label::ElementOf, Loc::root(table));
                    }
                },
                CoroutineState::Yielded(YieldOp::FieldType(slot, href)) => {
                    let known = ctx.hkeys[href.0 as usize].known_type.clone().expect("a live hash key");
                    // A nil field's load is its `__index`'s, of any type. See Note [Table
                    // metatables].
                    let known = match known {
                        CType::Type(LType::Nil) => CType::Unknown,
                        known => known,
                    };
                    Rc::make_mut(&mut ctx).set_types(owner, vec![(slot, known.clone())], &self.single_use);
                    // The slot holds the field's value, and the field's array kind is its. See
                    // Note [Field facts].
                    // Only for a value that can be a table or a function: what a slot holding any
                    // other learns, its type tells already.
                    let object = matches!(known, CType::Unknown | CType::Type(LType::Table | LType::Userdata | LType::Closure));
                    if object && let Some((table, name)) = ctx.field_of(href) {
                        Rc::make_mut(&mut ctx).loaded(slot, Root::Slot(table), &[Label::Field(name)]);
                    }
                    // A number's encoding is found where it's used. See Note [Field types].
                    if known != CType::Unknown {
                        (pc, arg) = navigate(pc, &CType::Unknown, &known);
                    } else {
                        // Record the type on the hash key too, unless the load overwrote
                        // the table's register and dropped its hash keys.
                        let live = ctx.types.iter().any(|ctype| matches!(ctype, CType::Shape(_, hrefs) if hrefs.contains(&href)));
                        let thunk = Residual::Thunk(self.make_discovery_thunk(block_id, coro.clone(), slot, CType::Unknown, live.then_some(href), pc, ctx.clone(), true, 0));
                        self.end_block(block_id);
                        self.blocks[block_id.0].instructions.push(thunk);
                        return None;
                    }
                },
                CoroutineState::Yielded(YieldOp::UpvalueCell(upvalue)) => {
                    arg = match ctx.upvalue_cell(upvalue) {
                        Some(cell) => ResumeArg::Cell(cell, ctx.cell_filled(upvalue)),
                        None => ResumeArg::Failed,
                    };
                },
                CoroutineState::Yielded(YieldOp::LoadUpvalue(slot, upvalue)) => {
                    // See Note [Fragile information].
                    let known = ctx.upvalue(upvalue).cloned();
                    // What the context assumes the slot holds: debug builds check it does. See
                    // Note [Fragile information].
                    #[cfg(debug_assertions)]
                    match &known {
                        Some(CType::NativeFunction(nf)) => {
                            windowed!(CheckNative, [native: usize], [], |owner, state, base| (value) {
                                let LValue::NClosure(nf) = value.unbox() else { panic!("fragile information: a native was assumed, {:?} found", value) };
                                assert_eq!(nf.get_ptr() as usize, native, "fragile information: another native was assumed");
                            });
                            self.blocks[block_id.0].instructions.push(Residual::ExecWindow(Rc::new(CheckNative::new(nf.get_ptr() as usize, &[slot]))));
                        },
                        Some(CType::LuaFunction(proto)) => {
                            windowed!(reads CheckLua, [proto: usize], [], |owner, state, base| (value) {
                                let LValue::LClosure(clos) = value.unbox() else { panic!("fragile information: a Lua function was assumed, {:?} found", value) };
                                assert_eq!(clos.ro(owner).prototype as usize, proto, "fragile information: another Lua function was assumed");
                            });
                            let proto = *proto as usize;
                            self.blocks[block_id.0].instructions.push(Residual::ExecWindow(Rc::new(CheckLua::new(proto, &[slot]))));
                        },
                        Some(CType::Type(ty)) => {
                            windowed!(CheckType, [ty: LType], [], |owner, state, base| (value) {
                                assert_eq!(value.unbox().typeof_(), ty, "fragile information: another type was assumed");
                            });
                            self.blocks[block_id.0].instructions.push(Residual::ExecWindow(Rc::new(CheckType::new(*ty, &[slot]))));
                        },
                        _ => {},
                    }
                    let ctx = Rc::make_mut(&mut ctx);
                    ctx.set_types(owner, vec![(slot, known.unwrap_or(CType::Unknown))], &self.single_use);
                    // The slot holds the upvalue's value, and what is known of it. See Note
                    // [Upvalue paths].
                    ctx.values.assign(Root::Slot(slot as u16), Loc::root(Root::Upvalue(upvalue as u8)));
                },
                CoroutineState::Yielded(YieldOp::CollectGarbage) => {
                    self.blocks[block_id.0].allocates = true;
                },
                CoroutineState::Yielded(YieldOp::Select(targets)) => {
                    let targets = targets.into_iter().map(|(name, target)| (name, self.edge(owner, &ctx, target))).collect();
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(Residual::Select(targets));
                    return None;
                },
                CoroutineState::Yielded(op @ (YieldOp::Call(_) | YieldOp::CallResume(_))) => {
                    let (target, resumes) = match op {
                        YieldOp::Call(target) => (target, false),
                        YieldOp::CallResume(target) => (target, true),
                        _ => unreachable!(),
                    };
                    let id;
                    match target {
                        CallTarget::Concrete(target) => {
                            // TODO: suspend coro so that it can be resumed after the target returns to
                            // compile the continuation
                            panic!();
                            if let Some(exists) = self.find(owner, SubPc::new(target), &ctx) {
                                id = exists;
                            } else {
                                debug!("compiling fresh callsite {} {:?}", target, ctx);
                                id = self.block(owner, target, ctx);
                            }
                        },
                        CallTarget::Dynamic(a, b, c) => {
                            // The result's type, if known. A window op's has one; it and a pure
                            // native's call have no effects. See Note [Library natives].
                            let mut result = None;
                            let mut pure = false;
                            settle(&mut ctx);
                            let calling = ctx.clone();
                            // A protected call's is laid out by the call thunk, which
                            // needs a continuation for it to unwind to. See Note [Errors].
                            let native = matches!(&ctx.types[a], CType::NativeFunction(nf) if !nf.is_protected_call());
                            // A native with a generator is compiled by it, as an opcode is. See Note
                            // [Native generators].
                            if native && !resumes && let CType::NativeFunction(nf) = &ctx.types[a] && let Some(generator) = nf.generator() {
                                coro = generator(*nf, a, b, c);
                                arg = ResumeArg::Start;
                                break 'machine;
                            }
                            if native && let CType::NativeFunction(nf) = &ctx.types[a] {
                                // A native runs as a window op if we have one, and we have all of its
                                // arguments of the type it assumes. It gives one result, even with
                                // C = 0.
                                // See Note [Native windows].
                                if let Some(op) = windowed_call(&ctx, a, b, c) {
                                    Rc::make_mut(&mut ctx).effect(Effect::Write(a));
                                    self.blocks[block_id.0].instructions.push(Residual::ExecWindow(op.window));
                                    if c == 0 {
                                        self.blocks[block_id.0].instructions.push(Residual::ExecWindow(Rc::new(SetTop::new(a + 1, &[]))));
                                    }
                                    result = Some(op.result);
                                    pure = true;
                                } else {
                                    let (call, is_pure) = (nf.native(), nf.is_pure());
                                    let declared = declared_result(nf, &ctx, a, b);
                                    self.observe(owner, &mut block_id, &mut ctx, pc.0, "NativeCall");
                                    self.blocks[block_id.0].instructions.push(Residual::NativeCall {
                                        nf: call, a: a as u16, b: b as u16, c: c as u16
                                    });
                                    // A native may allocate (a table, a string).
                                    self.blocks[block_id.0].allocates = true;
                                    pure = is_pure;
                                    result = declared;
                                    // See Note [Call effects].
                                    if !pure {
                                        self.join_effects(owner, Effects::OPAQUE);
                                    }
                                }
                            }
                            // Any other call may run a closure, which reads and writes the
                            // slots it captured. See Note [Captured slots].
                            let captured = if !pure {
                                captured_slots(unsafe { &*self.proto })
                            } else {
                                vec![]
                            };
                            // For a Lua callee's continuation, which applies only what the
                            // callee's effects falsify: the context before the call, but for
                            // the callee's frame, from `a` on. See Note [Call effects].
                            let before = (!native).then(|| before_call(owner, &ctx, &captured, a, &self.single_use));
                            if !pure {
                                // An unknown call may invalidate any fragile information.
                                // See Note [Fragile information].
                                Rc::make_mut(&mut ctx).effect(Effect::Opaque);
                                // The callee may write any table, including the
                                // environment, so every witness must recheck its epoch.
                                Rc::make_mut(&mut ctx).set_hazards(None, None);
                            }
                            // The results, and the callee's frame above them, overwrote
                            // every register from `a` on: their types are unknown.
                            // TODO: compile a type specialized thunk instead? is that better?
                            let clobbered: Vec<(usize, CType)> = (a..ctx.types.len())
                                .chain(captured.into_iter().filter(|&slot| slot < a))
                                .map(|idx| (idx, CType::Unknown))
                                .collect();
                            // And the facts about them. See Note [Fragile information].
                            for &(idx, _) in &clobbered {
                                Rc::make_mut(&mut ctx).effect(Effect::Write(idx));
                            }
                            Rc::make_mut(&mut ctx).set_types(owner, clobbered, &self.single_use);
                            if let Some(result) = &result {
                                // We know the type of the result, so can use it in our static
                                // context.
                                Rc::make_mut(&mut ctx).types[a] = result.clone();
                            }
                            Rc::make_mut(&mut ctx).top = (result.is_some() && c == 0).then_some(a + 1);
                            // The call's results arriving steps the `SubPc`, whichever
                            // function it calls. See Note [Subblocks].
                            if native {
                                if resumes {
                                    pc = pc.next_true();
                                    break 'machine;
                                }
                                return Some((pc.0 + 1, ctx, ResumeArg::Start, block_id));
                            }
                            // In a version of the call's point, for the context at the call. See
                            // Note [Call sites].
                            let found = self.versions.get(&self.proto).unwrap().get(&(pc, calling.clone())).copied();
                            let call_block = match found {
                                Some(call_block) if call_block != block_id => {
                                    self.end_block(block_id);
                                    self.blocks[block_id.0].instructions.push(Residual::Jump(call_block));
                                    return None;
                                },
                                Some(call_block) => call_block,
                                None => {
                                    let call_block = self.new_block(pc.0);
                                    self.blocks[call_block.0].context = Some(calling.clone());
                                    self.versions.get_mut(&self.proto).unwrap().insert((pc, calling.clone()), call_block);
                                    #[cfg(feature = "tracing")]
                                    {
                                        let context = calling.tostring(owner);
                                        let inline = self.traced_inline(&calling);
                                        crate::tracing::instant("spec", "block", &[
                                            ("block", call_block.0.into()),
                                            ("line", self.traced_line(owner).into()),
                                            ("pc", pc.0.into()),
                                            ("context", context.as_str().into()),
                                            ("inline", inline.as_str().into()),
                                        ]);
                                    }
                                    self.end_block(block_id);
                                    self.blocks[block_id.0].instructions.push(Residual::Jump(call_block));
                                    call_block
                                },
                            };
                            // Any other call ends its block in a thunk laying out the call
                            // for the function it finds, the code after it a version of
                            // its own. See Note [Call sites].
                            let (after, continuation) = if resumes {
                                // The generator, suspended at the call, for its returns. See Note
                                // [Call continuations].
                                let at = pc.next_true();
                                let suspended = coro.clone();
                                let rest = Rest::Resume(at, Rc::new(move |vm: &mut Specializer, owner: &mut Owner, ctx: Rc<Context>| {
                                    vm.subblock(owner, at, ctx, suspended.clone(), ResumeArg::Start)
                                }));
                                let continuation = before.filter(|_| INLINE_RESUMES).map(|(before, captured)| (before, captured, rest));
                                (After::Block(self.subblock(owner, at, ctx, coro.clone(), ResumeArg::Start)), continuation)
                            } else {
                                // A Lua callee's return also chooses a version of its own. See
                                // Note [Call continuations].
                                let continuation = before.map(|(before, captured)| (before, captured, Rest::Next(pc.0 + 1)));
                                // Not `jumping`: the call overwrote only its frame, and the
                                // temporaries below it are often the next call's operands.
                                (After::Version(pc.0 + 1, ctx), continuation)
                            };
                            self.end_block(call_block);
                            let thunk = self.make_call_thunk(call_block, calling, pc, a, b, c, after, continuation, 0, true);
                            self.blocks[call_block.0].instructions.push(Residual::Thunk(thunk));
                            return None;
                        },
                    }
                },
                CoroutineState::Yielded(YieldOp::SetTypes(mut ty_effects)) => {
                    Rc::make_mut(&mut ctx).set_types(owner, ty_effects.drain(..).map(|(idx, ty)| (idx, CType::Type(ty))).collect(), &self.single_use)
                },
                CoroutineState::Yielded(YieldOp::GlobalCache(k)) => {
                    let proto = self.proto;
                    let key = LCanon::constant(unsafe { &(&(*proto).constants.items)[k] });
                    // A constant lives as long as its prototype, which the specializer's
                    // blocks do too.
                    let key: LCanon<'static, 'static> = unsafe { core::mem::transmute(key) };
                    let cache = Box::new(GlobalCache::new(key));
                    arg = ResumeArg::Cache(&*cache as *const GlobalCache);
                    self.global_caches.push(cache);
                },
                CoroutineState::Yielded(YieldOp::Hint(n)) => {
                    let hint = self.hints.entry((self.proto, pc.0, n)).or_insert_with(|| Box::new(Cell::new(usize::MAX)));
                    arg = ResumeArg::Hint(&**hint as *const Cell<usize>);
                },
                CoroutineState::Yielded(YieldOp::LoadGlobal(slot, k)) => {
                    let proto = self.proto;
                    if let crate::chunk::Constant::String(name) = unsafe { &(&(*proto).constants.items)[k] } {
                        Rc::make_mut(&mut ctx).loaded(slot, Root::Global(name_hash(name.as_bytes())), &[]);
                    }
                },
                CoroutineState::Yielded(YieldOp::SetKeyHazards(k)) => {
                    let proto = self.proto;
                    let key: &LConstant<'static, 'static> = unsafe { core::mem::transmute(&(&(*proto).constants.items)[k]) };
                    Rc::make_mut(&mut ctx).set_key_hazards(key);
                    // The global, and any field of its name, may hold another value now. See Note
                    // [Field facts].
                    if let crate::chunk::Constant::String(name) = key {
                        Rc::make_mut(&mut ctx).forget_named(Some(name_hash(name.as_bytes())));
                    }
                    // A store into the environment's hash part. See Note [Call effects].
                    self.join_effects(owner, Effects::HASH);
                },
                CoroutineState::Yielded(YieldOp::SetHazards(idx, href)) => {
                    Rc::make_mut(&mut ctx).set_hazards(idx, href);
                    // A store into a table's hash part. See Note [Call effects].
                    self.join_effects(owner, Effects::HASH);
                },
                CoroutineState::Yielded(YieldOp::Clobber(from)) => {
                    let clobbered = (from..ctx.types.len()).map(|idx| (idx, CType::Unknown)).collect();
                    Rc::make_mut(&mut ctx).set_types(owner, clobbered, &self.single_use);
                },
                CoroutineState::Yielded(YieldOp::WidenConstant(slot)) => {
                    if ctx.types.get(slot) == Some(&CType::Type(LType::Integer)) {
                        self.widen_constant(owner, &mut ctx, slot, block_id);
                    }
                },
                CoroutineState::Yielded(YieldOp::EncodeK(..)) if let Some(how) = self.decision(owner, pc) => {
                    arg = how;
                },
                CoroutineState::Yielded(YieldOp::EncodeK(_, k)) => {
                    let proto = self.proto;
                    if let crate::chunk::Constant::Number(n) = unsafe { &(&(*proto).constants.items)[k] } && is_integer(n.0) {
                        loading = Some(self.origin(block_id, coro.clone(), pc, ctx.clone()));
                    }
                },
                CoroutineState::Yielded(YieldOp::HoldsK(slot, k)) => {
                    let proto = self.proto;
                    if let crate::chunk::Constant::Number(n) = unsafe { &(&(*proto).constants.items)[k] } && is_integer(n.0) {
                        let origin = loading.take().expect("a constant's load yields EncodeK first");
                        Rc::make_mut(&mut ctx).values.learn(Loc::root(Root::Slot(slot as u16)), Known::Constant { value: n.0 as i32, origins: Some(Rc::new(TLCell::new(vec![origin]))) });
                    }
                },
                // Found out once run, when the code it is in is laid out. See `jit.versions` in
                // `library`.
                CoroutineState::Yielded(YieldOp::Versions) => {
                    let thunk = Residual::Thunk(self.make_versions_thunk(block_id, coro.clone(), pc, ctx.clone()));
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(thunk);
                    return None;
                },
                CoroutineState::Yielded(YieldOp::Narrow(slot)) => match ctx.types[slot].clone() {
                    CType::Type(LType::Integer) => {
                        // A whole constant used as an integer: kept one, and its fact had its
                        // use. See Note [Widening].
                        if let Some(value) = ctx.constant(slot) {
                            ctx.rely(owner, slot);
                            Rc::make_mut(&mut ctx).used(slot);
                        }
                        pc = pc.next_true();
                        arg = ResumeArg::Matched;
                    }
                    // Found out once forced. See Note [Narrowing].
                    CType::Type(LType::Double) => {
                        let thunk = Residual::Thunk(self.make_narrow_thunk(block_id, coro.clone(), slot, pc, ctx.clone()));
                        self.end_block(block_id);
                        self.blocks[block_id.0].instructions.push(thunk);
                        return None;
                    }
                    _ => {
                        pc = pc.next_false();
                        arg = ResumeArg::Failed;
                    }
                },
                CoroutineState::Yielded(YieldOp::SetCTypes(ty_effects)) => {
                    Rc::make_mut(&mut ctx).set_types(owner, ty_effects, &self.single_use)
                },
                CoroutineState::Yielded(YieldOp::GetBlock(dest_pc)) => {
                    // TODO: compiling the target here recurses, and potentially blows the
                    // stack; this should probably push a thunk which compiles the block
                    // instead of a jump
                    let jumping = self.jumping(owner, ctx.clone(), dest_pc);
                    arg = ResumeArg::BlockId(self.version(owner, dest_pc, jumping));
                },
                CoroutineState::Yielded(YieldOp::GetBlockKeeping(dest_pc, kept)) => {
                    // The register the jump's own instruction wrote, which the other way to the
                    // target holds the same type in. See Note [Jumped-to contexts].
                    let jumping = self.jumping_keeping(owner, ctx.clone(), dest_pc, Some(kept));
                    arg = ResumeArg::BlockId(self.version(owner, dest_pc, jumping));
                },
                CoroutineState::Yielded(YieldOp::Jump(dest_block)) => {
                    let dest_block = self.edge(owner, &ctx, dest_block);
                    self.end_block(block_id);
                    self.blocks[block_id.0].instructions.push(Residual::Jump(dest_block));
                    // If it was a jump, stop pumping the coroutine
                    return None;
                },
                CoroutineState::Complete(r) => {
                    return Some((pc.0 + 1, ctx, r, block_id));
                }
            } break 'machine; }
        }
    }

    pub fn run(&mut self, gc: GcCtx<'_>, owner: &mut Owner, mut id: BlockId, mut state: RunState<'src, 'intern>) -> (RunState<'src, 'intern>, FVec<LBoxed<'src, 'intern>>) {
        let mut off: usize = 0;
        // The block the loop last ran, and how many times over the edge from it to the next counts.
        // See Note [Edge counts].
        #[cfg(feature = "jit")]
        let (mut from, mut count_by) = (id, 1);
        debug!("run");
        // Republish on entry: `state` was moved into this frame (the caller's pointer is now
        // stale) and a JIT block can call a native before the first safepoint. See Note
        // [GC roots].
        gc.publish(&state, &*self);
        loop {
            #[cfg(feature = "gc_stress")]
            {
                // SAFETY: We have no unrooted variables or parameters.
                unsafe { gc.step(&state, &*self, owner); }
            }
            // See Note [Errors].
            if state.error.is_some() {
                (id, off) = (self.unwind(owner, &mut state), 0);
            }
            let block = &mut self.blocks[id.0];
            #[cfg(feature = "graph")]
            if off == 0 {
                block.entered += 1;
            }
            #[cfg(feature = "jit")]
            if off == 0 && state.gas > 0 {
                let recent = self.jctx.edges.count(from, id, count_by);
                // Only an edge where a region should start compiles one: a loop's back edge, into
                // a function or back into one, or after JIT code exits. See Note [Edge counts].
                let starts = count_by > 1 || {
                    let (source, target) = (&self.blocks[from.0], &self.blocks[id.0]);
                    source.proto != target.proto || target.pc <= source.pc
                };
                #[cfg(feature = "tracing")]
                let (edge, exited) = (from, count_by > 1);
                (from, count_by) = (id, 1);
                let block = &mut self.blocks[id.0];
                // Counted down as the block is entered, to 1, for whether it ran: 0 is a block
                // forced to compile.
                let hot = block.jit_info.hotness.get();
                if hot > 1 {
                    block.jit_info.hotness.set(hot - 1);
                }
                if block.jit_info.entry.is_some() || hot == 0 || (starts && recent >= crate::jit::HOT_EDGE) {
                    count_by = crate::jit::EXIT_COUNT;
                    if block.jit_info.entry.is_none() {
                        debug!("jit compile {id:?}");
                        #[cfg(feature = "tracing")]
                        crate::tracing::instant("jit", "tier_up", &[
                            ("block", id.0.into()),
                            ("entered_from", edge.0.into()),
                            ("recent", (recent as u64).into()),
                            ("exited", u64::from(exited).into()),
                            ("forced", u64::from(hot == 0).into()),
                        ]);
                        // As many inlined calls deep as the running frame's code is: the entries
                        // the interpreter has for them, the callstack's last. See Note [Inlined
                        // calls].
                        let depth = state.callstack.iter().rev().take_while(|entry| entry.returns_to().is_none()).count();
                        let offset = state.callstack.len().checked_sub(depth).filter(|_| depth > 0).map_or(state.shifted, |outer| state.base - state.callstack[outer].frame);
                        // A forced region, or every block's with `immediate_jit`, has every block it
                        // reaches. See Note [Region selection].
                        self.jit_compile(id, owner, depth, offset, hot != 0 && !cfg!(feature = "immediate_jit"));
                    }

                    let mut jit_entry = self.blocks[id.0].jit_info.entry.unwrap();
                    let base_ptr = unsafe { state.vals.stack_ptr.as_non_null_ptr().add(state.base).as_ptr() };
                    warn!("running jit for {id:?} with base_ptr {base_ptr:p}");
                    state.trap = false;
                    let ret = jit_entry(&mut state, base_ptr);
                    state.finish_unwinding();
                    #[cfg(feature = "magic")]
                    if !state.force_jit.is_empty() {
                        self.force_jit(&mut state);
                    }
                    let next_off = (ret >> 32) as i32 as isize;
                    let next_id = (ret & 0xFFFFFFFF) as usize;

                    #[cfg(feature = "tracing")]
                    self.trace_bailout(owner, &state, next_off, next_id);
                    if next_off >= 0 {
                        debug!("jit exit to {next_id} {next_off}");
                        id = BlockId(next_id as usize);
                        off = next_off as usize;
                        continue;
                    } else if next_off == -1 {
                        debug!("jit bail 1 from {next_id}");
                        state.trap = false;
                        self.trip_pending(owner, &mut state);
                        id = BlockId(next_id as usize);
                        off = state.current_off as usize;
                        // Fallthrough to continue post-trap in the interpreter
                    } else if next_off == -2 {
                        debug!("jit bail 2 from {next_id}");
                        id = BlockId(next_id as usize);
                        off = state.current_off as usize;
                        // Fallthrough to handle RET
                    } else if next_off == -3 {
                        debug!("jit bail 3 from {next_id}");
                        off = state.current_off as usize;
                        let Residual::Select(ref paths) = self.blocks[id.0].instructions[off] else { panic!() };
                        id = paths[state.select].1;
                        off = 0;
                        continue;
                    } else if next_off == -5 {
                        // A return: the caller continues where `resume` says, and its
                        // continuation guards on `returned`. See Note [Call continuations].
                        debug!("jit return from {next_id}");
                        let Location(block, at) = Location::unpack(crate::vm::PackedLocation::from_bits(state.resume as usize));
                        id = block;
                        off = at;
                        continue;
                    } else if next_off == -4 {
                        debug!("jit bail 4 from {next_id}");
                        state.trap = false;
                        id = BlockId(next_id as usize);
                        off = state.current_off as usize;
                        // Fallthrough to immediately handle the instruction: if we have a
                        // thunk at offset=0, we don't want to jump back to the JIT again.
                    }
                }
            }
            // See `BLOCK_COUNTS`.
            #[cfg(feature = "block_counts")]
            if off == 0 {
                crate::jit::BLOCK_COUNTS[1][id.0].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
            // An error JIT code exited for. See Note [Errors].
            if state.error.is_some() {
                (id, off) = (self.unwind(owner, &mut state), 0);
                continue;
            }
            if state.gas > 0 && state.gas < 100 {
                let res = &self.blocks[id.0].instructions[off];
                println!("low gas {} at {id:?} {off} {res:?}", state.gas);
            }
            if state.gas == 0 {
                let res = &self.blocks[id.0].instructions[off];
                println!("out of gas at {id:?} {off} {res:?}");
                let base_ptr = unsafe { state.vals.stack_ptr.as_non_null_ptr().add(state.base).as_ptr() } as u64;
                println!("out of gas run state: base={:?}, JIT code's base {:+} slots from it", state.base, (state.gas_base_ptr as i64 - base_ptr as i64) / 8);
                println!("out of gas return stack: {:?}", state.callstack);
                state.gas -= 1;
            } else if state.gas < 0 && state.gas > -200 {
                // What runs after, to where a run that goes wrong does.
                let res = &self.blocks[id.0].instructions[off];
                let end = (state.base + 12).min(state.vals.len());
                println!("after gas at {id:?} {off} {res:?}");
                println!("after gas frame at {}: {:?}", state.base, &state.vals[state.base..end]);
                state.gas -= 1;
            }
            // See `Block::proto`.
            self.proto = self.blocks[id.0].proto as LProto<'src, 'intern>;
            // Borrowed, not cloned: an arm that needs `self` mutably (a thunk forcing, a call
            // finding its callee's version) first copies out what it uses, so no residual is
            // replaced while borrowed.
            let res = &self.blocks[id.0].instructions[off];
            state.counters.versioned_count.increment();
            debug!("RUN {:?}", res);
            match res {
                &Residual::Guard { idx, expected } | &Residual::NumericGuard { idx, expected } => {
                    if state.vals[state.base + idx].unbox().typeof_() == expected {
                        // Fallthrough
                        off += 2;
                    } else {
                        off += 1;
                    }
                },
                &Residual::NativeGuard { idx, ptr } => {
                    if let LValue::NClosure(nf) = state.vals[state.base + idx].unbox() {

                        let call = nf.get_ptr();
                        if call == ptr {
                            // Fallthrough
                            off += 2;
                        } else {
                            off += 1;
                        }
                    } else {
                        off += 1;
                    }
                },
                &Residual::LuaGuard { idx, ptr } => {
                    if let LValue::LClosure(clos) = state.vals[state.base + idx].unbox() {
                        let call = clos.ro(owner).prototype.cast();
                        if call == ptr {
                            // Fallthrough
                            off += 2;
                        } else {
                            off += 1;
                        }
                    } else {
                        off += 1;
                    }
                },
                &Residual::GuardWitness { href, expected } => {
                    let witness = state.hash_witnesses[state.witness_base + href.0 as usize];
                    let value = unsafe { *witness.value.cast::<LBoxed<'_, '_>>() };
                    off += if value.unbox().typeof_() == expected { 2 } else { 1 };
                },
                &Residual::HashGuard { tab, href, key, expected } => {
                    if state.witness_entry_holds(owner, tab, href.0, key, expected) {
                        // Fallthrough
                        off += 2;
                    } else {
                        off += 1;
                    }
                },
                Residual::Select(targets) => {
                    id = targets[state.select].1;
                    off = 0;
                },
                &Residual::Branch { hot, cold } => {
                    id = if state.select == 0 { hot } else { cold };
                    off = 0;
                },
                Residual::Exec(f) => {
                    off += 1;
                    (f.body)(owner, &mut state);
                    #[cfg(feature = "magic")]
                    if !state.force_jit.is_empty() {
                        self.force_jit(&mut state);
                    }
                },
                Residual::ExecWindow(w) => {
                    off += 1;
                    w.interp(owner, &mut state);
                },
                Residual::Emit(op) => {
                    off += 1;
                    crate::emitted::interp(&**op, &mut state);
                },
                Residual::GuardDynamic(w) => {
                    w.interp(owner, &mut state);
                    off += if state.select == 1 { 2 } else { 1 };
                },
                &Residual::LuaCall { ref entry, a, b, c, stack, vararg, callee: called } => {
                    let entry = entry.clone();
                    let (caller, call) = (id, off);
                    off += 1;
                    state.call_lua(owner, Location(id, off).pack(), a, b);
                    // The closure called, which may be another of the prototype the
                    // guard checked.
                    let callee = state.clos.clone();
                    self.set_current(callee.ro(owner).prototype);
                    let block = match entry {
                        CallEntry::Block(block) => block,
                        // Found now, once. See Note [Call sites].
                        CallEntry::Context(ctx) => {
                            self.versions.entry(callee.ro(owner).prototype).or_insert_with(|| HashMap::default());
                            let block = self.version(owner, 0, ctx);
                            self.set_current(callee.ro(owner).prototype);
                            self.blocks[caller.0].instructions[call] = Residual::LuaCall { entry: CallEntry::Block(block), a, b, c, stack, vararg, callee: called };
                            block
                        },
                    };
                    id = block;
                    off = 0;
                    continue;
                },
                &Residual::TailCall { ref entry, a, b, closes, vararg, effects, callee_effects } => {
                    let entry = entry.clone();
                    let (caller, call) = (id, off);
                    // What the tail caller did, the callee's return must tell. See Note
                    // [Tail calls].
                    unsafe { (*callee_effects).set((*callee_effects).get().join((*effects).get())) };
                    state.tail_call(owner, a as usize, b as usize, closes, vararg, None);
                    let callee = state.clos.clone();
                    self.set_current(callee.ro(owner).prototype);
                    let block = match entry {
                        CallEntry::Block(block) => block,
                        // Found now, once. See Note [Call sites].
                        CallEntry::Context(ctx) => {
                            self.versions.entry(callee.ro(owner).prototype).or_insert_with(|| HashMap::default());
                            let block = self.version(owner, 0, ctx);
                            self.set_current(callee.ro(owner).prototype);
                            self.blocks[caller.0].instructions[call] = Residual::TailCall { entry: CallEntry::Block(block), a, b, closes, vararg, effects, callee_effects };
                            block
                        },
                    };
                    id = block;
                    off = 0;
                    continue;
                },
                &Residual::NativeCall { nf, a, b, c } => {
                    off += 1;
                    gc.publish(&state, &*self);
                    state.call_native(nf, a, b, c, owner);
                    self.trip_pending(owner, &mut state);
                },
                &Residual::Call { a, b, c } => {
                    off += 1;
                    let to_call = state.vals[state.base + a as usize].unbox();
                    debug!("{:?}", to_call);
                    // push where to return to once we RETURN
                    if let LValue::LClosure(ref lclos) = to_call {
                        let next_stack = state.call_lua(owner, Location(id, off).pack(), a, b);
                        // Either use existing block, compile a new one, or use most
                        // generic.
                        let ctx = Rc::new(Context::new(next_stack));
                        self.versions.entry(lclos.ro(owner).prototype).or_insert_with(|| HashMap::default());
                        self.set_current(lclos.ro(owner).prototype);
                        let block = self.version(owner, 0, ctx);
                        debug!("{:?} {block:?}", self.blocks);
                        self.set_current(lclos.ro(owner).prototype);
                        id = block;
                        off = 0;
                        continue;
                    } else if let LValue::NClosure(ncall) = to_call {
                        let nf = ncall.native();
                        gc.publish(&state, &*self);
                        state.call_native(nf, a as u16, b, c, owner);
                        // Past the `Arrive`: the native put its results in place.
                        // See Note [Returns].
                        off += 1;
                        self.trip_pending(owner, &mut state);
                        // FIXME(metatables): __call
                    } else {
                        // See Note [Errors].
                        let name = String::from_utf8_lossy(crate::library::type_name(state.vals[state.base + a as usize]));
                        state.raise(LBoxed::box_lvalue(LValue::OwnedString(crate::gc::Gc::string(format!("attempt to call a {name} value").as_bytes()))));
                    }
                },
                &Residual::Jump(target) | &Residual::PatchableJump(target) => {
                    id = target;
                    off = 0;
                },
                Residual::Uninline { entry, witnesses, .. } => {
                    let (entry, witnesses) = (*entry, witnesses.clone());
                    off += 1;
                    state.uninline(owner, Location(id, off).pack(), &witnesses);
                    id = entry;
                    off = 0;
                    continue;
                },
                &Residual::Inline { a, b, stack, continuation, .. } => {
                    off += 1;
                    let callee = state.vals[state.base + a as usize];
                    state.shift_frame::<true>(owner, callee, a as usize, b as usize, stack, true, continuation as u64);
                    self.set_current(state.clos.ro(owner).prototype);
                },
                &Residual::Enter(by) => {
                    off += 1;
                    state.base += by as usize;
                    state.shifted += by as usize;
                },
                &Residual::Leave(by) => {
                    off += 1;
                    state.base -= by as usize;
                    state.shifted -= by as usize;
                },
                &Residual::InlineReturn { a, b, closes, moves, .. } => {
                    off += 1;
                    state.unshift_frame::<true>(owner, moves.then_some((a as usize, b as usize)), closes);
                    self.set_current(state.clos.ro(owner).prototype);
                },
                &Residual::Tripped(of) => {
                    let table = match of {
                        Some(slot) => state.vals[state.base + slot],
                        None => LBoxed::box_lvalue(LValue::Table(state._G.clone())),
                    };
                    let LValue::Table(tab) = table.unbox() else { unreachable!("a store into a table") };
                    self.trip(owner, &mut state, tab);
                    off += 1;
                },
                Residual::Thunk(thunk) => {
                    debug!("thunk {:?}", thunk);
                    // Forcing it replaces it: it runs from its own reference.
                    let thunk = thunk.clone();
                    (thunk.0.borrow_mut())(self, owner, &mut state, off);
                    self.contract(owner, &state, Location(id, off));
                },
                &Residual::Arrive { a, c } | &Residual::Arrived { a, c, .. } => {
                    off += 1;
                    state.arrive(a as usize, c as usize);
                },
                &Residual::ReturnedFrom(from) => {
                    off += if state.returned == from { 2 } else { 1 };
                },
                &Residual::Ret(_, a, b, closes, vararg, returns, effects) => {
                    debug!("spec final blocks: {:?}", self.blocks);
                    state.returned_at = Location(id, off).pack().bits() as u64;
                    match state.leave::<true>(owner, a as usize, b as usize, closes, vararg) {
                        // The interpreter runs no frame JIT code called: each has its entry.
                        Ok(None) => unreachable!("a return from a frame with no entry in the interpreter"),
                        Ok(Some(Location(block, disp))) => {
                            // See Note [Call continuations].
                            let effects = unsafe { (*effects).get() }.0 as u64;
                            state.returned = crate::vm::RETURNED | effects << crate::vm::EFFECTS_SHIFT | returns as u64;
                            self.set_current(state.clos.ro(owner).prototype);
                            id = block;
                            off = disp;
                        },
                        // The entry closure returned: its results leave the stack.
                        // See `Vm::run`.
                        Err(results) => {
                            let results = Vec::from(&state.vals[results]).into();
                            state.vals.truncate(0);
                            return (state, results);
                        },
                    }
                },
                Residual::GC => {
                    off += 1;
                    // GC safepoint. See Note [GC roots].
                    // SAFETY: We have no stack owned objects, and all previous residual
                    // operations must have either dropped their objects or published them
                    // to RunState for them to be accessed after this.
                    unsafe { gc.step(&state, &*self, owner); }
                },
            }
        }
    }

    /// Unwind the pending error to the innermost protected call: pop the call's
    /// frames, if its function is a Lua function, closing their upvalues; its
    /// results are false and the error, and the code after it continues, where
    /// this returns. An error with no protected call ends the program. See Note
    /// [Errors].
    fn unwind(&mut self, owner: &mut Owner, state: &mut RunState<'src, 'intern>) -> BlockId {
        let error = state.error.take().expect("a pending error");
        state.trap = false;
        let Some(handler) = state.handlers.pop() else {
            let message = error.unbox().as_string(owner).map(|s| String::from_utf8_lossy(s.as_slice()).into_owned());
            panic!("error: {}", message.unwrap_or_else(|| format!("{:?}", error.unbox())));
        };
        if state.callstack.len() > handler.depth {
            // The call's function's frame, and every frame it called, inlined or not, are past
            // the function's slot. See Note [Inlined calls].
            state.close_upvalues_from(owner, handler.slot + 1);
            let entry = &state.callstack[handler.depth];
            let (clos, frame, witness_frame, witness_top) = (entry.clos.clone(), entry.frame, entry.witness_frame, entry.witness_top);
            state.callstack.truncate(handler.depth);
            state.clos = clos;
            state.base = frame;
            state.witness_base = witness_frame;
            state.witness_top = witness_top;
        }
        // A protected call is made from a frame made. See Note [Inlined frames].
        state.shifted = 0;
        // `c - 1` results, or both with C = 0, the top just past them.
        let results = [LBoxed::from_bool(false), error];
        let wanted = if handler.c == 0 { 2 } else { handler.c as usize - 1 };
        if handler.slot + wanted > state.vals.len() {
            state.vals.lengthen(handler.slot + wanted);
        }
        for i in 0..wanted {
            state.vals[handler.slot + i] = results.get(i).copied().unwrap_or(LBoxed::NIL);
        }
        if handler.c == 0 {
            state.top = handler.slot + 2;
        }
        self.set_current(state.clos.ro(owner).prototype);
        handler.after
    }

    /// Force the entry blocks of the prototypes `closure.__jit = ...` named (feature
    /// `magic`): each version of one compiles when next entered, with the blocks
    /// reachable from it, which keep their hotness, for building traces. Without
    /// the JIT there is nothing to compile.
    #[cfg(feature = "magic")]
    fn force_jit(&mut self, state: &mut RunState<'src, 'intern>) {
        for proto in state.force_jit.drain(..) {
            #[cfg(feature = "jit")]
            if let Some(versions) = self.versions.get(&proto) {
                for ((pc, _), block) in versions.iter() {
                    if *pc == SubPc::new(0) {
                        warn!("Forcing JIT for block {}", block.0);
                        self.blocks[block.0].jit_info.hotness.set(0);
                    }
                }
            }
            #[cfg(not(feature = "jit"))]
            let _ = proto;
        }
    }

    // TODO: this is gross! if we spec a block we have to switch current, but then forcing a thunk
    // from another function may at runtime use the wrong current closure. figure out some better
    // way (worse case each block has its own closure and we switch in run when we enter...)
    /// A `jit`/`bailout` trace event for JIT code exiting to the interpreter
    /// with `off` and `block`: why (the exit's kind, or the residual it exits
    /// at), and the function and block.
    #[cfg(feature = "tracing")]
    fn trace_bailout(&self, owner: &Owner, state: &RunState<'src, 'intern>, off: isize, block: usize) {
        // A return continues its caller where `resume` says, the block it is in, and the
        // residual at which, `off`.
        let (block, at) = match off {
            -5 => {
                let Location(BlockId(block), at) = Location::unpack(crate::vm::PackedLocation::from_bits(state.resume as usize));
                (block, at)
            }
            _ => (block, state.current_off as usize),
        };
        let reason = match off {
            -1 => "trap".to_string(),
            -2 => "return from the entry frame".to_string(),
            -3 => "select".to_string(),
            -4 => "thunk".to_string(),
            -5 => "return".to_string(),
            // A residual the JIT code doesn't run there, as a call to a function
            // with no code.
            off => format!("{}", self.blocks[block].instructions[off as usize]),
        };
        let (source, line) = Vm::info(state.clos.ro(owner).prototype);
        crate::tracing::instant("jit", "bailout", &[
            ("reason", reason.as_str().into()),
            ("block_id", block.into()),
            ("off", at.into()),
            ("source", source.as_str().into()),
            ("line", (line as u64).into()),
        ]);
    }

    pub fn set_current(&mut self, proto: LProto<'src, 'intern>) {
        self.proto = proto;
    }

    pub fn count(&self) -> usize {
        let mut count = 0;
        for (proto, versions) in &self.versions {
            for version in versions {
                count += self.blocks[version.1.0].instructions.len();
            }
        }
        count
    }

    pub fn dump(&self, owner: &Owner, proto: LProto<'src, 'intern>, filepath: &str) {
        use graphviz_rust::*;
        use graphviz_rust::printer::*;
        use graphviz_rust::cmd::*;
        use dot_structures::*;
        use dot_generator::*;

        let Some(versions) = self.versions.get(&proto) else { return; };
        let mut reverse_versions = HashMap::new();
        for (k, v) in versions.iter() {
            reverse_versions.insert(v.0, k);
        }

        fn safe_str(s: impl Into<String>) -> String {
            let s = s.into().replace("<", "\\<");
            s.replace(">", "\\>")
        }
        // A side exit never taken: a block that is only a thunk never forced.
        let untaken = |block: BlockId| matches!(self.blocks[block.0].instructions.as_slice(), [Residual::Thunk(_)]);
        // Each block's edges, labelled, and the block its code goes straight on into: a jump's,
        // or a branch's hot block where its cold one was never taken.
        let mut edges: Vec<Vec<(usize, Option<&'static str>)>> = Vec::new();
        let mut natives: Vec<Vec<String>> = Vec::new();
        let mut straight: Vec<Option<usize>> = Vec::new();
        for residuals in &self.blocks {
            let (mut out, mut calls) = (Vec::new(), Vec::new());
            for (off, res) in residuals.instructions.iter().enumerate() {
                match res {
                    Residual::Jump(target) | Residual::PatchableJump(target) => out.push((target.0, None)),
                    Residual::NativeCall { nf, .. } => calls.push(format!("\"{:p}\"", nf)),
                    Residual::Guard { .. } | Residual::NumericGuard { .. } | Residual::GuardDynamic(_) | Residual::HashGuard { .. } | Residual::GuardWitness { .. } | Residual::NativeGuard { .. } | Residual::LuaGuard { .. } => {
                        if let Some(Residual::Jump(target)) = residuals.instructions.get(off + 2) {
                            out.push((target.0, Some("pass")));
                        }
                        if let Some(Residual::Jump(target)) = residuals.instructions.get(off + 1) {
                            out.push((target.0, Some("fail")));
                        }
                    },
                    Residual::Select(targets) => out.extend(targets.iter().map(|(name, target)| (target.0, Some(*name)))),
                    Residual::Branch { hot, cold } => {
                        out.push((hot.0, Some("hot")));
                        if !untaken(*cold) {
                            out.push((cold.0, Some("cold")));
                        }
                    },
                    _ => {}
                }
            }
            straight.push(match residuals.instructions.last() {
                Some(Residual::Jump(target) | Residual::PatchableJump(target)) => Some(target.0),
                Some(Residual::Branch { hot, cold }) if untaken(*cold) => Some(hot.0),
                _ => None,
            });
            edges.push(out);
            natives.push(calls);
        }
        // Blocks drawn as the code before them goes on: the only block reaching them goes straight
        // into them. Untaken side exits aren't drawn at all.
        let mut sources: Vec<std::collections::BTreeSet<usize>> = vec![Default::default(); self.blocks.len()];
        for (from, out) in edges.iter().enumerate() {
            for &(to, _) in out {
                sources[to].insert(from);
            }
        }
        let hidden = |block: usize| untaken(BlockId(block)) && sources[block].is_empty();
        let absorbed: Vec<bool> = (0..self.blocks.len()).map(|block| {
            sources[block].len() == 1 && sources[block].iter().all(|&from| from != block && straight[from] == Some(block))
        }).collect();
        let header = |block: usize| {
            let context = reverse_versions.get(&block).map_or(String::new(), |(subpc, ctx)| {
                format!("PC: {:?}\\n{}", subpc, ctx.tostring(owner)).replace("{", "(").replace("}", ")")
            });
            #[cfg(feature = "graph")]
            let entered = format!(" x{}", self.blocks[block].entered);
            #[cfg(not(feature = "graph"))]
            let entered = "";
            (format!("{block}{entered}"), context)
        };
        let mut drawn = vec![false; self.blocks.len()];
        let mut stmts = Vec::new();
        // Heads first, then any cycle of blocks each the only way into the next.
        let order: Vec<usize> = (0..self.blocks.len()).filter(|&b| !absorbed[b]).chain((0..self.blocks.len()).filter(|&b| absorbed[b])).collect();
        for head in order {
            if drawn[head] || hidden(head) {
                continue;
            }
            let mut chain = vec![head];
            drawn[head] = true;
            while let Some(next) = straight[*chain.last().unwrap()].filter(|&next| absorbed[next] && !drawn[next]) {
                drawn[next] = true;
                chain.push(next);
            }
            let (name, context) = header(head);
            let mut rows: Vec<String> = Vec::new();
            if !context.is_empty() {
                rows.push(context);
            }
            for (i, &block) in chain.iter().enumerate() {
                if i > 0 {
                    let (name, context) = header(block);
                    rows.push(format!("→ {name}"));
                    if !context.is_empty() {
                        rows.push(context);
                    }
                }
                let instructions = &self.blocks[block].instructions;
                // The jump into the next block of the chain is the chain going on.
                let shown = if i + 1 < chain.len() && matches!(instructions.last(), Some(Residual::Jump(_) | Residual::PatchableJump(_))) { instructions.len() - 1 } else { instructions.len() };
                rows.extend(instructions[..shown].iter().map(|res| res.to_string()));
            }
            let label = safe_str(format!("\"{} | {{ {} }}\"", name, rows.join("| ")));
            stmts.push(Stmt::Node(node!(head; attr!("id", head), attr!("shape", "record"), attr!("label", label))));
            for (i, &block) in chain.iter().enumerate() {
                for &(to, label) in &edges[block] {
                    // Into the chain's next block, or into an untaken side exit: not an edge.
                    if (i + 1 < chain.len() && to == chain[i + 1] && straight[block] == Some(to)) || hidden(to) {
                        continue;
                    }
                    stmts.push(Stmt::Edge(match label {
                        Some(label) => edge!(node_id!(head) => node_id!(to); attr!("label", label)),
                        None => edge!(node_id!(head) => node_id!(to)),
                    }));
                }
                for native in &natives[block] {
                    stmts.push(Stmt::Edge(edge!(node_id!(head) => node_id!(native); attr!("label", "ncall"))));
                }
            }
        }
        let g = graph!(strict di id!("t"); subgraph!("s", stmts));

        // The DOT source is written next to the rendered graph, to read as text.
        let dot_path = std::path::Path::new(filepath).with_extension("dot");
        std::fs::write(&dot_path, g.print(&mut PrinterContext::default()))
            .unwrap_or_else(|e| panic!("writing {}: {e}", dot_path.display()));
        let graph_out = exec(g, &mut PrinterContext::default(), vec![
            CommandArg::Format(Format::Pdf),
            CommandArg::Output(filepath.to_string()),
        ]).unwrap_or_else(|e| panic!("rendering {filepath} with graphviz `dot`: {e}"));
        debug!("graphviz output: {}", graph_out);
    }
}

#[cfg(test)]
mod sealed_tests {
    use super::*;

    /// A hash key of table slot `idx`, of the number key `key`, its field an integer.
    fn hkey(idx: usize, key: f64) -> HashKey<'static, 'static> {
        HashKey { known_type: Some(CType::Type(LType::Integer)), ..HashKey::new(idx, crate::chunk::Constant::Number(crate::vm::Number(key))) }
    }

    fn sorted(mut map: Vec<(u8, u8)>) -> Vec<(u8, u8)> {
        map.sort();
        map
    }

    fn slot(slot: u16) -> Loc<'static> {
        Loc::root(Root::Slot(slot))
    }

    #[test]
    fn keys_move_to_the_wanted_indexes() {
        let known = [hkey(0, 1.0), hkey(1, 2.0), hkey(0, 3.0)];
        let wanted = [hkey(0, 3.0), hkey(0, 1.0)];
        assert_eq!(matched(&wanted, &known).map(sorted), Some(vec![(0, 1), (2, 0)]));
    }

    #[test]
    fn a_free_index_wants_nothing() {
        let known = [hkey(0, 1.0)];
        let wanted = [HashKey::free(), hkey(0, 1.0)];
        assert_eq!(matched(&wanted, &known), Some(vec![(0, 1)]));
    }

    #[test]
    fn a_key_wanted_but_not_known_matches_nothing() {
        let known = [hkey(0, 1.0), hkey(1, 9.0)];
        // Another key, and the same key of another table.
        assert_eq!(matched(&[hkey(0, 9.0)], &known), None);
        assert_eq!(matched(&[hkey(1, 1.0)], &known), None);
        // A caller's key, which no slot of the callee's frame owns.
        let outer = [HashKey { idx: OUTER, ..hkey(0, 1.0) }];
        assert_eq!(matched(&[hkey(0, 1.0)], &outer), None);
    }

    #[test]
    fn a_known_key_is_matched_once() {
        let known = [hkey(0, 1.0)];
        assert_eq!(matched(&[hkey(0, 1.0), hkey(0, 1.0)], &known), None);
    }

    #[test]
    fn references_match_whatever_their_order() {
        // Known: the table at 0, its `__index` field's table found at 1.
        let known = [hkey(0, 1.0), HashKey { place: Place::Index(HashRef(0)), ..hkey(0, 2.0) }];
        // Wanted: the field first, the table it is found through after.
        let wanted = [HashKey { place: Place::Index(HashRef(1)), ..hkey(0, 2.0) }, hkey(0, 1.0)];
        let map = matched(&wanted, &known).expect("both keys known");
        assert_eq!(sorted(map.clone()), vec![(0, 1), (1, 0)]);
        let own = Context::new(1);
        let mine = renumbered(&own, &known, &map, wanted.len());
        assert_eq!(mine.hkeys[0].place, Place::Index(HashRef(1)));
        assert_eq!(mine.hkeys[1].place, Place::Register);
        // Through another table it is another key.
        let other = [HashKey { place: Place::Index(HashRef(1)), ..hkey(0, 2.0) }, hkey(0, 7.0)];
        assert_eq!(matched(&other, &known), None);
        // So is one found down a chain to another key.
        let chained = [HashKey { chain: Some(HashRef(0)), ..hkey(0, 2.0) }, hkey(0, 1.0)];
        let chain_known = [hkey(0, 1.0), HashKey { chain: Some(HashRef(0)), ..hkey(0, 2.0) }];
        assert_eq!(matched(&chained, &chain_known), None);
        let chain_wanted = [HashKey { chain: Some(HashRef(1)), ..hkey(0, 2.0) }, hkey(0, 1.0)];
        assert_eq!(matched(&chain_wanted, &chain_known).map(sorted), Some(vec![(0, 1), (1, 0)]));
    }

    #[test]
    fn a_destination_checking_less_for_aliasing_accepts_but_not_more() {
        let checked = |hkey: HashKey<'static, 'static>| HashKey { hazards: [0].into_iter().collect(), ..hkey };
        let context = |hkeys: Vec<HashKey<'static, 'static>>| {
            let mut ctx = Context::new(1);
            ctx.types[0] = CType::Type(LType::Table);
            ctx.hkeys = hkeys.into();
            ctx
        };
        // The outgoing code checked access through slot 0 for its second key, moved to index 0.
        let outgoing = context(vec![hkey(0, 1.0), checked(hkey(0, 2.0))]);
        let wanted = [hkey(0, 2.0), hkey(0, 1.0)];
        let map = matched(&wanted, &outgoing.hkeys).expect("the keys known");
        let mine = renumbered(&standalone(&outgoing, 0), &outgoing.hkeys, &map, wanted.len());
        assert!(mine.hkeys[0].checked(0) && !mine.hkeys[1].checked(0));
        // A destination that checks again accepts it.
        assert!(context(wanted.to_vec()).accepts(&mine));
        // One that assumes the other key checked too doesn't.
        assert!(!context(vec![hkey(0, 2.0), checked(hkey(0, 1.0))]).accepts(&mine));
    }

    #[test]
    fn the_callees_own_context_keeps_its_eclasses_and_moves_its_shapes() {
        // An inlined callee's code: two tables with shapes over its keys, an integer slot equal to
        // another and to its upvalue, an argument, its closure below its frame, and a global.
        let mut ctx = Context::new(4);
        ctx.hkeys = Rc::new(vec![hkey(0, 1.0), hkey(2, 2.0), hkey(0, 3.0), HashKey { idx: OUTER, ..hkey(0, 4.0) }]);
        ctx.types[0] = CType::Shape(LType::Table, smallvec::smallvec![HashRef(0), HashRef(2)]);
        ctx.types[1] = CType::Type(LType::Integer);
        ctx.types[2] = CType::Shape(LType::Table, smallvec::smallvec![HashRef(1)]);
        ctx.types[3] = CType::Type(LType::Integer);
        ctx.values.learn(slot(1), Known::Type(CType::Type(LType::Integer)));
        ctx.values.assign(Root::Slot(3), slot(1));
        ctx.values.assign(Root::Upvalue(0), slot(1));
        ctx.values.assign(Root::Arg(0), slot(1));
        ctx.values.learn(Loc::root(Root::Outer(1)), Known::Type(CType::Type(LType::Closure)));
        ctx.values.learn(Loc::root(Root::Global(7)), Known::Type(CType::Type(LType::Table)));
        ctx.values.settle();

        // The destination knows the third key at 0 and the first at 1, but not the second.
        let wanted = [hkey(0, 3.0), hkey(0, 1.0)];
        let map = matched(&wanted, &ctx.hkeys).expect("the keys known");
        let mine = renumbered(&standalone(&ctx, 1), &ctx.hkeys, &map, wanted.len());

        assert_eq!(mine.hkeys.iter().map(|hkey| hkey.key.clone()).collect::<Vec<_>>(), [3.0, 1.0].map(|key| crate::chunk::Constant::Number(crate::vm::Number(key))));
        assert_eq!(mine.types[0], CType::Shape(LType::Table, smallvec::smallvec![HashRef(1), HashRef(0)]));
        // A shape over only the key not wanted is the table's type.
        assert_eq!(mine.types[2], CType::Type(LType::Table));
        assert_eq!(mine.types[1], CType::Type(LType::Integer));
        // The slots and the upvalue holding one value still do, and know it.
        assert!(mine.values.same(slot(1), slot(3)));
        assert!(mine.values.same(slot(1), Loc::root(Root::Upvalue(0))));
        assert_eq!(mine.values.fact(slot(3), TYPE), Some(&Known::Type(CType::Type(LType::Integer))));
        assert_eq!(mine.values.fact(Loc::root(Root::Global(7)), TYPE), Some(&Known::Type(CType::Type(LType::Table))));
        // What only an inlined call's code names is gone.
        assert!(mine.values.roots().all(|root| !matches!(root, Root::Arg(_) | Root::Outer(_))));
        assert!(mine.inline.is_empty());
    }
}
