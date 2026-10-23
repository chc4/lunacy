#![allow(unused_parens)]
use std::io::Write;
use std::rc::Rc;
use std::cell::Cell;
use std::collections::{HashMap, BTreeMap};
use crate::{Owner, TLCell, TlcOwner};
use crate::bitset::BitSet;
use crate::vm::{BlockId, HashWitness, LBoxed, LClosure, LType, LValue, PackedLocation, Location, RunState, Tc, Vm, Witnesses};
use crate::gc::{GcInner, GcCtx};
use crate::lboxed::NClosureCell;
use crate::stack::ValueStack;
use crate::specialize::{Block, CallEntry, CType, Context, Residual, Specializer, SubPc};
use crate::window::{stencil_body, Access, Body, Captures, Image, NextRef, StencilError, Window, EXITS, WINDOW};
use crate::window_alloc::{Framed, RENAME, RENAME_STORE};
use crate::window_alloc::{plan_trace, Cache, ALLOCATED, Emit, Equal, Keys, Packed, Placement, Rise, Step, WindowAlloc, SCRATCH, SLOT_KEYS};
use crate::trace::{Block as TraceBlock, Event, Loops, Policy, Region, Slots};
use dynasmrt::relocations::{Relocation, RelocationKind, RelocationSize};
use dynasmrt::{AssemblyOffset, DynamicLabel, DynasmApi, DynasmLabelApi, ExecutableBuffer, dynasm};
use smallvec::SmallVec;
use rustc_hash::FxBuildHasher;

use log::debug;
use log::info;
use log::warn;

#[cfg(feature = "unreachable")]
#[macro_use]
use crate::unreachable;


#[cfg(feature = "immediate_jit")]
const INITIAL_HOTNESS: usize = 0;
#[cfg(not(feature = "immediate_jit"))]
const INITIAL_HOTNESS: usize = 64;

// Note [Edge counts]
// ~~~~~~~~~~~~~~~~~~
// The interpreter counts how often it goes from one block to another, in hashed counters that
// are all halved now and then. A count says how often an edge ran recently, relative to the rest.
//
// A block without code compiles once an edge into it has run `HOT_EDGE` times recently, if that
// edge is where a region should start: a back edge, a call or return, or an entry after a JIT
// exit. Forward edges inside a function only count, so regions start at loop headers and function
// entries, never inside a loop. An entry after a JIT exit counts extra, since the code it left
// was compiled without it.
//
// A region reads its edges' counts when it compiles, to choose its blocks, its traces and its
// fall-through jumps.

// Note [Region selection]
// ~~~~~~~~~~~~~~~~~~~~~~~~
// A region compiles the blocks it reaches that ran recently enough: those whose incoming edges
// weigh at least `REGION_PERCENT` percent of its root. It keeps every jump between them, so a
// loop that ran is compiled whole.
//
// A jump to a block outside the region is a cold edge. It exits to the interpreter, which counts
// the block toward compiling it as a region of its own. Once the block has code the edge is linked
// to it, as a thunk is. A forced region takes every block it reaches.

/// The least weight of a block in a region, in percent of its root's. See Note [Region
/// selection].
const REGION_PERCENT: u32 = 1;

/// The counters of `Edges`: a power of two.
const EDGES: usize = 1 << 16;
/// The counts in all after which every counter is halved. See Note [Edge counts].
const EDGE_DECAY: u32 = 1 << 16;
/// The recent count of an edge entering a block without code that compiles it. See Note [Edge
/// counts].
pub const HOT_EDGE: u16 = 128;
/// How many times an entry right after JIT code exits counts. See Note [Edge counts].
pub const EXIT_COUNT: u16 = 4;

/// How often the interpreter went from one block to another, recently. See Note [Edge counts].
pub struct Edges {
    counts: Box<[u16]>,
    /// Counts since the counters were last halved.
    since: u32,
}

impl Edges {
    fn new() -> Self {
        Edges { counts: vec![0; EDGES].into_boxed_slice(), since: 0 }
    }

    /// The counter of the edge from `from` to `to`.
    fn index(from: BlockId, to: BlockId) -> usize {
        let mut hash = (from.0 as u64) << 32 | to.0 as u64;
        hash ^= hash >> 23;
        hash = hash.wrapping_mul(0x2127599bf4325c37);
        hash ^= hash >> 47;
        hash as usize & (EDGES - 1)
    }

    /// The recent count of the edge from `from` to `to`.
    fn recent(&self, from: BlockId, to: BlockId) -> u16 {
        self.counts[Self::index(from, to)]
    }

    /// Count the edge from `from` to `to` `by` times, and its recent count.
    pub fn count(&mut self, from: BlockId, to: BlockId, by: u16) -> u16 {
        let counter = &mut self.counts[Self::index(from, to)];
        *counter = counter.saturating_add(by);
        let recent = *counter;
        self.since += by as u32;
        if self.since >= EDGE_DECAY {
            self.since = 0;
            self.counts.iter_mut().for_each(|count| *count >>= 1);
        }
        recent
    }
}

#[derive(Debug)]
pub struct JitInfo {
    pub buffer: Option<ExecutableBuffer>,
    pub entry: Option<JitExec>,
    pub hotness: std::cell::Cell<usize>,
}

impl JitInfo {
    pub fn new() -> Self {
        JitInfo {
            buffer: None,
            entry: None,
            hotness: Cell::new(INITIAL_HOTNESS),
        }
    }
}

pub type JitExec = for<'a, 'src, 'intern> extern "rust-preserve-none" fn(&'a mut RunState<'src, 'intern>, *const LBoxed<'src, 'intern>) -> u64;

pub fn get_ptr_from_closure(f: &dyn for <'a, 'b, 'src, 'intern> Fn(&mut Owner, &'b mut RunState<'src, 'intern>)) -> (*const (), usize, usize) {
    let (addr, meta) = (f as *const dyn for <'a, 'b, 'src, 'intern> Fn(&mut Owner, &'b mut RunState<'src, 'intern>)).to_raw_parts();
    #[derive(Debug)]
    #[repr(C)]
    struct RawMeta {
        vtable: &'static [usize; 8],
    }
    unsafe {
        let vtable = std::mem::transmute::<_, RawMeta>(meta);
        let call = vtable.vtable[4];
        return (addr, vtable.vtable as &_ as *const _ as usize, call);
    }
}

// Note [Thunk stitching]
// ~~~~~~~~~~~~~~~~~~~~~~
// A thunk compiled into JIT code exits to the interpreter, which forces it,
// but forcing rewrites residuals, not JIT code: a thunk forced after its block
// was compiled would exit there every time, and a side exit taken often would
// run through the interpreter on every pass.
//
// So a thunk's JIT code starts with five bytes of nops (`NOP5`), room for a
// `jmp rel32`, before it stores the window's dirty registers and exits; the
// site keeps the window the thunk leaves. Forcing a thunk in a block with JIT
// code leaves a jump where it was, whatever guard it adds starting a new block,
// and every thunk made a jump goes through `jump_thunk`, which links its site
// to the target: now if the target has JIT code, else once it does. Linking
// makes the nops a jump to the site's own compensation code, the transfer a
// compiled jump would do from the thunk's window to the target's entry window
// (a value both keep in a register is neither stored nor loaded), then a jump
// into the target: the path stays in JIT code from then on.
//
// A target compiled with a thunk waiting to be linked into it, the thunk whose
// path got it hot, plans its region from that thunk's window: it is the hint
// its entry window starts from (see Note [Trace allocation]).

// Note [Snapshots]
// ~~~~~~~~~~~~~~~~
// Flushing the window, storing its dirty registers to their slots, is data:
// which registers go to which slots. A snapshot is that data, and the location
// of the flush, as an entry of the region's pool; a flush through one is a call
// with the snapshot's address in rax to the `flush_snapshot` all regions share,
// which does the stores, sets `current_off` to the location's offset, and
// returns with every register as it was. It is code only to find its data, but
// slower than the stores inline: saving the window and looping over the stores
// costs more than the stores do, so a flush on a path that runs often stays
// inline.
//
// An exit, which runs rarely, flushes through a snapshot: a thunk is only its
// `NOP5` and a jump, with its snapshot's address in rax, to the shared
// `exit_snapshot`, which flushes through the snapshot and exits the region
// trapping at the snapshot's location.
//
// rax is free for the address: as `SCRATCH` it holds no value between moves.
//
// A store of an unboxed register names its XMM half, which `flush_snapshot`
// saves next to the general registers and boxes as it stores it. See Note
// [Unboxed doubles].

/// A five-byte nop: the room a thunk site leaves for a `jmp rel32`.
const NOP5: [u8; 5] = [0x0f, 0x1f, 0x44, 0x00, 0x00];

/// The address the JIT passes as an `&mut Owner` argument: the token is
/// zero-sized, so any non-null aligned address is one. See `crate::forge_owner`.
const FORGED_OWNER: i64 = core::mem::align_of::<Owner>() as i64;

pub struct JitHelper;
impl JitHelper {
    pub unsafe extern "C" fn check_guard(state: *mut (), idx: usize, expected: LType) -> bool {
        unsafe {
            //println!("state {:?} idx {} {}", state, idx, expected);
            let state = state as *mut RunState;
            let rs = &*state;
            let val = &rs.vals[rs.base + idx];
            val.unbox().typeof_() == expected
        }
    }
    pub unsafe extern "C" fn check_epoch(state: *mut (), tab: usize, href: u8, place: u16) -> bool {
        unsafe {
            //println!("state {:?} {} {}", state, tab, href);
            let state = state as *mut RunState;
            // Forge an owner
            let mut owner = ();
            let owner = (&raw mut owner as *mut Owner).as_ref_unchecked();
            let rs = &*state;
            rs.witness_holds(owner, tab, crate::vm::Place::from_bits(place), href)
        }
    }
    pub unsafe extern "C" fn check_hash_guard(state: *mut (), tab: usize, href: u8, expected: LType, key: u64) -> bool {
        unsafe {
            let state = state as *mut RunState;
            // Forge an owner
            let mut owner = ();
            let owner = (&raw mut owner as *mut Owner).as_ref_unchecked();
            let rs = &*state;
            rs.witness_entry_holds(owner, tab, href, key, expected)
        }
    }

    /// Run a window op whose stencil the copier rejected, through its
    /// interpreter path: operands from their stack homes, outputs flushed.
    pub unsafe extern "C" fn window_interp(state: *mut (), op: *const (), vtable: *const ()) {
        unsafe {
            let op: *const dyn Window = core::ptr::from_raw_parts(op, core::mem::transmute(vtable));
            let owner = crate::forge_owner();
            let state = &mut *(state as *mut RunState<'static, 'static>);
            (*op).interp(owner, state);
        }
    }

    /// Incremental GC safepoint from JIT'd code. The roots (state + specializer)
    /// were published before entering the JIT and the value stack is mutated in
    /// place, so `step_published` traces the live state. See Note [GC roots].
    pub unsafe extern "C" fn gc_safepoint() {
        unsafe {
            let owner = crate::forge_owner();
            GcCtx::assume_rooted().step_published(owner);
        }
    }

    /// A call from JIT code to whatever slot `a` holds.
    /// * A native is called and returns `1`.
    /// * A Lua function who has JIT code has a frame pushed, and returns the function pointer.
    /// * Anything else (a function not compiled yet, a `__call`) returns 0 and should cause a
    ///   bailout for the interpreter to call.
    pub unsafe extern "C" fn dynamic_call(spec: *mut (), state: *mut (), ret: u64, a: u16, b: u16, c: u16) -> usize {
        unsafe {
            let spec = &mut *(spec as *mut Specializer<'static, 'static>);
            let state = &mut *(state as *mut RunState<'static, 'static>);
            let owner = crate::forge_owner();
            match state.vals[state.base + a as usize].unbox() {
                LValue::NClosure(ncall) => {
                    state.call_native(ncall.native(), a, b, c, owner);
                    // A tripped watchpoint exits, past the call's `Arrive`. See Note [Watched
                    // tables].
                    if crate::vm::TRIPPED.load(std::sync::atomic::Ordering::Relaxed) {
                        state.trap = true;
                        state.current_off = (Location::unpack(PackedLocation::from_bits(ret as usize)).1 + 1) as _;
                    }
                    1
                }
                // Inside frames JIT code called, the interpreter makes the call, once the callstack
                // is whole. See Note [Frame ops].
                LValue::LClosure(_) if state.jit_depth > 0 => 0,
                LValue::LClosure(lclos) => {
                    let Some(entry) = spec.lua_entry(owner, &lclos) else { return 0 };
                    let ret = PackedLocation::from_bits(ret as usize);
                    state.call_lua(owner, ret, a, b);
                    entry as usize
                }
                _ => 0,
            }
        }
    }

    /// The entry of the frame a call from JIT code made, which a bailout is unwinding, from what
    /// the call kept on the native stack at `kept` (the frame's caller's hash witnesses' top and
    /// base, base, and closure, in that order up the stack) and its return location `ret`. Gives
    /// back the bailout's `exit`, for the call to leave with. See Note [Frame ops].
    pub unsafe extern "C" fn unwind_frame(state: *mut (), kept: *const u64, ret: u64, exit: u64) -> u64 {
        unsafe {
            let state = &mut *(state as *mut RunState<'static, 'static>);
            let kept = core::slice::from_raw_parts(kept, 4);
            let clos = crate::vm::Tc(crate::gc::Gc::from_addr(kept[3]));
            state.unwind_jit_frame(clos, kept[2] as usize, kept[1] as usize, kept[0] as usize, crate::vm::Return::To(Location::unpack(PackedLocation::from_bits(ret as usize))));
            exit
        }
    }

    /// `RunState::own_frame`, of the frame an inlined call's code made a call's, its `len`
    /// witnesses' moves at `witnesses`. See Note [Sealed inlined calls].
    pub unsafe extern "C" fn own_frame(state: *mut (), witnesses: *const (u8, u8), len: usize) {
        unsafe {
            let state = &mut *(state as *mut RunState<'static, 'static>);
            state.own_frame(crate::forge_owner(), core::slice::from_raw_parts(witnesses, len));
        }
    }

    /// The entry of the frame of the innermost inlined call JIT code is in, written as it unwinds
    /// a bailout, from what its code keeps on the native stack at `kept` (as `adopt_inlined` lays
    /// it out). See Note [Inlined calls].
    /// Fill the upvalue cells `cells` names, of JIT code `depth` inlined calls deep: each frame's
    /// upvalue of its closure, the running one for the innermost frame, else the one `kept`
    /// keeps for it (as `RunState::adopt_inlined` lays them out). The cells are below `rbp`, the
    /// activation's frame pointer. See Note [Upvalue cells].
    pub unsafe extern "C" fn fill_cells(state: *mut (), kept: *const u64, rbp: *mut u64, cells: u32, depth: usize) {
        unsafe {
            let state = &*(state as *const RunState<'static, 'static>);
            let owner = crate::forge_owner();
            let mut cells = cells;
            while cells != 0 {
                let cell = cells.trailing_zeros() as usize;
                cells &= cells - 1;
                let (frame, upvalue) = (cell / crate::specialize::UPVALUE_CELLS, cell % crate::specialize::UPVALUE_CELLS);
                if frame > depth {
                    break;
                }
                let clos = match frame == depth {
                    true => state.clos.clone(),
                    false => Tc(crate::gc::Gc::from_addr(*kept.add(crate::vm::INLINE_KEPT * (depth - 1 - frame) + 5))),
                };
                if upvalue < clos.ro(owner).upvalues.len() {
                    *rbp.sub(cell_slot(cell)) = state.upvalue_of(owner, &clos, upvalue).bits();
                }
            }
        }
    }

    /// Debug builds: check that upvalue cell `cell`, which JIT code just read `value` from,
    /// holds upvalue `index` of the running closure. See Note [Upvalue cells].
    #[cfg(debug_assertions)]
    pub unsafe extern "C" fn check_cell(state: *mut (), value: u64, index: usize, cell: usize) {
        unsafe {
            let state = &*(state as *const RunState<'static, 'static>);
            let owner = crate::forge_owner();
            let held = state.upvalue(owner, index);
            assert_eq!(held.bits(), value, "upvalue cell {cell} (depth {}, upvalue {index}) holds {:?}, not the upvalue's {:?}", cell / crate::specialize::UPVALUE_CELLS, LBoxed::from_bits(value), held);
        }
    }

    pub unsafe extern "C" fn unwind_inlined(state: *mut (), kept: *const u64) {
        unsafe {
            let state = &mut *(state as *mut RunState<'static, 'static>);
            let kept = core::slice::from_raw_parts(kept, crate::vm::INLINE_KEPT);
            let clos = crate::vm::Tc(crate::gc::Gc::from_addr(kept[5]));
            state.unwind_jit_frame(clos, kept[4] as usize, kept[3] as usize, kept[2] as usize, crate::vm::Return::Inlined(kept[1]));
        }
    }

    /// `RunState::adopt_inlined`, of `depth` inlined calls' entries, into the native stack at
    /// `kept`, entering JIT code in the innermost. See Note [Inlined calls].
    pub unsafe extern "C" fn adopt_inlined(state: *mut (), kept: *mut u64, depth: usize) {
        unsafe {
            let state = &mut *(state as *mut RunState<'static, 'static>);
            state.adopt_inlined(core::slice::from_raw_parts_mut(kept, crate::vm::INLINE_KEPT * depth + 1), depth);
        }
    }

    /// Raise `error`, a native's, called from JIT code. See Note [Errors].
    pub unsafe extern "C" fn raise(state: *mut (), error: u64) {
        unsafe {
            let state = &mut *(state as *mut RunState<'static, 'static>);
            state.raise(LBoxed::from_bits(error));
        }
    }

    /// A call from JIT code of the native `nf` taking every result, through
    /// `call_native`: there may be more than the call's slots.
    pub unsafe extern "C" fn native_call(state: *mut (), nf: usize, a: u16, b: u16) {
        unsafe {
            let state = &mut *(state as *mut RunState<'static, 'static>);
            let nf: crate::vm::NativeFunc = core::mem::transmute(nf);
            state.call_native(nf, a, b, 0, crate::forge_owner());
            // A tripped watchpoint exits, after the call. See Note [Watched tables].
            if crate::vm::TRIPPED.load(std::sync::atomic::Ordering::Relaxed) {
                state.trap = true;
            }
        }
    }

    /// A `LuaCall` from JIT code compiled before its callee's version had code,
    /// until the site is linked to it (Note [Call linking]), or whose version it
    /// hadn't found: the version's code if it has some now, its frame pushed,
    /// else as `dynamic_call`. `ret` names the call, as the residual before it.
    /// See Note [Call sites].
    /// The code of R(A)'s entry, if R(A) is a Lua function that isn't vararg and its entry has
    /// some: a `Call` to it is then a `LuaCall` found as it runs. Else 0. See Note [Call sites].
    pub unsafe extern "C" fn lua_code(spec: *mut (), state: *mut (), a: u16) -> usize {
        unsafe {
            let spec = &mut *(spec as *mut Specializer<'static, 'static>);
            let state = &*(state as *const RunState<'static, 'static>);
            let owner = crate::forge_owner();
            match state.vals[state.base + a as usize].unbox() {
                LValue::LClosure(lclos) if (*lclos.ro(owner).prototype).is_vararg == 0 => spec.lua_entry(owner, &lclos).map_or(0, |code| code as usize),
                _ => 0,
            }
        }
    }

    pub unsafe extern "C" fn lua_call(spec: *mut (), state: *mut (), ret: u64, a: u16, b: u16, c: u16) -> usize {
        unsafe {
            let specializer = &mut *(spec as *mut Specializer<'static, 'static>);
            let Location(BlockId(block), after) = Location::unpack(PackedLocation::from_bits(ret as usize));
            let call = after - 1;
            if let Residual::LuaCall { entry: CallEntry::Block(entry), .. } = &specializer.blocks[block].instructions[call] {
                if let Some(code) = specializer.blocks[entry.0].jit_info.entry {
                    let state = &mut *(state as *mut RunState<'static, 'static>);
                    // As `dynamic_call`'s. See Note [Frame ops].
                    if state.jit_depth > 0 {
                        return 0;
                    }
                    let owner = crate::forge_owner();
                    state.call_lua(owner, PackedLocation::from_bits(ret as usize), a, b);
                    return code as usize;
                }
            }
            Self::dynamic_call(spec, state, ret, a, b, c)
        }
    }
}

type Assembler = dynasmrt::VecAssembler::<dynasmrt::x64::X64Relocation>;

/// Write a line to `window_dump.txt` (feature `window_dump`, `just
/// window-dump`): each compiled block's window allocation.
macro_rules! window_dump {
    ($jctx:expr, $($arg:tt)*) => {
        #[cfg(feature = "window_dump")]
        if let Some(dump) = &$jctx.window_dump {
            writeln!(dump.borrow_mut(), $($arg)*).ok();
        }
    };
}

/// Note what the code `$ops` assembles next is, for the disassembly (feature
/// `jit_disasm`).
macro_rules! jit_note {
    ($jctx:expr, $ops:expr, $($arg:tt)*) => {
        #[cfg(feature = "jit_disasm")]
        $jctx.disasm.note($ops.offset().0, format!($($arg)*));
    };
}

/// Allocator code as one line, for `window_dump!`.
#[cfg(feature = "window_dump")]
fn emits_line(emits: &[Emit]) -> String {
    emits.iter().map(ToString::to_string).collect::<Vec<_>>().join("; ")
}

/// Count how often the allocator code emitted next runs (feature `window_dump`):
/// ` #id`, for its dump line, of a counter incremented just before it, whose
/// total the dump ends with. Nothing for no code. Clobbers rax and the flags.
macro_rules! window_count {
    ($jctx:expr, $ops:expr, $emits:expr) => {{
        #[cfg(feature = "window_dump")]
        let id = if $emits.is_empty() { String::new() } else { format!(" #{}", window_count(&$jctx.window_counts, $ops)) };
        #[cfg(not(feature = "window_dump"))]
        let id = "";
        id
    }};
}

/// For code laid out elsewhere, `window_count!` without the count: its id in
/// the dump, and the counter's address for that code's `emit_count`.
macro_rules! window_deferred {
    ($jctx:expr, $emits:expr) => {{
        #[cfg(feature = "window_dump")]
        let counted = if $emits.is_empty() {
            (String::new(), None)
        } else {
            let (id, at) = window_counter(&$jctx.window_counts);
            (format!(" #{id}"), Some(at))
        };
        #[cfg(not(feature = "window_dump"))]
        let counted: (&str, Option<i64>) = ("", None);
        counted
    }};
}

/// A new window dump counter: its id, and its address.
#[cfg(feature = "window_dump")]
fn window_counter(counts: &std::cell::RefCell<Vec<Box<std::sync::atomic::AtomicU64>>>) -> (usize, i64) {
    let mut counts = counts.borrow_mut();
    let counter = Box::new(std::sync::atomic::AtomicU64::new(0));
    let at = counter.as_ptr() as i64;
    counts.push(counter);
    (counts.len() - 1, at)
}

#[cfg(feature = "window_dump")]
fn window_count(counts: &std::cell::RefCell<Vec<Box<std::sync::atomic::AtomicU64>>>, ops: &mut Assembler) -> usize {
    let (id, at) = window_counter(counts);
    emit_count(ops, at);
    id
}

/// Count one more run of the code here on the window dump counter at `at`.
fn emit_count(ops: &mut Assembler, at: i64) {
    dynasm!(ops
        ; .arch x64
        ; mov rax, QWORD at
        ; inc QWORD [rax]
    );
}

/// The window registers `w0..w7` in the order the stencil ABI passes them (the
/// `rust-preserve-none` arguments after state, base and the pinned tag in r12,
/// r13, r14), then `SCRATCH`: rax, which every stencil clobbers (LLVM loads its
/// `become` target into it), so it only holds a value within one sequence of
/// moves.
const WINDOW_REGS: [u8; WINDOW + 1] = [
    15, /* r15 */ 7, /* rdi */ 6, /* rsi */ 2, /* rdx */ 1, /* rcx */
    8, /* r8 */ 9, /* r9 */ 11, /* r11 */ 0, /* rax */
];

/// An entry of the pool emitted after a compiled region's code, a multiple of 8
/// bytes.
enum PoolEntry {
    Value(u64),
    /// The absolute address of a label.
    Address(DynamicLabel),
    /// A window flush. See Note [Snapshots].
    Snapshot(Snapshot),
    /// A site's record: the absolute address of where each of its exits goes,
    /// then the displacement from the record to each capture's value entry, as
    /// an `i32`. See Note [Cold stencils].
    /// With the op's name and captures, for disassembly.
    Record([DynamicLabel; EXITS], SmallVec<[DynamicLabel; 4]>, &'static str, Captures),
}

/// A window flush, which `flush_snapshot` does. See Note [Snapshots].
struct Snapshot {
    /// Where the flush is.
    location: PackedLocation,
    /// How many inlined calls deep it is. See Note [Inlined calls].
    depth: usize,
    /// The window register index, whether its value is unboxed, and slot of
    /// each store, past the running frame's base.
    stores: Vec<(usize, bool, isize)>,
}

impl Snapshot {
    /// Its pool bytes: `location`, its top `u16` the depth, the store count as a `u32`, then a
    /// `u16` slot and `u16` register index for each store, padded to 8 bytes. The index of a
    /// register's XMM half is `WINDOW` past its own.
    fn bytes(&self) -> Vec<u8> {
        let location = self.location.bits() as u64;
        assert!(location >> 48 == 0, "a location past 48 bits");
        let mut bytes = (location | (self.depth as u64) << 48).to_le_bytes().to_vec();
        bytes.extend(u32::try_from(self.stores.len()).unwrap().to_le_bytes());
        for &(reg, unboxed, slot) in &self.stores {
            bytes.extend(i16::try_from(slot).expect("a slot in an i16").to_le_bytes());
            bytes.extend(u16::try_from(reg + if unboxed { WINDOW } else { 0 }).unwrap().to_le_bytes());
        }
        bytes.resize(bytes.len().next_multiple_of(8), 0);
        bytes
    }
}

/// The pool of a compiled region: its entries in order, each equal value once;
/// and its code off every hot path, laid out after its blocks.
#[derive(Default)]
struct Pool {
    entries: Vec<(DynamicLabel, PoolEntry)>,
    values: HashMap<u64, DynamicLabel, FxBuildHasher>,
    stubs: Vec<(DynamicLabel, Stub)>,
    /// The region's exit for code each number of inlined calls deep: writing those calls'
    /// entries, then leaving. See Note [Inlined calls].
    exits: Vec<DynamicLabel>,
    /// The most inlined calls deep the region's code is, past which it has no exits.
    deepest: usize,
    /// The cold code of each emitted op on each assignment of registers this region lays out, as
    /// `JitContext::emitted_colds` keys them.
    colds: HashMap<(&'static str, SmallVec<[u8; WINDOW]>), DynamicLabel, FxBuildHasher>,
}

/// Code a region lays out after its blocks, off its hot paths.
enum Stub {
    /// A `PatchableJump`'s exit to the interpreter, with `snapshot`, once unlinked.
    Exit { snapshot: DynamicLabel },
    /// The way from a copy into its cold stencil, or an emitted op's cold code: the site's
    /// record's address into `cold_site`, then the jump. See Note [Cold stencils].
    ColdEntry { record: DynamicLabel, cold: JumpTo },
    /// An emitted op's cold code on `regs`, which every site of it on those registers shares,
    /// `key` its key in `JitContext::emitted_colds`: the site's record's address into r10, then
    /// the code. See Note [Emitted ops].
    EmittedCold { cold: crate::emitted::Cold, regs: SmallVec<[u8; WINDOW]>, key: (&'static str, SmallVec<[u8; WINDOW]>) },
    /// The way an op's exit takes, off the hot path, to a target of the
    /// `Select` or `Branch` after it: out of its copy's alignment if `aligned`,
    /// the window's moves, then the jump. See Note [Window exits].
    /// With `count`, the window dump's counter of its moves.
    Way { aligned: bool, moves: SmallVec<[Emit; 16]>, to: JumpTo, count: Option<i64>, offset: usize },
    /// An exit of an op that selects with no `Select` or `Branch` after it:
    /// out of its copy's alignment if `aligned`, the exit to `select`, then on
    /// at `join`. See Note [Window exits].
    Select { aligned: bool, exit: usize, join: DynamicLabel },
}

/// How many slots past the base of the frame of the code a window is of the frame of the code
/// past `res` is, `offset` before it: the window names slots from that base, so a value keeps its
/// name across an inlined call. See Note [Inlined calls].
pub(crate) fn offset_past(res: &Residual, offset: usize) -> usize {
    match res {
        Residual::Inline { a, .. } => offset + *a as usize + 1,
        Residual::InlineReturn { call, .. } => offset - (*call as usize + 1),
        Residual::Uninline { a, .. } => offset - (*a as usize + 1),
        Residual::Enter(by) => offset + *by as usize,
        Residual::Leave(by) => offset - *by as usize,
        _ => offset,
    }
}

/// Where a jump to a block goes: its code, or a label it will have.
enum JumpTo {
    Code(usize),
    Label(DynamicLabel),
}

impl Pool {
    /// The label of an entry holding `value`.
    fn value(&mut self, ops: &mut Assembler, value: u64) -> DynamicLabel {
        *self.values.entry(value).or_insert_with(|| {
            let label = ops.new_dynamic_label();
            self.entries.push((label, PoolEntry::Value(value)));
            label
        })
    }

    /// The label of a new entry holding `value`, shared with no other, to be patched.
    fn own(&mut self, ops: &mut Assembler, value: u64) -> DynamicLabel {
        let label = ops.new_dynamic_label();
        self.entries.push((label, PoolEntry::Value(value)));
        label
    }

    /// The label of a new entry holding the absolute address of `target`.
    fn address(&mut self, ops: &mut Assembler, target: DynamicLabel) -> DynamicLabel {
        let label = ops.new_dynamic_label();
        self.entries.push((label, PoolEntry::Address(target)));
        label
    }

    /// The label of a new entry holding the record of a site whose exits go
    /// to `exits`, with `captures`. See Note [Cold stencils].
    fn record(&mut self, ops: &mut Assembler, exits: [DynamicLabel; EXITS], name: &'static str, captures: &Captures) -> DynamicLabel {
        let values = captures.iter().map(|&value| self.value(ops, value)).collect();
        let label = ops.new_dynamic_label();
        self.entries.push((label, PoolEntry::Record(exits, values, name, captures.clone())));
        label
    }

    /// The label of a new entry holding the snapshot of `stores` at
    /// `location`. See Note [Snapshots].
    fn snapshot(&mut self, ops: &mut Assembler, location: Location, depth: usize, offset: usize, stores: impl IntoIterator<Item = Emit>) -> DynamicLabel {
        let stores = stores.into_iter().map(|emit| match emit {
            Emit::Store { slot, reg, unboxed } => (reg, unboxed, slot as isize - offset as isize),
            emit => unreachable!("a flush only stores, not {emit:?}"),
        }).collect();
        let label = ops.new_dynamic_label();
        self.entries.push((label, PoolEntry::Snapshot(Snapshot { location: location.pack(), depth, stores })));
        label
    }
}

/// Whether window ops are copied as stencils at all. Not in a build with debug
/// assertions, whose stencils are unoptimized and too big to copy, nor with
/// `immediate_jit`, which compiles every block, more code than the JIT buffer
/// holds: every window op then runs through its interpreter path, as one the
/// copier rejects does.
const COPIES: bool = !cfg!(debug_assertions) && !cfg!(feature = "immediate_jit");

/// Window-op stencils copied out of this executable, by stencil address, with
/// the `SKIP` each runs at.
#[derive(Default)]
pub struct Stencils {
    image: Option<Result<Image, StencilError>>,
    /// Each stencil's body, by the stencil's address, its cold stencil's and its fall-through exit:
    /// ops whose hot stencils are the same code, which the compiler gives one address, can have
    /// different cold paths, which their bodies jump to.
    bodies: HashMap<(usize, Option<usize>, usize), (usize, Result<Rc<Body>, StencilError>), FxBuildHasher>,
    /// Each window op the JIT has compiled, by address, and the op it copies
    /// for it (see `effective`); the op kept so its address isn't reused.
    twins: HashMap<usize, (Rc<dyn Window>, Rc<dyn Window>), FxBuildHasher>,
}

impl Stencils {
    /// The op the JIT copies for `op`: its twin, which takes some operands
    /// unboxed, if it has one whose stencils copy, else `op` itself, the same
    /// each time. See Note [Unboxed doubles].
    fn effective(&mut self, op: &Rc<dyn Window>) -> Rc<dyn Window> {
        let key = Rc::as_ptr(op) as *const () as usize;
        if let Some((_, w)) = self.twins.get(&key) {
            return w.clone();
        }
        let w = match op.twin() {
            Some(twin) if !usable_skips(self, &*twin).is_empty() => twin,
            _ => op.clone(),
        };
        self.twins.insert(key, (op.clone(), w.clone()));
        w
    }

    /// The body of `op`'s stencil at `skip`, falling through to its exit
    /// `fall_exit`. See Note [Exit stencils].
    fn body(&mut self, op: &dyn Window, skip: usize, fall_exit: usize) -> Result<Rc<Body>, StencilError> {
        if !COPIES {
            return Err(StencilError::Disabled);
        }
        let image = self.image.get_or_insert_with(Image::load).as_ref().map_err(Clone::clone)?;
        self.bodies
            .entry((op.stencil(skip), op.cold(skip), fall_exit))
            .or_insert_with(|| {
                let body = unsafe { stencil_body(image, op, skip, fall_exit) }
                    .map(Rc::new)
                    .inspect_err(|e| warn!("window op not copied, calling its body instead: {e}"));
                (skip, body)
            })
            .1
            .clone()
    }

    /// Each stencil copied: its address, `SKIP`, and the body splatted.
    #[cfg(feature = "jit_disasm")]
    fn copied(&self) -> impl Iterator<Item = (usize, usize, &Body)> {
        self.bodies.iter().filter_map(|(&(addr, _, _), (skip, body))| Some((addr, *skip, &**body.as_ref().ok()?)))
    }
}

/// Load the pinned tag's register, r14: on entering a region, and after a
/// frame op. See Note [Pinned tag].
// Note [Upvalue cells]
// ~~~~~~~~~~~~~~~~~~~~
// Code reading an upvalue more than once would reload it each time through its closure and
// upvalue. Each activation of JIT code keeps the values of upvalues in cells on its native stack
// instead, below its frame pointer: one per upvalue of each of its frames, its own and each inlined
// call's, by its inlined depth and index (the first `UPVALUE_CELLS` of each frame's).
//
// A cell is a place the context knows (`Root::Cell`). It holds its upvalue's value where the
// context has it in the upvalue's class, and a load reads it there. A load through the upvalue
// and a store into the upvalue put the value in its cell too. Whatever may change an upvalue
// without its cell forgets the cell: a write to a slot an upvalue may be open onto, a store into
// another upvalue, a call.
//
// An inlined call's frame starts with its cells empty. Until a load or store fills one, a load of
// an upvalue open onto a caller's slot reads that slot, which the window may hold.
//
// Where JIT code is entered, the JIT fills from the upvalues the cells the entry's context has,
// and every cell of each frame it is inlined into. A caller relies on its own cells after an
// inlined call returns, though the loads that filled them may have run before the code was
// entered. Interpreted, every load reads the upvalue. Debug builds check each cell a load reads.

/// What a window op does with an upvalue's cell, besides its body. See Note [Upvalue cells].
enum CellOp {
    /// Loads the upvalue's value from its cell in place of its body.
    Load(usize),
    /// Stores its only operand, the upvalue's value, into the cell after its body.
    Store(usize),
}

/// What `op` does with an upvalue's cell, if anything.
fn cell_op(op: &dyn Window) -> Option<CellOp> {
    let cell = |op: &dyn Window| op.captures().get(1).copied().filter(|&cell| cell != crate::generators::NO_CELL as u64).map(|cell| cell as usize);
    match op.name() {
        "UpvalCell" => cell(op).map(CellOp::Load),
        "GetUpval" | "SetUpval" => cell(op).map(CellOp::Store),
        _ => None,
    }
}

/// The words below the frame pointer of an activation's upvalue cell `cell`: past the saved
/// `rbx`, and above the saved `r13`, which the code after an inlined call finds at the stack's top.
fn cell_slot(cell: usize) -> usize {
    2 + cell
}

/// The spill slots of an activation, for SSA values (see Note [Window allocation]): an even
/// number, so its frame stays as aligned as its cells leave it. Every activation has them, as code
/// lowered from SSA runs in the frame of whatever region's code jumped to it.
const SPILLS: usize = 16;
const _: () = assert!(SPILLS % 2 == 0);

/// The words an activation reserves below its saved `rbx`: its upvalue cells, then its spill slots.
const FRAME_WORDS: usize = crate::specialize::CELLS + SPILLS;

/// The displacement from the frame pointer of spill slot `spill`, past the upvalue cells.
fn spill_disp(spill: u16) -> i32 {
    assert!((spill as usize) < SPILLS, "spill slot {spill} past the frame's {SPILLS}");
    cell_disp(crate::specialize::CELLS + spill as usize)
}

/// The displacement from the frame pointer of upvalue cell `cell`.
fn cell_disp(cell: usize) -> i32 {
    -((cell_slot(cell) * 8) as i32)
}

/// Fill the upvalue cells `cells` of JIT code `depth` inlined calls deep, the window's registers
/// kept, from the frame entries kept at `rsp`. See Note [Upvalue cells].
fn emit_fill_cells(ops: &mut Assembler, cells: u32, depth: usize) {
    if cells == 0 {
        return;
    }
    emit_keeping_window(ops, |ops| dynasm!(ops
        ; .arch x64
        ; mov rdi, r12
        ; lea rsi, [rsp + 0x80]
        ; mov rdx, rbp
        ; mov ecx, cells as i32
        ; mov r8d, depth as i32
        ; call extern (JitHelper::fill_cells as *const () as usize)
    ));
}

/// Debug builds: check that the upvalue cell `cell` the window register `reg` was just loaded
/// from holds upvalue `index` of the running closure. See Note [Upvalue cells].
fn emit_check_cell(ops: &mut Assembler, reg: u8, index: usize, cell: usize) {
    #[cfg(debug_assertions)]
    emit_keeping_window(ops, |ops| dynasm!(ops
        ; .arch x64
        ; mov rsi, Rq(reg)
        ; mov rdi, r12
        ; mov rdx, QWORD index as i64
        ; mov rcx, QWORD cell as i64
        ; call extern (JitHelper::check_cell as *const () as usize)
    ));
    let _ = (ops, reg, index, cell);
}

/// `call` emitted keeping the window's registers, general and XMM, as a native call doesn't.
/// `rsp` is 0x80 past what it was before `call` runs.
fn emit_keeping_window(ops: &mut Assembler, call: impl FnOnce(&mut Assembler)) {
    dynasm!(ops
        ; .arch x64
        ; sub rsp, 0x40
        ; vmovq QWORD [rsp], xmm0
        ; vmovq QWORD [rsp + 0x8], xmm1
        ; vmovq QWORD [rsp + 0x10], xmm2
        ; vmovq QWORD [rsp + 0x18], xmm3
        ; vmovq QWORD [rsp + 0x20], xmm4
        ; vmovq QWORD [rsp + 0x28], xmm5
        ; vmovq QWORD [rsp + 0x30], xmm6
        ; vmovq QWORD [rsp + 0x38], xmm7
        ; push r15
        ; push rdi
        ; push rsi
        ; push rdx
        ; push rcx
        ; push r8
        ; push r9
        ; push r11
    );
    call(ops);
    dynasm!(ops
        ; .arch x64
        ; pop r11
        ; pop r9
        ; pop r8
        ; pop rcx
        ; pop rdx
        ; pop rsi
        ; pop rdi
        ; pop r15
        ; vmovq xmm0, QWORD [rsp]
        ; vmovq xmm1, QWORD [rsp + 0x8]
        ; vmovq xmm2, QWORD [rsp + 0x10]
        ; vmovq xmm3, QWORD [rsp + 0x18]
        ; vmovq xmm4, QWORD [rsp + 0x20]
        ; vmovq xmm5, QWORD [rsp + 0x28]
        ; vmovq xmm6, QWORD [rsp + 0x30]
        ; vmovq xmm7, QWORD [rsp + 0x38]
        ; add rsp, 0x40
    );
}

fn emit_pin(ops: &mut Assembler) {
    dynasm!(ops
        ; .arch x64
        ; mov r14, QWORD LBoxed::NUMBER_TAG as i64
    );
}

/// The XMM register paired with window register `r`, as `WINDOW_REGS` names
/// its general register: xmm`r`, the stencil ABI's `x{r}`, and for `SCRATCH`
/// xmm15, which no stencil takes. See Note [Unboxed doubles].
fn xmm(r: usize) -> u8 {
    if r == SCRATCH { 15 } else { r as u8 }
}

/// Key `key`'s home, at frame offset `offset`: its displacement from the running frame's base, the
/// window naming a slot from its own frame's.
fn home(key: usize, offset: usize) -> i32 {
    assert!(key < SLOT_KEYS, "an SSA value's home");
    (key as isize - offset as isize) as i32 * 8
}

/// Emit an allocator instruction other than `Emit::Op`. Boxing subtracts the
/// pinned tag and unboxing adds it, as `LBoxed` does (see Note [Pinned tag]), through r10, never a window register.
fn emit_window_move(ops: &mut Assembler, emit: Emit, offset: usize) {
    let reg = |r: usize| WINDOW_REGS[r];
    let home = |key: usize| home(key, offset);
    match emit {
        Emit::Load { reg: r, slot, unboxed: false } => dynasm!(ops
            ; .arch x64
            ; mov Rq(reg(r)), QWORD [r13 + home(slot)]
        ),
        Emit::Load { reg: r, slot, unboxed: true } => dynasm!(ops
            ; .arch x64
            ; mov r10, QWORD [r13 + home(slot)]
            ; add r10, r14
            ; vmovq Rx(xmm(r)), r10
        ),
        Emit::Store { slot, reg: r, unboxed: false } => dynasm!(ops
            ; .arch x64
            ; mov QWORD [r13 + home(slot)], Rq(reg(r))
        ),
        Emit::Store { slot, reg: r, unboxed: true } => dynasm!(ops
            ; .arch x64
            ; vmovq r10, Rx(xmm(r))
            ; sub r10, r14
            ; mov QWORD [r13 + home(slot)], r10
        ),
        Emit::Reload { reg: r, spill, unboxed: false } => dynasm!(ops
            ; .arch x64
            ; mov Rq(reg(r)), QWORD [rbp + spill_disp(spill)]
        ),
        Emit::Reload { reg: r, spill, unboxed: true } => dynasm!(ops
            ; .arch x64
            ; mov r10, QWORD [rbp + spill_disp(spill)]
            ; add r10, r14
            ; vmovq Rx(xmm(r)), r10
        ),
        Emit::Spill { spill, reg: r, unboxed: false } => dynasm!(ops
            ; .arch x64
            ; mov QWORD [rbp + spill_disp(spill)], Rq(reg(r))
        ),
        Emit::Spill { spill, reg: r, unboxed: true } => dynasm!(ops
            ; .arch x64
            ; vmovq r10, Rx(xmm(r))
            ; sub r10, r14
            ; mov QWORD [rbp + spill_disp(spill)], r10
        ),
        Emit::Move { dst, src } => match (dst.unboxed, src.unboxed) {
            (false, false) => dynasm!(ops
                ; .arch x64
                ; mov Rq(reg(dst.reg)), Rq(reg(src.reg))
            ),
            (true, true) => dynasm!(ops
                ; .arch x64
                ; vmovaps Rx(xmm(dst.reg)), Rx(xmm(src.reg))
            ),
            (true, false) => dynasm!(ops
                ; .arch x64
                ; lea r10, [Rq(reg(src.reg)) + r14]
                ; vmovq Rx(xmm(dst.reg)), r10
            ),
            (false, true) => dynasm!(ops
                ; .arch x64
                ; vmovq Rq(reg(dst.reg)), Rx(xmm(src.reg))
                ; sub Rq(reg(dst.reg)), r14
            ),
        },
        // An op is splatted, or emitted, by the caller.
        Emit::Op { .. } | Emit::Emitted => unreachable!(),
    }
}

/// Copy a stencil body into the code: holes are repointed at pool entries with
/// the op's captures, references to the op's continuation at the copy's end, and
/// every other RIP-relative reference at its original target. The body is entered
/// with the stack aligned as just after a call, as it was compiled to expect.
/// Copy `op`, a window op with no operands, into the code at `SKIP` 0, the
/// window empty: its stencil, or else a call of its body. See Note [Frame ops].
/// The most slots of a callee's frame a call's JIT code nils itself, a store a
/// slot, rather than `PushFrame` with a loop.
const INLINE_NILS: usize = 16;

/// The frame op `$op`, its const params `$pre` then a `Count` of each of
/// `$counts` (see Note [Frame ops]), made from `$args`.
/// `frame_op!`, of a window op with `operands`.
macro_rules! window_op {
    ($op:ident [$($pre:tt)*] ($($args:expr),*) [$operands:expr];) => {
        Rc::new(crate::specialize::$op::<$($pre)*>::new($($args,)* $operands)) as Rc<dyn Window>
    };
    ($op:ident [$($pre:tt)*] ($($args:expr),*) [$operands:expr]; $count:expr $(, $rest:expr)*) => {
        match crate::specialize::Count::of($count) {
            crate::specialize::Count::Zero => window_op!($op [$($pre)* { crate::specialize::Count::Zero },] ($($args),*) [$operands]; $($rest),*),
            crate::specialize::Count::One => window_op!($op [$($pre)* { crate::specialize::Count::One },] ($($args),*) [$operands]; $($rest),*),
            crate::specialize::Count::Two => window_op!($op [$($pre)* { crate::specialize::Count::Two },] ($($args),*) [$operands]; $($rest),*),
            crate::specialize::Count::Many => window_op!($op [$($pre)* { crate::specialize::Count::Many },] ($($args),*) [$operands]; $($rest),*),
        }
    };
}

macro_rules! frame_op {
    ($op:ident [$($pre:tt)*] ($($args:expr),*);) => {
        Rc::new(crate::specialize::$op::<$($pre)*>::new($($args,)* &[])) as Rc<dyn Window>
    };
    ($op:ident [$($pre:tt)*] ($($args:expr),*); $count:expr $(, $rest:expr)*) => {
        match crate::specialize::Count::of($count) {
            crate::specialize::Count::Zero => frame_op!($op [$($pre)* { crate::specialize::Count::Zero },] ($($args),*); $($rest),*),
            crate::specialize::Count::One => frame_op!($op [$($pre)* { crate::specialize::Count::One },] ($($args),*); $($rest),*),
            crate::specialize::Count::Two => frame_op!($op [$($pre)* { crate::specialize::Count::Two },] ($($args),*); $($rest),*),
            crate::specialize::Count::Many => frame_op!($op [$($pre)* { crate::specialize::Count::Many },] ($($args),*); $($rest),*),
        }
    };
}

/// The window op an `Inline` moves to the callee's frame by, keeping the window, if its call has a
/// fixed count of arguments, past which its code nils the frame itself; else the frame op does,
/// flushing the window. See Note [Inlined calls].
pub(crate) fn inline_shift(res: &Residual) -> Option<Rc<dyn Window>> {
    let &Residual::Inline { a, b, stack, .. } = res else { return None };
    let passed = (b as usize).checked_sub(1)?;
    if (stack as usize).saturating_sub(passed) > INLINE_NILS {
        return None;
    }
    let hold = crate::specialize::Count::hold;
    let (held_a, held_b) = (hold(a), hold(b));
    Some(window_op!(ShiftFrame [] (held_a as u64, held_b as u64, stack) [&[a as usize]]; a, b))
}

/// The slots, as the window names them at `offset`, that an `Inline`'s window op kills: the
/// callee's frame past its arguments, which its code nils. See Note [Inlined calls].
pub(crate) fn inline_kills(res: &Residual, offset: usize) -> Slots {
    let mut kills = Slots::default();
    if let &Residual::Inline { a, b, stack, .. } = res {
        let base = offset + a as usize + 1;
        (base + b as usize - 1..base + stack as usize).for_each(|slot| kills.insert(slot));
    }
    kills
}

/// For an `InlineReturn` keeping the window at `off`, the residual after the window ops moving its
/// results, where the callee's frame's values die, and the slot of the caller's frame past its
/// results, from which they all do: the caller's temporaries past a call's results are dead. See
/// Note [Inlined calls].
fn results_end(residuals: &[Residual], off: usize) -> Option<(usize, usize)> {
    let res = &residuals[off];
    let Residual::InlineReturn { call, .. } = res else { return None };
    if !keeps_frame(res) {
        return None;
    }
    let (mut at, mut end) = (off + 1, *call as usize);
    while let Some(Residual::ExecWindow(w)) = residuals.get(at) {
        match w.name() {
            "Move" => end = end.max(w.operands()[1] + 1),
            "LoadNil" => end = end.max(w.operands()[0] + 1),
            "SetTop" => {}
            _ => break,
        }
        at += 1;
    }
    Some((at, end))
}

/// The slots of the frames below the one the window names at `offset`.
fn slots_below(offset: usize) -> Slots {
    let mut slots = Slots::default();
    (0..offset).for_each(|slot| slots.insert(slot));
    slots
}

/// The slots of the frames below the one the window names at `offset` a cell an op touches may be
/// open onto: all but those `cells` has apart. See Note [Window memory].
pub(crate) fn cell_homes(cells: &crate::window::Cells, offset: usize) -> Slots {
    let mut slots = slots_below(offset);
    for distance in cells.apart.iter().filter(|&distance| distance < offset) {
        slots.remove(offset - 1 - distance);
    }
    slots
}

/// The slots, as the window names them at `offset`, from `end` on.
fn slots_from(end: usize, offset: usize) -> Slots {
    let mut slots = Slots::default();
    (offset + end..256).for_each(|slot| slots.insert(slot));
    slots
}

/// Whether an `InlineReturn` keeps the window: its results moved by the window ops after it, and
/// no upvalue to close, it only puts the caller's frame back. See Note [Inlined calls].
pub(crate) fn keeps_frame(res: &Residual) -> bool {
    matches!(res, Residual::InlineReturn { moves: false, closes: false, .. })
}

/// A frame op's stencil, copied at `SKIP` 0, or, in a build that copies none, a
/// call running its body. See Note [Frame ops].
fn emit_frame_op(ops: &mut Assembler, stencils: &mut Stencils, pool: &mut Pool, op: &Rc<dyn Window>) {
    emit_frame_op_owning(ops, stencils, pool, op, None);
}

/// `emit_frame_op`, the value of its hole `own` in a pool entry of its copy's own, whose label it
/// returns, if it copied the stencil and the stencil loads it.
fn emit_frame_op_owning(ops: &mut Assembler, stencils: &mut Stencils, pool: &mut Pool, op: &Rc<dyn Window>, own: Option<usize>) -> Option<DynamicLabel> {
    let mut owned = None;
    match stencils.body(&**op, 0, 0) {
        Ok(body) => {
            owned = splat_owning(ops, &body, op.name(), &op.captures(), pool, None, Unalign::Target, own);
        }
        // Debug builds' stencils can keep what optimized ones fold away, but an
        // optimized frame op the copier rejects is a bug to fix.
        Err(e) if !matches!(e, StencilError::Disabled) && !cfg!(debug_assertions) => panic!("{}: {e}", op.name()),
        Err(_) => {
            let (data, vtable) = (Rc::as_ptr(op) as *const dyn Window).to_raw_parts();
            let vtable: *const () = unsafe { core::mem::transmute(vtable) };
            dynasm!(ops
                ; .arch x64
                ; mov rdi, r12 // state
                ; mov rsi, QWORD (data as i64)
                ; mov rdx, QWORD (vtable as i64)
                ; call extern (JitHelper::window_interp as *const () as usize)
            );
        }
    }
    // A frame op's stencil keeps no window, the pinned tag's register included.
    emit_pin(ops);
    owned
}

/// How a copy between `sub rsp, 8` and `add rsp, 8` leaves from its middle by
/// the exit it doesn't fall through to. See Note [Stencil alignment].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Unalign {
    /// Through an `add rsp, 8` after the copy, which its fall-through jumps
    /// over.
    Inline,
    /// At the exit's target, which the caller starts with an `add rsp, 8`.
    Target,
}

/// Copy `body`, its other exit, the one it doesn't fall through to, going to
/// `other`, its cold path's exits too. See Note [Window exits].
fn splat(ops: &mut Assembler, body: &Body, name: &'static str, captures: &Captures, pool: &mut Pool, other: Option<DynamicLabel>, unalign: Unalign) {
    splat_owning(ops, body, name, captures, pool, other, unalign, None);
}

/// `splat`, the value of hole `own` in a pool entry of the copy's own, not shared with any other,
/// so that it can be patched: its label, if the body loads it.
fn splat_owning(ops: &mut Assembler, body: &Body, name: &'static str, captures: &Captures, pool: &mut Pool, other: Option<DynamicLabel>, unalign: Unalign, own: Option<usize>) -> Option<DynamicLabel> {
    let mut owned = None;
    enum Site {
        /// Hole `own`'s value.
        Owned(u64),
        Value(u64),
        Absolute(usize),
        /// Where exit 0 goes.
        Exit0,
        /// The address of where exit 0 goes, in the pool.
        Exit0Address,
        /// The site's record, which its site hole's `lea` gives. See Note
        /// [Cold stencils].
        Record,
        /// Where exit 1 goes.
        Exit1,
        /// The way into the cold stencil.
        Cold,
    }
    let fall = ops.new_dynamic_label();
    // The other exit's way from the middle of the copy, out of its alignment
    // first, inline, if the caller doesn't start its target with it.
    let detour = (body.aligned && unalign == Unalign::Inline).then(|| ops.new_dynamic_label());
    let way = detour.or(other);
    // Where each exit goes.
    let exits = [0, 1].map(|exit| match exit == body.fall_exit {
        true => Some(fall),
        false => way,
    });
    // The site's record, if the op has a cold path, and the way into its cold
    // stencil. See Note [Cold stencils].
    let has_record = body.cold.is_some() || body.holes.iter().any(|&(_, i)| i == crate::window::SITE_HOLE);
    let record = has_record.then(|| pool.record(ops, exits.map(|exit| exit.unwrap_or(fall)), name, captures));
    let cold_entry = body.cold.map(|stencil| {
        let label = ops.new_dynamic_label();
        pool.stubs.push((label, Stub::ColdEntry { record: record.expect("a record for a cold path"), cold: JumpTo::Code(stencil) }));
        label
    });
    let mut sites: SmallVec<[(usize, usize, Site); 8]> = SmallVec::new();
    sites.extend(body.holes.iter().map(|&(r, i)| match i {
        crate::window::SITE_HOLE => (r.end, r.field, Site::Record),
        i if Some(i) == own => (r.end, r.field, Site::Owned(captures[i])),
        i => (r.end, r.field, Site::Value(captures[i])),
    }));
    sites.extend(body.relocations().iter().map(|r| (r.end, r.field, Site::Absolute(r.target))));
    sites.extend(body.exit1s.iter().map(|r| (r.end, r.field, Site::Exit1)));
    sites.extend(body.colds.iter().map(|r| (r.end, r.field, Site::Cold)));
    sites.extend(body.nexts.iter().map(|n| match *n {
        NextRef::Direct(r) => (r.end, r.field, Site::Exit0),
        NextRef::Indirect(r) => (r.end, r.field, Site::Exit0Address),
    }));
    sites.sort_by_key(|&(end, ..)| end);

    let rel32 = |kind| dynasmrt::x64::X64Relocation::from_size(kind, RelocationSize::DWord);
    let mut at = 0;
    for (end, field, site) in sites {
        ops.extend(&body.code[at..end]);
        at = end;
        let field_offset = (end - field) as u8;
        match site {
            Site::Absolute(target) => ops.value_relocation(target, field_offset, 0, rel32(RelocationKind::RelToAbs)),
            Site::Exit0 => {
                let to = exits[0].expect("exit 0's way");
                ops.dynamic_relocation(to, 0, field_offset, 0, rel32(RelocationKind::Relative));
            }
            Site::Value(value) => {
                let entry = pool.value(ops, value);
                ops.dynamic_relocation(entry, 0, field_offset, 0, rel32(RelocationKind::Relative));
            }
            Site::Owned(value) => {
                let entry = *owned.get_or_insert_with(|| pool.own(ops, value));
                ops.dynamic_relocation(entry, 0, field_offset, 0, rel32(RelocationKind::Relative));
            }
            Site::Exit0Address => {
                let entry = pool.address(ops, exits[0].expect("exit 0's way"));
                ops.dynamic_relocation(entry, 0, field_offset, 0, rel32(RelocationKind::Relative));
            }
            Site::Record => {
                let record = record.expect("a record for a body with a site hole");
                ops.dynamic_relocation(record, 0, field_offset, 0, rel32(RelocationKind::Relative));
            }
            Site::Exit1 => {
                let to = exits[1].expect("exit 1's way");
                ops.dynamic_relocation(to, 0, field_offset, 0, rel32(RelocationKind::Relative));
            }
            Site::Cold => {
                let entry = cold_entry.expect("a cold path's way in");
                ops.dynamic_relocation(entry, 0, field_offset, 0, rel32(RelocationKind::Relative));
            }
        }
    }
    ops.extend(&body.code[at..body.fall]);
    dynasm!(ops ; .arch x64 ; =>fall);
    ops.extend(&body.code[body.fall..]);
    if let (Some(detour), Some(other)) = (detour, other) {
        let after = ops.new_dynamic_label();
        dynasm!(ops
            ; .arch x64
            ; jmp =>after
            ; =>detour
            ; add rsp, 8
            ; jmp =>other
            ; =>after
        );
    }
    owned
}

/// The JIT code buffer's size. `immediate_jit` compiles every block that runs,
/// each as its own region, so it gets twice as much; `gas` checks its gas before
/// every residual, which takes about as much code as the residuals, so 4 times.
const JIT_SIZE: usize = 0x1000 * 256 * if cfg!(feature = "immediate_jit") { 2 } else { 1 } * if cfg!(feature = "gas") { 4 } else { 1 };

/// The JIT code buffer's size for this run: `LUNACY_JIT_SIZE` bytes, to measure
/// how much code a program needs past the limit, else `JIT_SIZE`.
fn jit_size() -> usize {
    std::env::var("LUNACY_JIT_SIZE").map_or(JIT_SIZE, |bytes| bytes.parse().expect("LUNACY_JIT_SIZE: a number of bytes"))
}
pub struct JitContext {
    pub memory: std::cell::Cell<dynasmrt::mmap::ExecutableBuffer>,
    pub blocks: HashMap<BlockId, JitBlock, FxBuildHasher>,
    pub pending: BTreeMap<BlockId, Pending>,
    pub stencils: Stencils,
    pub used: usize,
    /// The buffer's size (`jit_size`).
    size: usize,
    /// The shared code of an exit through a snapshot. See Note [Snapshots].
    exit_snapshot: usize,
    pub perf_map: Option<std::cell::RefCell<std::fs::File>>,
    pub window_dump: Option<std::cell::RefCell<std::fs::File>>,
    /// How often each counted piece of allocator code ran (`window_count!`).
    #[cfg(feature = "window_dump")]
    window_counts: std::cell::RefCell<Vec<Box<std::sync::atomic::AtomicU64>>>,
    /// The code committed, and notes on it, disassembled on drop.
    #[cfg(feature = "jit_disasm")]
    pub disasm: crate::disasm::Disasm,
    /// The functions each block of the region being compiled is in, for its note:
    /// `Specializer::inline_chains`.
    #[cfg(feature = "jit_disasm")]
    pub functions: HashMap<BlockId, String>,
    /// Each thunk compiled into JIT code, by block and offset. See Note
    /// [Thunk stitching].
    thunk_sites: HashMap<(BlockId, usize), ThunkSite, FxBuildHasher>,
    /// Each thunk site linked, by what `thunk_sites` had it as, to unlink. See Note [Watched
    /// tables].
    linked_sites: HashMap<(BlockId, usize), ThunkSite, FxBuildHasher>,
    /// The thunk sites of the region being compiled, by offset in it.
    region_sites: Vec<(BlockId, usize, usize, Cache)>,
    /// Each `PatchableJump` compiled: its jump, or the NOP5 it relaxed to, as a thunk site entered
    /// with its target's window, and its exit's address.
    patchable_sites: HashMap<(BlockId, usize), (ThunkSite, usize), FxBuildHasher>,
    /// The `PatchableJump`s of the region being compiled: by offset in it, and their exits.
    region_patchables: Vec<(BlockId, usize, usize, DynamicLabel, Cache)>,
    /// Where each call JIT code makes of a function holds the function's frame size, by the
    /// function's prototype's address: patched as it grows. See Note [Inlined calls].
    frame_sites: HashMap<usize, Vec<usize>, FxBuildHasher>,
    /// The frame size entries of the region being compiled: the prototype and the entry.
    region_frames: Vec<(usize, DynamicLabel)>,
    /// The loop headers of the region being compiled, which start aligned
    /// (`LOOP_ALIGN`) with feature `align_loops`.
    region_headers: std::collections::HashSet<BlockId, FxBuildHasher>,
    /// The blocks a region exposes, which other regions enter rather than copy. See Note [Region
    /// SSA].
    exposed: std::collections::HashSet<BlockId, FxBuildHasher>,
    /// How many regions' SSA has been traced, which numbers the next.
    #[cfg(feature = "tracing")]
    ssa_regions: u64,
    /// The line of the function a region being compiled is of, for its
    /// planning's trace events.
    #[cfg(feature = "tracing")]
    traced_line: usize,
    /// The address the region being compiled starts at, which alignment is
    /// relative to.
    region_base: usize,
    /// The cold code of each emitted op on each assignment of registers, by the op's name and
    /// those registers: one copy every site shares, each through its record. See Note [Emitted
    /// ops].
    emitted_colds: HashMap<(&'static str, SmallVec<[u8; WINDOW]>), usize, FxBuildHasher>,
    /// Thunk sites to patch once their target block has JIT code.
    waiting: HashMap<BlockId, Vec<ThunkSite>, FxBuildHasher>,
    /// The JIT entry of each prototype's all-unknown entry block, by the
    /// prototype's address, once it has one. See `JitHelper::dynamic_call`.
    lua_entries: HashMap<usize, JitExec, FxBuildHasher>,
    /// How often the interpreter went from one block to another. See Note [Edge counts].
    pub edges: Edges,
    /// The blocks of the region being compiled, if it has only some of those it reaches. See
    /// Note [Region selection].
    region_set: Option<std::collections::HashSet<BlockId, FxBuildHasher>>,
    /// The cold edges of the region being compiled: the block each goes to, and its site's
    /// offset in the region and window, linked as a thunk's. See Note [Region selection].
    region_edges: Vec<(BlockId, usize, Cache)>,
    /// The `LuaCall` sites of the region being compiled whose callee's version
    /// has no code yet: the version, and the site's and its call's offsets in
    /// the region. See Note [Call linking].
    region_calls: Vec<(BlockId, usize, usize)>,
    /// `LuaCall` sites to link once their callee's version has code, by the
    /// version. See Note [Call linking].
    call_waiting: HashMap<BlockId, Vec<CallSite>, FxBuildHasher>,
    /// The `TailCall` sites of the region being compiled whose callee's version
    /// has no code yet: the version, and the offset of the site's jump in the
    /// region. See Note [Call linking].
    region_tail_calls: Vec<(BlockId, usize)>,
    /// The jumps of `TailCall` sites to link once their callee's version has
    /// code, by the version. See Note [Call linking].
    tail_waiting: HashMap<BlockId, Vec<usize>, FxBuildHasher>,
    /// The frame ops the JIT's code has, which a call of an op's body refers to.
    /// See Note [Frame ops].
    frame_ops: Vec<Rc<dyn Window>>,
    /// How regions are partitioned into traces (`LUNACY_TRACES`), or `None` to
    /// allocate streaming instead: no plan, each op placing itself in the window
    /// it finds and each block entered with the window of the first jump to it,
    /// for comparison.
    pub trace_policy: Option<Policy>,
    /// Whether a region's code is lowered from its SSA (`LUNACY_JIT=ssa`), where it can be, for
    /// comparison with the template JIT's. See Note [SSA lowering].
    pub lowers: bool,
    /// How many regions are lowered at most (`LUNACY_JIT=ssa:N`), to bisect a miscompile by region.
    pub lowerable: usize,
    /// The regions lowered, and those not by why not, with their blocks.
    pub lowerings: std::collections::BTreeMap<&'static str, (usize, usize)>,
}

#[derive(Copy, Clone)]
struct JitPtr(*const u8);

/// A thunk in JIT code: where its nops are, and the window it leaves.
#[derive(Clone)]
struct ThunkSite {
    at: usize,
    window: Cache,
}

// Note [Call linking]
// ~~~~~~~~~~~~~~~~~~~
// A `LuaCall` whose callee's version has code when the call is compiled calls
// it directly. One whose version has none yet is compiled twice over: first a
// `jmp rel32` to the call through `JitHelper::lua_call` (which takes the
// version's code once it has some, else the generic version's or an exit), then
// the direct call, pushing the frame with `call_lua` and calling the version with
// a `call rel32` whose target is a placeholder. Once a region is compiled from
// the version, and so it has code (`jit_info.entry`), each such site is linked:
// its call's target becomes the version's code, then its jump the five-byte
// nop, so it falls into the direct call from then on. Sites of the region being
// compiled are linked with it, as a recursive call is to its own function.
//
// A `TailCall` whose callee's version has no code yet jumps, with a `jmp rel32`, to an exit
// that has the interpreter run the version; once the version has code, the jump's target
// becomes the version's code.

/// A `LuaCall` site in JIT code waiting for its callee's version to have code:
/// where its jump to the call through `lua_call` is, and its direct call. See
/// Note [Call linking].
struct CallSite {
    site: usize,
    call: usize,
}

/// The window dump ends with how often each counted piece of allocator code
/// ran, and the code is disassembled.
#[cfg(any(feature = "window_dump", feature = "jit_disasm"))]
/// How many blocks `BLOCK_COUNTS` counts, by id.
#[cfg(feature = "block_counts")]
const COUNTED_BLOCKS: usize = 1 << 20;

/// Each block's executions by its id (feature `block_counts`): in JIT code, which counts as each
/// block's code is entered, and in the interpreter, which counts a block it runs from its start.
/// Written to block_counts.txt as the JIT context is dropped.
#[cfg(feature = "block_counts")]
pub static BLOCK_COUNTS: [[std::sync::atomic::AtomicU64; COUNTED_BLOCKS]; 2] =
    [const { [const { std::sync::atomic::AtomicU64::new(0) }; COUNTED_BLOCKS] }; 2];

impl Drop for JitContext {
    fn drop(&mut self) {
        #[cfg(feature = "block_counts")]
        {
            use std::io::Write;
            let mut out = std::io::BufWriter::new(std::fs::File::create("block_counts.txt").expect("block_counts.txt"));
            writeln!(out, "# block jit interpreter").unwrap();
            for id in 0..COUNTED_BLOCKS {
                let [jit, interpreter] = [0, 1].map(|tier| BLOCK_COUNTS[tier][id].load(std::sync::atomic::Ordering::Relaxed));
                if jit + interpreter > 0 {
                    writeln!(out, "{id} {jit} {interpreter}").unwrap();
                }
            }
        }
        #[cfg(feature = "window_dump")]
        for (id, count) in self.window_counts.borrow().iter().enumerate() {
            window_dump!(self, "count #{id} {}", count.load(std::sync::atomic::Ordering::Relaxed));
        }
        #[cfg(feature = "jit_disasm")]
        {
            let mut symbols: HashMap<usize, String> = self.blocks.iter().map(|(id, block)| (block.ptr.0 as usize, format!("block {}", id.0))).collect();
            let helpers: [(usize, &str); 6] = [
                (JitHelper::check_epoch as *const () as usize, "JitHelper::check_epoch"),
                (JitHelper::check_guard as *const () as usize, "JitHelper::check_guard"),
                (JitHelper::check_hash_guard as *const () as usize, "JitHelper::check_hash_guard"),
                (JitHelper::dynamic_call as *const () as usize, "JitHelper::dynamic_call"),
                (JitHelper::gc_safepoint as *const () as usize, "JitHelper::gc_safepoint"),
                (JitHelper::window_interp as *const () as usize, "JitHelper::window_interp"),
            ];
            symbols.extend(helpers.iter().map(|&(addr, name)| (addr, name.to_string())));
            self.disasm.write("jit_disasm.txt", &symbols);
            crate::disasm::write_stencils("stencil_sizes.txt", self.stencils.copied());
        }
    }
}

/// A compiled block: its code, entered with the window holding `window` (see
/// Note [Window allocation]).
pub struct JitBlock {
    ptr: JitPtr,
    window: Cache,
    /// How many inlined calls deep its code is entered, and its frame's offset (`offset_past`).
    /// See Note [Inlined calls].
    depth: usize,
    offset: usize,
}

/// A block's code as the JIT plans and lays it out: the template JIT's is the block's residuals,
/// SSA lowering's is made from its SSA. See Note [SSA lowering].
pub(crate) struct Unit {
    pub id: BlockId,
    /// Its frame's offset (`offset_past`).
    pub offset: usize,
    pub residuals: Vec<Residual>,
    /// Per residual, where the interpreter takes over from its code, if it can: with none, each
    /// its own place in the block.
    pub located: Vec<Option<Location>>,
    /// Per residual, the keys whose values die before it: with none, none.
    pub kills: Vec<Keys>,
    /// Per residual leaving through a thunk or a jump out, the jump's target, and the stores it
    /// makes first, each of a key's value into a slot's home.
    pub exits: Vec<(usize, Option<BlockId>, Vec<(usize, usize)>)>,
    /// Per guard or call, the residual its pass edge goes to: with none, the one two on.
    pub passes: Vec<Option<usize>>,
    /// The SSA values live into it, exactly: with none, the trace liveness's, which counts every
    /// value a loop needs live across all of it.
    pub live: Option<Keys>,
    /// Per residual, the SSA values live before it, which the window must have: with none, none.
    pub live_before: Vec<Keys>,
}

impl Unit {
    /// A block's own residuals, as the template JIT lays them out.
    fn of_block(id: BlockId, offset: usize, residuals: Vec<Residual>) -> Unit {
        Unit { id, offset, residuals, located: Vec::new(), kills: Vec::new(), exits: Vec::new(), passes: Vec::new(), live: None, live_before: Vec::new() }
    }

    /// The stores residual `off` makes leaving, to `target` if a jump's.
    pub fn leaves(&self, off: usize, target: Option<BlockId>) -> &[(usize, usize)] {
        self.exits.iter().find(|(at, to, _)| *at == off && *to == target).map_or(&[], |(_, _, stores)| stores)
    }

    /// The keys those stores read.
    fn leaving_reads(&self, off: usize, target: Option<BlockId>) -> Keys {
        let mut keys = Keys::default();
        self.leaves(off, target).iter().for_each(|&(key, _)| keys.insert(key));
        keys
    }
}

/// Leaving the window with `stores`, each of a key's value into a slot's home: their code, and the
/// window then left, holding neither those slots nor any SSA value, which no code past it reads.
pub(crate) fn leaving(alloc: &WindowAlloc, stores: &[(usize, usize)]) -> (SmallVec<[Emit; 16]>, WindowAlloc) {
    use crate::window_alloc::Home;
    let mut emits = SmallVec::new();
    let mut stored = Keys::default();
    stores.iter().for_each(|&(_, slot)| stored.insert(slot));
    // The stores are one parallel move: a value whose home one of them overwrites is copied to a
    // spill slot no value is homed in first.
    let mut staged: SmallVec<[(usize, u16); 4]> = SmallVec::new();
    for &(key, _) in stores {
        if alloc.register_of(key).is_some() || staged.iter().any(|&(k, _)| k == key) {
            continue;
        }
        if let Home::Slot(home) = alloc.cache().home(key)
            && stored.contains(home)
        {
            let spill = (0..).find(|&spill| !alloc.cache().spill_taken(spill) && staged.iter().all(|&(_, s)| s != spill)).expect("a free spill slot");
            emits.extend([Emit::Load { reg: SCRATCH, slot: home, unboxed: false }, Emit::Spill { spill, reg: SCRATCH, unboxed: false }]);
            staged.push((key, spill));
        }
    }
    for &(key, slot) in stores {
        match alloc.register_of(key) {
            Some(reg) => emits.push(Emit::Store { slot, reg, unboxed: alloc.cache().loc(reg).unboxed }),
            None => {
                let load = match staged.iter().find(|&&(k, _)| k == key).map_or_else(|| alloc.cache().home(key), |&(_, spill)| Home::Spill(spill)) {
                    Home::Slot(home) => Emit::Load { reg: SCRATCH, slot: home, unboxed: false },
                    Home::Spill(spill) => Emit::Reload { reg: SCRATCH, spill, unboxed: false },
                };
                emits.extend([load, Emit::Store { slot, reg: SCRATCH, unboxed: false }]);
            }
        }
    }
    let mut rest = WindowAlloc::entering(alloc.cache().clone());
    rest.forget(&stored);
    rest.forget(&crate::window_alloc::Values);
    (emits, rest)
}

/// A block to compile in the current region: jumps to it go to `label`, with
/// the window holding `window`.
pub struct Pending {
    label: DynamicLabel,
    window: Cache,
    /// A cold edge's exit, not the block's code. See Note [Region selection].
    cold: bool,
    /// How many inlined calls deep the jumps to it are, and their frame's offset.
    depth: usize,
    offset: usize,
}

/// Where planning placed a block's window ops. See Note [Window allocation].
pub struct BlockPlan {
    /// The registers of its entry window.
    entry: Packed,
    /// Those holding theirs unboxed.
    unboxed: BitSet,
    /// The slots its entry window has dirty, whichever jump into it is
    /// compiled first.
    dirty: Keys,
    /// Whether the trace's edge into it enters more frequent code: its entry
    /// window then has only `dirty` dirty; any other block's also has what the
    /// first jump into it compiled has dirty.
    rises: bool,
    /// The classes of its slots' values, which its entry window names together.
    equal: Equal,
    /// Per residual, for a window op with a stencil, its `SKIP` and the placement
    /// planned before it.
    placed: Vec<Option<(u8, Packed)>>,
    /// What is live into it.
    live: Keys,
}

type Plans = HashMap<BlockId, BlockPlan, FxBuildHasher>;

/// A jump's code, as `Site::jump` gives it for code laid out elsewhere: its moves, where it goes,
/// its count, and the window it goes with.
pub(crate) type Deferred = (SmallVec<[Emit; 16]>, JumpTo, Option<i64>, Cache);

/// A residual as its code sees where it is. Its location, `id` and `off`, is where the interpreter
/// takes over from its code. Its own label is bound before it unless it is in a run of window
/// residuals, after the first. `pass` labels the residual two on: a guard's pass edge, a call's
/// way past its `Arrive`. Then the residual after it, whether it is the last, its planned
/// placement if its code was planned, the slot from which its frame's slots die before it, if
/// they do, and how many window residuals run from it.
pub struct Here {
    pub res: Residual,
    pub id: BlockId,
    pub off: usize,
    pub label: DynamicLabel,
    pub in_run: bool,
    pass: Option<DynamicLabel>,
    pub next: Option<Residual>,
    pub last: bool,
    pub placed: Option<Option<(u8, Packed)>>,
    pub dies: Option<usize>,
    pub run: usize,
    /// The keys whose values die before it, if any.
    pub kills: Option<Keys>,
    /// The SSA values live before it, which the window must have.
    pub live: Option<Keys>,
    /// The SSA values it reads last.
    pub ending: Option<Keys>,
    /// Whether the interpreter can take over at its location, the stack up to date there but for
    /// the window.
    pub resumes: bool,
    /// The stores a thunk leaving makes first, each of a key's value into a slot's home.
    pub leaves: Vec<(usize, usize)>,
}

impl Here {
    /// The label of the residual two on.
    pub fn pass(&self) -> DynamicLabel {
        self.pass.expect("a residual two on, a guard's pass edge")
    }
}

/// Where the code `jit_code` emits for residuals goes, which it asks for each residual and how its
/// jumps go. The template JIT's is a block's residuals in order (`BlockSite`).
pub(crate) trait Site {
    /// The block the code is entered at.
    fn block(&self) -> BlockId;
    /// The window the code is entered with.
    fn entry(&self, jctx: &JitContext) -> Cache;
    /// The next residual, or none once there are no more.
    fn next(&mut self, ops: &mut Assembler) -> Option<Here>;
    /// Jump to `target`, or fall through to it if `skip`, transferring the window to the one it
    /// is entered with, from the code at `depth` and `offset`. With `defer`, its moves and where
    /// it goes, for code laid out elsewhere, in place of emitting it.
    fn jump(&mut self, jctx: &mut JitContext, ops: &mut Assembler, alloc: &WindowAlloc, target: &BlockId, skip: bool, defer: bool, depth: usize, offset: usize) -> Option<Deferred>;
    /// Whether `target`'s code is laid out right after this code, so a jump to it can fall
    /// through.
    fn falls_into(&self, jctx: &JitContext, target: &BlockId) -> bool;
}

/// A block's residuals, as the template JIT lays them out: each labelled, a block it jumps to
/// compiled after it if it has no code yet.
struct BlockSite<'p> {
    id: BlockId,
    residuals: Vec<Residual>,
    /// Those that run (`runs_to`).
    end: usize,
    labels: Vec<DynamicLabel>,
    plans: &'p Plans,
    /// The next residual's offset.
    at: usize,
    /// The residual at which the frame's slots from a slot die, and that slot.
    dies: Option<(usize, usize)>,
}

impl<'p> BlockSite<'p> {
    fn new(id: BlockId, residuals: &[Residual], plans: &'p Plans, ops: &mut Assembler) -> Self {
        let labels = residuals.iter().map(|_| ops.new_dynamic_label()).collect();
        BlockSite { id, residuals: residuals.to_vec(), end: runs_to(residuals), labels, plans, at: 0, dies: None }
    }
}

impl Site for BlockSite<'_> {
    fn block(&self) -> BlockId {
        self.id
    }

    fn entry(&self, jctx: &JitContext) -> Cache {
        jctx.blocks[&self.id].window.clone()
    }

    fn next(&mut self, _ops: &mut Assembler) -> Option<Here> {
        let off = self.at;
        if off >= self.end {
            return None;
        }
        self.at += 1;
        let window = |r: &Residual| matches!(r, Residual::ExecWindow(_) | Residual::GuardDynamic(_) | Residual::Emit(_));
        let dies = self.dies.filter(|&(at, _)| at == off).map(|(_, end)| end);
        self.dies = results_end(&self.residuals, off).or(self.dies);
        let res = &self.residuals[off];
        Some(Here {
            in_run: window(res) && off.checked_sub(1).is_some_and(|prev| window(&self.residuals[prev])),
            label: self.labels[off],
            pass: self.labels.get(off + 2).copied(),
            next: self.residuals.get(off + 1).cloned(),
            last: off == self.end - 1,
            placed: self.plans.get(&self.id).map(|plan| plan.placed[off]),
            dies,
            run: self.residuals[off..].iter().take_while(|r| window(r)).count().max(1),
            res: res.clone(),
            id: self.id,
            off,
            kills: None,
            live: None,
            ending: None,
            resumes: true,
            leaves: Vec::new(),
        })
    }

    fn jump(&mut self, jctx: &mut JitContext, ops: &mut Assembler, alloc: &WindowAlloc, target: &BlockId, skip: bool, defer: bool, depth: usize, offset: usize) -> Option<Deferred> {
        jump_to(self.plans, jctx, ops, alloc, target, skip, defer, depth, offset, SmallVec::new())
    }

    fn falls_into(&self, jctx: &JitContext, target: &BlockId) -> bool {
        jctx.blocks.get(target).is_none()
    }
}

/// A jump to `target` as the template JIT lays it out, `first` its moves before the window's
/// transfer: to its code if it has any, else to its label, the block pending then. See `Site::jump`.
pub(crate) fn jump_to(plans: &Plans, jctx: &mut JitContext, ops: &mut Assembler, alloc: &WindowAlloc, target: &BlockId, skip: bool, defer: bool, depth: usize, offset: usize, first: SmallVec<[Emit; 16]>) -> Option<Deferred> {
    if let Some(target_block) = jctx.blocks.get(target) {
        debug_assert_eq!((target_block.depth, target_block.offset), (depth, offset), "a jump to a block at another depth");
        // We already JIT compiled the block, and can jump to it directly.
        let transfer: SmallVec<[Emit; 16]> = first.iter().copied().chain(alloc.transfer(&target_block.window)).collect();
        let (counted, count) = if defer { window_deferred!(jctx, transfer) } else { (window_count!(jctx, ops, transfer), None) };
        window_dump!(jctx, "      to block {} (compiled, entered with {}): {}{counted}", target.0, target_block.window, emits_line(&transfer));
        if defer {
            return Some((transfer, JumpTo::Code(target_block.ptr.0 as usize), count, target_block.window.clone()));
        }
        for emit in transfer {
            emit_window_move(ops, emit, offset);
        }
        if !skip {
            dynasm!(ops
                ; jmp extern target_block.ptr.0 as usize
            );
        }
    } else {
        // The block could already be pending from another block in this assembler
        // set. Use it if it already exists, otherwise create a new label for our
        // relocation.
        let cold = jctx.region_set.as_ref().is_some_and(|set| !set.contains(target));
        let pending = jctx.pending.entry(*target).or_insert_with(|| Pending {
            cold,
            depth: depth,
            offset: offset,
            label: ops.new_dynamic_label(),
            window: match plans.get(target) {
                Some(plan) => plan.entry_window(alloc.cache()),
                // Streaming: entered with the window of the first jump to it.
                None => alloc.cache().clone(),
            },
        });
        let transfer: SmallVec<[Emit; 16]> = first.iter().copied().chain(alloc.transfer(&pending.window)).collect();
        let (counted, count) = if defer { window_deferred!(jctx, transfer) } else { (window_count!(jctx, ops, transfer), None) };
        window_dump!(jctx, "      to block {} (entered with {}): {}{counted}", target.0, pending.window, emits_line(&transfer));
        if defer {
            return Some((transfer, JumpTo::Label(pending.label), count, pending.window.clone()));
        }
        for emit in transfer {
            emit_window_move(ops, emit, offset);
        }
        if !skip {
            dynasm!(ops
                ; jmp =>pending.label
            );
        }
    }
    None
}

impl BlockPlan {
    /// Its entry window, when `from` is the window of the first jump into it
    /// compiled.
    fn entry_window(&self, from: &Cache) -> Cache {
        let none = Cache::default();
        Cache::entry(self.entry.unpack(), &self.unboxed, if self.rises { &none } else { from }, &self.dirty, &self.equal, from, &self.live)
    }
}

/// The tag test of a guard of `expected` on the value in register `v`: a
/// match jumps to `pass`, a mismatch falls through. `numeric` if the value is
/// known to be a number. rax, never a window register, is scratch. A number's
/// test is against the pinned tag, r14 (see Note [Pinned tag]).
///
///   * Integer  : it has all `NUMBER_TAG` bits: at least `NUMBER_TAG`, unsigned.
///   * Double   : some but not all: below `NUMBER_TAG`, and, unless the guard
///     is numeric (the value a number), any set. See Note [Integers].
///   * Nil/Bool : exact immediate compare (nil = 2, false/true = 6/7).
///   * cell types (Table/Closure/String): the value is a raw pointer (no
///     `NOT_CELL_MASK` bits) whose offset-0 header byte is the kind. We must
///     reject non-cells first so we never dereference a double or an immediate.
fn emit_type_test(ops: &mut Assembler, v: u8, expected: LType, numeric: bool, pass: DynamicLabel) {
    let m = 0; // rax
    match expected {
        LType::Integer => dynasm!(ops
            ; .arch x64
            ; cmp Rq(v), r14
            ; jae =>pass
        ),
        LType::Double if numeric => dynasm!(ops
            ; .arch x64
            ; cmp Rq(v), r14
            ; jb =>pass
        ),
        LType::Double => dynasm!(ops
            ; .arch x64
            ; cmp Rq(v), r14
            ; jae >guard_fail // an integer
            ; test Rq(v), r14
            ; jnz =>pass
            ; guard_fail:
        ),
        LType::Nil => dynasm!(ops
            ; .arch x64
            ; cmp Rq(v), (LBoxed::VALUE_NIL as i32)
            ; jz =>pass
        ),
        LType::Bool => dynasm!(ops
            ; .arch x64
            ; mov Rq(m), Rq(v)
            ; or Rq(m), 1 // false(6) -> 7, true(7) -> 7
            ; cmp Rq(m), (LBoxed::VALUE_TRUE as i32)
            ; jz =>pass
        ),
        LType::Table => dynasm!(ops
            ; .arch x64
            ; mov Rq(m), QWORD (LBoxed::NOT_CELL_MASK as i64)
            ; test Rq(v), Rq(m)
            ; jnz >guard_fail // not a cell
            ; cmp BYTE [Rq(v)], (LBoxed::KIND_TABLE as i8)
            ; jz =>pass
            ; guard_fail:
        ),
        LType::Closure => dynasm!(ops
            ; .arch x64
            ; mov Rq(m), QWORD (LBoxed::NOT_CELL_MASK as i64)
            ; test Rq(v), Rq(m)
            ; jnz >guard_fail // not a cell
            ; movzx Rd(m), BYTE [Rq(v)]
            ; sub Rd(m), (LBoxed::KIND_LCLOSURE as i32) // LClosure/NClosure, adjacent
            ; cmp Rd(m), 1
            ; jbe =>pass
            ; guard_fail:
        ),
        LType::String => dynasm!(ops
            ; .arch x64
            ; mov Rq(m), QWORD (LBoxed::NOT_CELL_MASK as i64)
            ; test Rq(v), Rq(m)
            ; jnz >guard_fail // not a cell
            ; movzx Rd(m), BYTE [Rq(v)]
            ; sub Rd(m), (LBoxed::KIND_OWNED as i32) // Owned/Interned, adjacent
            ; cmp Rd(m), 1
            ; jbe =>pass
            ; guard_fail:
        ),
        LType::Userdata => dynasm!(ops
            ; .arch x64
            ; mov Rq(m), QWORD (LBoxed::NOT_CELL_MASK as i64)
            ; test Rq(v), Rq(m)
            ; jnz >guard_fail // not a cell
            ; cmp BYTE [Rq(v)], (LBoxed::KIND_USERDATA as i8)
            ; jz =>pass
            ; guard_fail:
        ),
    }
}

/// Whether the window carries values across a residual: any other flushes it first. See Note
/// [Window allocation].
pub(crate) fn keeps_window(res: &Residual) -> bool {
    matches!(res, Residual::ExecWindow(_) | Residual::GuardDynamic(_) | Residual::Emit(_))
        || inline_guard(res)
        || matches!(res, Residual::Jump(_) | Residual::PatchableJump(_) | Residual::Select(_) | Residual::Branch { .. })
        || matches!(res, Residual::Thunk(_) | Residual::Tripped(_) | Residual::GuardWitness { .. })
        || inline_shift(res).is_some()
        || keeps_frame(res)
        || matches!(res, Residual::Enter(_) | Residual::Leave(_))
}

/// A guard tested inline, in the window register caching its slot: a type guard, or a function's
/// identity guard.
pub(crate) fn inline_guard(res: &Residual) -> bool {
    matches!(res, Residual::Guard {
        expected: LType::Integer | LType::Double | LType::Nil | LType::Bool | LType::Table | LType::Closure | LType::String | LType::Userdata,
        ..
    } | Residual::NumericGuard { .. } | Residual::LuaGuard { .. } | Residual::NativeGuard { .. })
}

/// The slot an inline guard tests.
pub(crate) fn guarded_slot(res: &Residual) -> usize {
    match res {
        Residual::Guard { idx, .. } | Residual::NumericGuard { idx, .. } | Residual::LuaGuard { idx, .. } | Residual::NativeGuard { idx, .. } => *idx,
        res => unreachable!("not a guard: {res}"),
    }
}

/// The `SKIP`s a window op's stencil can be copied at: none where stencils
/// aren't copied (`COPIES`), and the op runs through its interpreter path. A
/// skip is below `WINDOW`, the stencils there are, even for an op with no
/// operands.
fn usable_skips(stencils: &mut Stencils, w: &dyn Window) -> SmallVec<[usize; WINDOW]> {
    (0..=(WINDOW - w.arity()).min(WINDOW - 1)).filter(|&skip| stencils.body(w, skip, 0).is_ok()).collect()
}

/// The alignment of a loop header's code, which a loop's back edge enters on
/// every iteration: where the code falls on the fetch window's and cache line's
/// boundaries otherwise moves with the size of all the code before it.
const LOOP_ALIGN: usize = 32;

/// Multi-byte NOPs, by length (1 to 9 bytes), as the Intel and AMD
/// optimization manuals recommend them.
const NOPS: [&[u8]; 9] = [
    &[0x90],
    &[0x66, 0x90],
    &[0x0f, 0x1f, 0x00],
    &[0x0f, 0x1f, 0x40, 0x00],
    &[0x0f, 0x1f, 0x44, 0x00, 0x00],
    &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
    &[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00],
    &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    &[0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
];

/// A cache line, which a branch on `select` doesn't cross (feature
/// `align_selects`): a compare and its conditional jump are fused into one
/// operation, but not across a line.
const CACHE_LINE: usize = 64;

/// The bytes of a `Select`'s test of one target: `cmp rax, imm32; jnz rel32`
/// (dynasm encodes the target's index as an imm32).
const SELECT_TEST: usize = 12;

/// The bytes of a `GuardDynamic`'s test: `cmp qword [r12 + disp32], imm32; jz
/// rel32` (dynasm encodes the 1 as an imm32).
const GUARD_TEST: usize = 18;

/// Pad the code `ops` assembles at `base` with NOPs, which the code before
/// may fall through, to a multiple of `align`: the bytes padded.
fn pad(ops: &mut Assembler, base: usize, align: usize) -> usize {
    let padding = (align - (base + ops.offset().0) % align) % align;
    let mut left = padding;
    while left > 0 {
        let nop = NOPS[left.min(NOPS.len()) - 1];
        ops.extend(nop);
        left -= nop.len();
    }
    padding
}

/// How many of a block's residuals its code runs: up to its first jump or thunk no guard before
/// it can skip. See Note [Contraction].
pub(crate) fn runs_to(residuals: &[Residual]) -> usize {
    // Whether the residual before can skip this one: a guard's side exit.
    let mut guarded = false;
    for (off, res) in residuals.iter().enumerate() {
        if matches!(res, Residual::Jump(_) | Residual::PatchableJump(_) | Residual::Thunk(_) | Residual::Tripped(_)) && !guarded {
            return off + 1;
        }
        guarded = is_guard(res);
    }
    residuals.len()
}

/// Whether a residual is a guard: passing, it skips the residual after it, its side exit.
pub(crate) fn is_guard(res: &Residual) -> bool {
    matches!(res, Residual::Guard { .. } | Residual::NumericGuard { .. } | Residual::NativeGuard { .. }
        | Residual::LuaGuard { .. } | Residual::GuardWitness { .. } | Residual::EpochCheck { .. } | Residual::HashGuard { .. }
        | Residual::GuardDynamic(_) | Residual::ReturnedFrom(_))
}

/// The blocks a residual jumps to.
pub(crate) fn jump_targets(res: &Residual) -> SmallVec<[BlockId; 2]> {
    match res {
        Residual::Jump(target) | Residual::PatchableJump(target) => smallvec::smallvec![*target],
        Residual::Select(targets) => targets.iter().map(|target| target.1).collect(),
        Residual::Branch { hot, cold } => smallvec::smallvec![*hot, *cold],
        _ => SmallVec::new(),
    }
}

impl JitContext {
    pub fn new() -> Self {
        let size = jit_size();
        let near = Self::find_near(size);
        assert!(near != core::ptr::null_mut());
        let mut memory = dynasmrt::mmap::MutableBuffer::new_with_hint(size, near).unwrap();
        debug!("allocated JIT memory @ {:?}", memory.as_ptr());
        // Set the JIT memory to the max size initially, so that we don't need to
        // mprotect back to mutable just to reserve
        memory.set_len(size);
        let mut perf_map = None;
        #[cfg(feature = "perf")]
        {
            perf_map = {
                let pid = std::process::id();
                let path = format!("/tmp/perf-{}.map", pid);
                std::fs::File::create(path).ok().map(|f| std::cell::RefCell::new(f))
            };
        }
        let mut window_dump = None;
        #[cfg(feature = "window_dump")]
        {
            window_dump = std::fs::File::create("window_dump.txt").ok().map(std::cell::RefCell::new);
        }
        let mut jctx = Self {
            memory: Cell::new(memory.make_exec().unwrap()),
            blocks: HashMap::default(),
            pending: BTreeMap::new(),
            thunk_sites: HashMap::default(),
            linked_sites: HashMap::default(),
            region_sites: Vec::new(),
            patchable_sites: HashMap::default(),
            region_patchables: Vec::new(),
            frame_sites: HashMap::default(),
            region_frames: Vec::new(),
            region_headers: Default::default(),
            exposed: Default::default(),
            #[cfg(feature = "tracing")]
            ssa_regions: 0,
            #[cfg(feature = "tracing")]
            traced_line: 0,
            region_base: 0,
            emitted_colds: HashMap::default(),
            waiting: HashMap::default(),
            lua_entries: HashMap::default(),
            edges: Edges::new(),
            region_set: None,
            region_edges: Vec::new(),
            region_calls: Vec::new(),
            call_waiting: HashMap::default(),
            region_tail_calls: Vec::new(),
            tail_waiting: HashMap::default(),
            frame_ops: Vec::new(),
            stencils: Stencils::default(),
            // `LUNACY_JIT_PADDING` bytes are left unused at the buffer's start,
            // to time the same code at other places in its cache lines.
            used: std::env::var("LUNACY_JIT_PADDING").map_or(0, |bytes| bytes.parse().expect("LUNACY_JIT_PADDING: a number of bytes")),
            size,
            exit_snapshot: 0,
            perf_map,
            window_dump,
            #[cfg(feature = "window_dump")]
            window_counts: Default::default(),
            #[cfg(feature = "jit_disasm")]
            disasm: Default::default(),
            #[cfg(feature = "jit_disasm")]
            functions: Default::default(),
            trace_policy: match std::env::var("LUNACY_TRACES").as_deref() {
                Ok("streaming") => None,
                _ => Some(Policy::from_env()),
            },
            // Code lowered from SSA runs its window ops only as stencils.
            lowers: COPIES && std::env::var("LUNACY_JIT").is_ok_and(|jit| jit == "ssa" || jit.starts_with("ssa:")),
            lowerable: std::env::var("LUNACY_JIT").ok().and_then(|jit| jit.strip_prefix("ssa:")?.parse().ok()).unwrap_or(usize::MAX),
            lowerings: Default::default(),
        };
        jctx.emit_snapshot_code();
        jctx
    }

    /// Commit `flush_snapshot` and `exit_snapshot`, with rax a snapshot's
    /// address. See Note [Snapshots].
    fn emit_snapshot_code(&mut self) {
        let base = self.end();
        let mut ops = Assembler::new(base.0 as usize);
        let flush = ops.offset();
        jit_note!(self, ops, "flush_snapshot");
        // Window register `i` at `[rsp + i * 8]`, its XMM half at `[rsp +
        // (WINDOW + i) * 8]`.
        dynasm!(ops ; .arch x64 ; sub rsp, (WINDOW * 8) as i32);
        for r in 0..WINDOW {
            dynasm!(ops ; .arch x64 ; vmovq QWORD [rsp + (r * 8) as i32], Rx(xmm(r)));
        }
        for &reg in WINDOW_REGS[..WINDOW].iter().rev() {
            dynasm!(ops ; .arch x64 ; push Rq(reg));
        }
        dynasm!(ops
            ; .arch x64
            ; mov ecx, DWORD [rax + 8]
            ; lea rdx, [rax + 12]
            ; test ecx, ecx
            ; jz >done
            ; store:
            ; movsx rsi, WORD [rdx]
            ; movzx edi, WORD [rdx + 2]
            ; mov r8, QWORD [rsp + rdi * 8]
            // An XMM half's value, boxed.
            ; cmp edi, WINDOW as i32
            ; jb >boxed
            ; sub r8, r14
            ; boxed:
            ; mov QWORD [r13 + rsi * 8], r8
            ; add rdx, 4
            ; dec ecx
            ; jnz <store
            ; done:
            // The offset of the `PackedLocation`.
            ; movzx ecx, WORD [rax + 4]
            ; mov WORD r12 => RunState.current_off, cx
        );
        for &reg in &WINDOW_REGS[..WINDOW] {
            dynasm!(ops ; .arch x64 ; pop Rq(reg));
        }
        dynasm!(ops ; .arch x64 ; add rsp, (WINDOW * 8) as i32 ; ret);
        let exit = ops.offset();
        jit_note!(self, ops, "exit_snapshot");
        // A trap at the snapshot's block and `current_off`, what a region
        // returns for one: see `Specializer::run`.
        // The inlined calls the snapshot is inside write their entries first. See Note [Inlined
        // calls].
        dynasm!(ops
            ; .arch x64
            ; call extern base.0 as usize + flush.0
            ; mov BYTE r12 => RunState.trap, 1
            ; mov rbx, rax
            ; movzx r15d, WORD [rbx + 6]
            ; test r15d, r15d
            ; jz >unwound
            ; unwind:
            ; mov rdi, r12
            ; mov rsi, rsp
            ; call extern (JitHelper::unwind_inlined as *const () as usize)
            ; add rsp, (crate::vm::INLINE_KEPT * 8) as i32
            ; dec r15d
            ; jnz <unwind
            ; unwound:
            ; mov eax, DWORD [rbx]
            ; mov rcx, QWORD ((-4i32 as u64) << 32) as i64
            ; or rax, rcx
            ; pop r13
            ; add rsp, (FRAME_WORDS * 8) as i32
            ; pop rbx
            ; pop rbp
            ; ret
        );
        let buf = ops.finalize().unwrap();
        self.reserve(buf.len());
        let code = self.commit(base, &buf).expect("committed snapshot code") as usize;
        #[cfg(feature = "jit_disasm")]
        self.disasm.committed(code, buf.len(), "snapshot code".to_string());
        self.add_to_perf_map(code, buf.len(), "jit_snapshot_code");
        self.exit_snapshot = code + exit.0;
    }

    pub fn add_to_perf_map(&self, addr: usize, size: usize, name: &str) {
        #[cfg(feature = "perf")]
        if let Some(ref map) = self.perf_map {
            let mut map = map.borrow_mut();
            writeln!(map, "{:x} {:x} {}", addr, size, name).ok();
        }
    }

    fn find_near(size: usize) -> *mut core::ffi::c_void {
        let target = JitHelper::check_guard as *mut u8 as usize;
        let MAX_DIST = 2isize.pow(31);
        let maps = rsprocmaps::from_path("/proc/self/maps").unwrap();
        // Our goal is to find an available place in memory such that our entire `size` buffer is
        // within 2GB of the target.
        // This means that we can
        // 1) allocate memory before it, with a start <2GB away, and a `size` hole
        // 2) allocate memory after it, with a start <2GB-`size` away, and a `size` hole
        // Really this needs to have the target be a *range* and require a buffer that is within
        // distance of both the start and end, and then we should compute the start and end based
        // off all of our closure call targets...but it isn't likely to matter, so we don't.
        let res = maps.map_windows(|[first, second]| {
            let (Ok(first), Ok(second)) = (first, second) else { return None };
            // Case 1
            if (target as isize - first.address_range.end as isize).abs() < MAX_DIST && (second.address_range.begin - first.address_range.end) as usize >= size {
                debug!("Found near JIT location @ {:#x}", first.address_range.end);
                return Some(first.address_range.end as *mut core::ffi::c_void);
            }
            None
        }).flatten().next();
        res.unwrap_or(core::ptr::null_mut())
    }

    fn end(&self) -> JitPtr {
        let mut buf = self.memory.take();
        let ptr = JitPtr(unsafe { buf.as_ptr().add(self.used).cast() });
        self.memory.set(buf);
        ptr
    }

    // Reserve memory in the JIT buffer
    fn reserve(&mut self, len: usize) {
        assert!(self.used + len < self.size, "JIT code past the end of its buffer");
        self.used += len;
    }

    // Commit contents 
    fn commit(&mut self, ptr: JitPtr, contents: &[u8]) -> Option<*mut u8> {
        let mut mutable = self.memory.take().make_mut().unwrap();
        #[cfg(debug_assertions)]
        {
            assert!(ptr.0 >= mutable.as_mut_ptr());
            assert!(ptr.0 <= unsafe { mutable.as_mut_ptr().add(self.used) });
            assert!(unsafe { ptr.0.add(contents.len()) } <= unsafe { mutable.as_mut_ptr().add(self.used) });
        }
        let ptr = unsafe { mutable.as_mut_ptr().offset(ptr.0.offset_from(mutable.as_mut_ptr())) };
        unsafe { core::slice::from_raw_parts_mut(ptr, contents.len()).copy_from_slice(contents) };
        self.memory.set(mutable.make_exec().unwrap());
        Some(ptr)
    }

    /// The function of the prototype at `proto`'s frame size is now `size`: JIT code's calls of it
    /// hold that. See Note [Inlined calls].
    pub fn frame_grew(&mut self, proto: usize, size: usize) {
        for at in self.frame_sites.get(&proto).cloned().unwrap_or_default() {
            self.patch(at, &(size as u64).to_le_bytes());
        }
    }

    /// Overwrite committed code at `at` with `bytes`.
    fn patch(&mut self, at: usize, bytes: &[u8]) {
        let mut mutable = self.memory.take().make_mut().unwrap();
        let start = mutable.as_mut_ptr() as usize;
        assert!(at >= start && at + bytes.len() <= start + self.used, "patching outside committed code");
        unsafe { core::slice::from_raw_parts_mut(at as *mut u8, bytes.len()).copy_from_slice(bytes) };
        self.memory.set(mutable.make_exec().unwrap());
    }
}

impl<'src, 'intern> Specializer<'src, 'intern> {
    /// JIT compile the region entered at `id`, whose code is `depth` inlined calls deep, its frame
    /// `offset` slots past the window's (`offset_past`).
    pub fn jit_compile(&mut self, id: BlockId, owner: &mut Owner, depth: usize, offset: usize, selects: bool) {
        #[cfg(feature = "tracing")]
        crate::tracing::begin("jit", "compile", &[("block_id", id.0.into())]);
        // See Note [Region selection].
        self.jctx.region_set = selects.then(|| self.select_region(id));
        debug!("JIT compiling block {:?}", id);
        window_dump!(self.jctx, "== region entered at block {}", id.0);
        let base = self.jctx.end();
        self.jctx.region_base = base.0 as usize;
        let mut ops = dynasmrt::VecAssembler::<dynasmrt::x64::X64Relocation>::new(base.0 as usize);
        let entry = ops.offset();
        #[cfg(feature = "jit_disasm")]
        {
            self.jctx.functions = self.inline_chains(id);
        }
        jit_note!(self.jctx, ops, "region entry: prologue");

        // SystemV ABI is RDI, RSI, RDX, RCX, R8, R9
        // JitExec (rust-preserve-none): R12=state, R13=base_ptr

        dynasm!(ops
            ; .arch x64
            ; push rbp
            ; mov rbp, rsp
            ; push rbx
            // The upvalue cells. See Note [Upvalue cells].
            ; sub rsp, (FRAME_WORDS * 8) as i32
            // The initial base_ptr, where the code after an inlined call takes it back from: the
            // base of the innermost frame made, `offset` slots below the base it's entered with
            // in inlined calls whose frames aren't made. See Note [Inlined frames].
            ; lea rax, [r13 - (offset * 8) as i32]
            ; push rax
        );
        emit_pin(&mut ops);
        // Entered inside inlined calls, the interpreter's entries for them kept as their code
        // keeps them. See Note [Inlined calls].
        if depth > 0 {
            jit_note!(self.jctx, ops, "adopt {depth} inlined calls' entries");
            dynasm!(ops
                ; .arch x64
                ; sub rsp, (crate::vm::INLINE_KEPT * 8 * depth) as i32
                ; mov rdi, r12
                ; mov rsi, rsp
                ; mov edx, depth as i32
                ; call extern (JitHelper::adopt_inlined as *const () as usize)
            );
        }
        // The cells the entered block's facts are about. See Note [Upvalue cells].
        jit_note!(self.jctx, ops, "fill the upvalue cells the entry's facts are about");
        emit_fill_cells(&mut ops, self.blocks[id.0].cells, depth);
        // TODO: Pin state.vals.as_ptr() to a register, which will let us remove a lot of the
        // JitHelper function calls.

        let mut compiled_offsets = Vec::new();
        let mut pool = Pool::default();
        pool.exits = (0..=crate::specialize::MAX_INLINE_DEPTH as usize).map(|_| ops.new_dynamic_label()).collect();
        let mut plans = Plans::default();
        // We may have already JIT this block, if it was jumped to by another block
        // first. In that case we just have to jump to it.
        let mut successor = None;
        let lowered = if self.jctx.blocks.contains_key(&id) { None } else { self.region_ssa(id, offset) };
        if let Some(block) = self.jctx.blocks.get(&id) {
            debug_assert_eq!((block.depth, block.offset), (depth, offset), "a region entered at another depth than its block's code");
            // Load the window the block is entered with.
            let loads = WindowAlloc::default().transfer(&block.window);
            jit_note!(self.jctx, ops, "load the window block {} is entered with, and jump to it", id.0);
            let counted = window_count!(self.jctx, &mut ops, loads);
            window_dump!(self.jctx, "block {} compiled already, entered with {}: {}{counted}", id.0, block.window, emits_line(&loads));
            for emit in loads {
                emit_window_move(&mut ops, emit, offset);
            }
            self.load_returned(&mut ops, id);
            dynasm!(ops
            ; jmp extern block.ptr.0 as usize
            );
        } else if let (Some(policy), Some(mut lowered)) = (self.jctx.trace_policy, lowered) {
            // Its code lowered from its SSA, its entry's as the template JIT's would be entered.
            let linked = self.jctx.waiting.get(&id).and_then(|sites| sites.last()).map(|site| site.window.clone());
            plans = self.plan_blocks(id, &lowered.units, policy, linked.as_ref());
            let mut window = WindowAlloc::entering(plans[&id].entry_window(linked.as_ref().unwrap_or(&Cache::default())));
            window.forget(&crate::window_alloc::Values);
            let window = window.cache().clone();
            let loads = WindowAlloc::default().transfer(&window);
            jit_note!(self.jctx, ops, "load the entry window");
            let counted = window_count!(self.jctx, &mut ops, loads);
            window_dump!(self.jctx, "region entry block {} loads {}{counted}", id.0, emits_line(&loads));
            for emit in loads {
                emit_window_move(&mut ops, emit, offset);
            }
            self.load_returned(&mut ops, id);
            self.jit_lowered(&mut lowered, window, depth, offset, &mut ops, &mut pool, owner, &plans, &mut compiled_offsets);
        } else {
            // Load the window the block is entered with, clean from the stack
            // (empty, streaming).
            // A thunk waiting to be linked into the block is the one whose path
            // got it hot: it's entered with that thunk's window. See Note [Thunk
            // stitching].
            let linked = self.jctx.waiting.get(&id).and_then(|sites| sites.last()).map(|site| site.window.clone());
            let window = match self.jctx.trace_policy {
                Some(policy) => {
                    #[cfg(feature = "tracing")]
                    {
                        self.jctx.traced_line = unsafe { (*self.proto).line_defined } as usize;
                    }
                    plans = self.plan_region(id, policy, linked.as_ref(), offset);
                    plans[&id].entry_window(linked.as_ref().unwrap_or(&Cache::default()))
                }
                None => linked.clone().unwrap_or_default(),
            };
            let loads = WindowAlloc::default().transfer(&window);
            jit_note!(self.jctx, ops, "load the entry window");
            let counted = window_count!(self.jctx, &mut ops, loads);
            window_dump!(self.jctx, "region entry block {} loads {}{counted}", id.0, emits_line(&loads));
            for emit in loads {
                emit_window_move(&mut ops, emit, offset);
            }
            self.load_returned(&mut ops, id);
            // A loop header starts aligned. The entry's code is reserved as a
            // whole below, padding and all.
            #[cfg(feature = "align_loops")]
            if self.jctx.region_headers.contains(&id) {
                jit_note!(self.jctx, ops, "loop header padding, to {LOOP_ALIGN} bytes");
                pad(&mut ops, base.0 as usize, LOOP_ALIGN);
            }
            // We need to skip over the uncommitted prologue
            let new_block = JitPtr(unsafe { base.0.add(ops.offset().0) });
            self.jctx.blocks.insert(id, JitBlock { ptr: new_block, window, depth, offset });
            let start_off = ops.offset().0;
            let (_block, entry_succ) = self.jit_block(id, depth, offset, &mut ops, &mut pool, owner, &plans);
            successor = entry_succ;
            compiled_offsets.push((id, start_off, ops.offset().0));
        }


        // Reserve the full length of our compiled function
        let end = ops.offset();
        self.jctx.reserve(end.0);

        // Now we need to go through and also compile all of the pending labels for other blocks.
        loop {
            // Try to use the successor label first, if it exists
            // Else pop the next pending
            // If there are none remaining, we're done.
            let successor_pair = successor.and_then(|succ| self.jctx.pending.remove(&succ).map(|pending| (succ, pending)));
            let Some((pending_block, pending)) = successor_pair.or_else(|| self.jctx.pending.pop_first()) else { break };
            debug!("pending block {:?} {:?}", pending_block.0, pending.label);
            if pending.cold {
                // A cold edge: room for a jump to the block once it has code, else the window
                // stored and an exit to it. See Note [Region selection].
                let start = ops.offset();
                dynasm!(ops
                    ; =>pending.label
                );
                jit_note!(self.jctx, ops, "cold edge into block {}, entered with {}", pending_block.0, pending.window);
                self.jctx.region_edges.push((pending_block, ops.offset().0, pending.window.clone()));
                ops.extend(&NOP5);
                // An exit to the block as any other, not a thunk's: the interpreter enters it,
                // counting the edge, so it compiles once hot.
                let stores = WindowAlloc::entering(pending.window.clone()).stores();
                let counted = window_count!(self.jctx, &mut ops, stores);
                window_dump!(self.jctx, "cold edge into block {}: exit after {}{counted}", pending_block.0, emits_line(&stores));
                for emit in stores {
                    emit_window_move(&mut ops, emit, pending.offset);
                }
                dynasm!(ops
                    ; .arch x64
                    ; mov rax, QWORD (Location(pending_block, 0).pack().bits() as i64)
                    ; mov BYTE r12 => RunState.trap, 1
                    ; jmp =>pool.exits[pending.depth]
                );
                self.jctx.reserve(ops.offset().0 - start.0);
                successor = None;
                continue;
            }
            // A loop header starts aligned: its padding reserved first, so the
            // block's pointer is past it.
            #[cfg(feature = "align_loops")]
            if self.jctx.region_headers.contains(&pending_block) {
                jit_note!(self.jctx, ops, "loop header padding, to {LOOP_ALIGN} bytes");
                let padding = pad(&mut ops, base.0 as usize, LOOP_ALIGN);
                self.jctx.reserve(padding);
            }
            let pending_ptr = self.jctx.end();
            let pending_start = ops.offset();
            self.jctx.blocks.insert(pending_block, JitBlock { ptr: pending_ptr, window: pending.window, depth: pending.depth, offset: pending.offset });
            dynasm!(ops
                ; =>pending.label
            );
            let (_block, next_succ) = self.jit_block(pending_block, pending.depth, pending.offset, &mut ops, &mut pool, owner, &plans);
            successor = next_succ;
            compiled_offsets.push((pending_block, pending_start.0, ops.offset().0));
            self.jctx.reserve(ops.offset().0 - pending_start.0);
        }

        let stubs = ops.offset();
        for (label, stub) in std::mem::take(&mut pool.stubs) {
            dynasm!(ops ; .arch x64 ; =>label);
            match stub {
                Stub::Exit { snapshot } => {
                    jit_note!(self.jctx, ops, "an unlinked patchable jump's exit");
                    dynasm!(ops
                        ; .arch x64
                        ; lea rax, [=>snapshot]
                        ; jmp extern self.jctx.exit_snapshot
                    );
                }
                Stub::ColdEntry { record, cold } => {
                    jit_note!(self.jctx, ops, "into a cold stencil");
                    dynasm!(ops
                        ; .arch x64
                        ; lea rax, [=>record]
                        ; mov QWORD r12 => RunState.cold_site, rax
                    );
                    match cold {
                        JumpTo::Code(code) => dynasm!(ops ; .arch x64 ; jmp extern code),
                        JumpTo::Label(label) => dynasm!(ops ; .arch x64 ; jmp =>label),
                    }
                }
                Stub::EmittedCold { cold, regs, key } => {
                    jit_note!(self.jctx, ops, "an emitted op's cold code");
                    self.jctx.emitted_colds.insert(key, base.0 as usize + ops.offset().0);
                    dynasm!(ops ; .arch x64 ; mov r10, QWORD r12 => RunState.cold_site);
                    cold(&mut ops, &regs, &crate::emitted::Record);
                }
                Stub::Select { aligned, exit, join } => {
                    jit_note!(self.jctx, ops, "exit {exit}, selected");
                    if aligned {
                        dynasm!(ops ; .arch x64 ; add rsp, 8);
                    }
                    dynasm!(ops
                        ; .arch x64
                        ; mov QWORD r12 => RunState.select, exit as i32
                        ; jmp =>join
                    );
                }
                Stub::Way { aligned, moves, to, count, offset } => {
                    jit_note!(self.jctx, ops, "an exit's way");
                    if aligned {
                        dynasm!(ops ; .arch x64 ; add rsp, 8);
                    }
                    if let Some(at) = count {
                        emit_count(&mut ops, at);
                    }
                    for emit in moves {
                        emit_window_move(&mut ops, emit, offset);
                    }
                    match to {
                        JumpTo::Code(code) => dynasm!(ops ; .arch x64 ; jmp extern code),
                        JumpTo::Label(label) => dynasm!(ops ; .arch x64 ; jmp =>label),
                    }
                }
            }
        }
        self.jctx.reserve(ops.offset().0 - stubs.0);

        let epilogue = ops.offset();
        for depth in (1..=pool.deepest).rev() {
            jit_note!(self.jctx, ops, "exit {depth} inlined calls deep: their entries written");
            dynasm!(ops ; .arch x64 ; =>pool.exits[depth] ; mov rbx, rax);
            for _ in 0..depth {
                dynasm!(ops
                    ; .arch x64
                    ; mov rdi, r12
                    ; mov rsi, rsp
                    ; call extern (JitHelper::unwind_inlined as *const () as usize)
                    ; add rsp, (crate::vm::INLINE_KEPT * 8) as i32
                );
            }
            dynasm!(ops ; .arch x64 ; mov rax, rbx ; jmp ->exit_jit);
        }
        jit_note!(self.jctx, ops, "exit_jit: epilogue");
        dynasm!(ops
            ; .arch x64
            ; =>pool.exits[0]
            ; ->exit_jit:
            ; pop r13
            ; add rsp, (FRAME_WORDS * 8) as i32
            ; pop rbx
            ; pop rbp
            ; ret
        );
        self.jctx.reserve(ops.offset().0 - epilogue.0);

        let pool_start = ops.offset();
        // Its address aligned, not just its offset in the region: a region starts wherever the
        // buffer's last code ended, and a misaligned 8 byte entry splits cache lines.
        pad(&mut ops, base.0 as usize, 8);
        jit_note!(self.jctx, ops, "{}", crate::disasm::POOL);
        // Records last: their displacements are to value entries, which are
        // then placed.
        let (records, entries): (Vec<_>, Vec<_>) = pool.entries.into_iter().partition(|(_, entry)| matches!(entry, PoolEntry::Record(..)));
        for (label, entry) in entries.into_iter().chain(records) {
            let bytes = match entry {
                PoolEntry::Value(value) => value.to_le_bytes().to_vec(),
                PoolEntry::Address(target) => {
                    let offset = ops.labels().resolve_dynamic(target).expect("pool entry for a placed label");
                    ((base.0 as usize + offset.0) as u64).to_le_bytes().to_vec()
                }
                PoolEntry::Snapshot(snapshot) => snapshot.bytes(),
                PoolEntry::Record(exits, values, _name, _captures) => {
                    jit_note!(self.jctx, ops, "site record of {_name}: captures {:x?}", _captures.as_slice());
                    let mut bytes = Vec::new();
                    for exit in exits {
                        let offset = ops.labels().resolve_dynamic(exit).expect("a record for a placed site");
                        bytes.extend(((base.0 as usize + offset.0) as u64).to_le_bytes());
                    }
                    // Placed here, as every entry is 8 bytes aligned.
                    let here = ops.offset().0 as isize;
                    for value in values {
                        let at = ops.labels().resolve_dynamic(value).expect("a record's value placed before it").0 as isize;
                        bytes.extend(i32::try_from(at - here).expect("a pool within i32 of its records").to_le_bytes());
                    }
                    bytes.resize(bytes.len().next_multiple_of(8), 0);
                    bytes
                }
            };
            dynasm!(ops ; =>label);
            ops.extend(&bytes);
        }
        self.jctx.reserve(ops.offset().0 - pool_start.0);

        debug!("drained pending");
        let patchables: Vec<(BlockId, usize, usize, usize, Cache)> = std::mem::take(&mut self.jctx.region_patchables).into_iter()
            .map(|(block, off, at, exit, window)| (block, off, at, ops.labels().resolve_dynamic(exit).expect("a patchable jump's exit placed").0, window))
            .collect();
        let frames: Vec<(usize, usize)> = std::mem::take(&mut self.jctx.region_frames).into_iter()
            .map(|(proto, entry)| (proto, ops.labels().resolve_dynamic(entry).expect("a frame size's entry placed").0))
            .collect();
        let buf = ops.finalize().unwrap();
        let Some(slab) = self.jctx.commit(base, buf.as_slice()) else { panic!() };
        for (proto, at) in frames {
            self.jctx.frame_sites.entry(proto).or_default().push(slab as usize + at);
        }
        let entrypoint: JitExec = unsafe { core::mem::transmute(slab.add(entry.0)) };
        for (block, off, at, window) in std::mem::take(&mut self.jctx.region_sites) {
            self.jctx.thunk_sites.insert((block, off), ThunkSite { at: slab as usize + at, window });
        }
        for (target, at, window) in std::mem::take(&mut self.jctx.region_edges) {
            self.jctx.waiting.entry(target).or_default().push(ThunkSite { at: slab as usize + at, window });
        }
        self.jctx.region_set = None;
        for (block, off, at, exit, window) in patchables {
            self.jctx.patchable_sites.insert((block, off), (ThunkSite { at: slab as usize + at, window }, slab as usize + exit));
        }
        // Thunk sites waiting for a block compiled here jump to it now.
        let ready: Vec<BlockId> = self.jctx.waiting.keys().filter(|target| self.jctx.blocks.contains_key(target)).copied().collect();
        for target in ready {
            for site in self.jctx.waiting.remove(&target).unwrap() {
                self.stitch_thunk(site, target);
            }
        }

        let (source, line) = {
            let proto = self.proto;
            let source = unsafe { String::from_utf8_lossy((*proto).source.data).to_string().replace("\0", "") };
            let line = unsafe { (*proto).line_defined };
            (source, line)
        };
        #[cfg(feature = "jit_disasm")]
        self.jctx.disasm.committed(slab as usize, buf.len(), format!("region entered at block {}, function {source}:{line}", id.0));

        // Every address of the region named: by its block, or by the region.
        #[cfg(feature = "perf")]
        {
            let mut blocks = compiled_offsets;
            blocks.sort_by_key(|&(_, start, _)| start);
            let mut at = 0;
            for (bid, start, end) in blocks {
                if start > at {
                    self.jctx.add_to_perf_map(unsafe { slab.add(at) } as usize, start - at, &format!("jit_region_{} {}:{}", id.0, source, line));
                }
                self.jctx.add_to_perf_map(
                    unsafe { slab.add(start) } as usize,
                    end - start,
                    &format!("jit_block_{} {}:{}", bid.0, source, line)
                );
                at = at.max(end);
            }
            if buf.len() > at {
                self.jctx.add_to_perf_map(unsafe { slab.add(at) } as usize, buf.len() - at, &format!("jit_region_{} {}:{}", id.0, source, line));
            }
            self.jctx.perf_map.as_mut().map(|mut map| map.get_mut().sync_all());
        }

        self.blocks[id.0 as usize].jit_info.entry = Some(entrypoint);
        #[cfg(feature = "tracing")]
        crate::tracing::end("jit", "compile", &[("source", source.as_str().into()), ("line", (line as u64).into())]);
        // Calls waiting for this block to have code call it now, this region's
        // too. See Note [Call linking].
        for (block, site, call) in std::mem::take(&mut self.jctx.region_calls) {
            let site = CallSite { site: slab as usize + site, call: slab as usize + call };
            self.jctx.call_waiting.entry(block).or_default().push(site);
        }
        for site in self.jctx.call_waiting.remove(&id).unwrap_or_default() {
            self.link_call(site, entrypoint);
        }
        for (block, jump) in std::mem::take(&mut self.jctx.region_tail_calls) {
            self.jctx.tail_waiting.entry(block).or_default().push(slab as usize + jump);
        }
        for jump in self.jctx.tail_waiting.remove(&id).unwrap_or_default() {
            self.link_tail_call(jump, entrypoint);
        }
    }

    /// Make the `TailCall` site whose jump is at `jump` jump to `code`. See
    /// Note [Call linking].
    fn link_tail_call(&mut self, jump: usize, code: JitExec) {
        assert!(unsafe { *(jump as *const u8) == 0xe9 }, "a tail call site's jump");
        let rel = i32::try_from(code as isize - (jump as isize + 5)).expect("a version's code within rel32 of a tail call to it");
        let mut bytes = [0xe9, 0, 0, 0, 0];
        bytes[1..].copy_from_slice(&rel.to_le_bytes());
        self.jctx.patch(jump, &bytes);
    }

    /// Where a region is entered at `id` from the interpreter, and `id` starts
    /// with a continuation guard, the call's return value it compares, from
    /// `RunState::returned`. See Note [Call continuations].
    fn load_returned(&self, ops: &mut Assembler, id: BlockId) {
        if let Some(Residual::ReturnedFrom(_)) = self.blocks[id.0].instructions.first() {
            jit_note!(self.jctx, ops, "the return the entry's continuation guard compares");
            dynasm!(ops
                ; .arch x64
                ; mov rax, QWORD r12 => RunState.returned
            );
        }
    }

    /// Make the call site `site` call `code` directly. See Note [Call linking].
    fn link_call(&mut self, site: CallSite, code: JitExec) {
        // Emitted as a `jmp rel32` and a `call rel32`, which the patches replace.
        assert!(unsafe { *(site.site as *const u8) == 0xe9 && *(site.call as *const u8) == 0xe8 }, "a call site's jump and call");
        let rel = i32::try_from(code as isize - (site.call as isize + 5)).expect("a version's code within rel32 of a call to it");
        let mut call = [0xe8, 0, 0, 0, 0];
        call[1..].copy_from_slice(&rel.to_le_bytes());
        // The call's target first, so the direct call is complete before the
        // jump stops skipping it.
        self.jctx.patch(site.call, &call);
        self.jctx.patch(site.site, &NOP5);
    }

    /// The JIT entry of `lclos`'s all-unknown entry block, if it has one.
    fn lua_entry(&mut self, owner: &Owner, lclos: &Tc<LClosure<'src, 'intern>>) -> Option<JitExec> {
        let proto = lclos.ro(owner).prototype;
        if let Some(&entry) = self.jctx.lua_entries.get(&(proto as usize)) {
            return Some(entry);
        }
        let next_stack = unsafe { (*proto).max_stack.into() };
        let ctx = Rc::new(Context::new(next_stack));
        let block = *self.versions.get(&proto)?.get(&(SubPc::new(0), ctx))?;
        let entry = self.blocks[block.0].jit_info.entry?;
        self.jctx.lua_entries.insert(proto as usize, entry);
        Some(entry)
    }

    /// The thunk at `off` in `block` is now a jump to `target`: stitch its JIT
    /// code, if any, now or once `target` has some. See Note [Thunk stitching].
    pub fn link_thunk(&mut self, block: BlockId, off: usize, target: BlockId) {
        // Whether the site was compiled, not whether it ran: a thunk that never
        // ran is linked when it first runs and is forced, to a target compiled
        // by then or not.
        let Some(site) = self.jctx.thunk_sites.remove(&(block, off)) else { return };
        self.jctx.linked_sites.insert((block, off), site.clone());
        if self.jctx.blocks.contains_key(&target) {
            self.stitch_thunk(site, target);
        } else {
            self.jctx.waiting.entry(target).or_default().push(site);
        }
    }

    /// The thunk at `off` in `block` is a thunk again: its JIT code, if linked, exits again. See
    /// Note [Watched tables].
    pub fn unlink_thunk(&mut self, block: BlockId, off: usize) {
        if let Some((site, exit)) = self.jctx.patchable_sites.remove(&(block, off)) {
            let rel = i32::try_from(exit as isize - (site.at as isize + NOP5.len() as isize)).expect("a patchable jump's exit within rel32 of it");
            let mut jmp = [0xe9, 0, 0, 0, 0];
            jmp[1..].copy_from_slice(&rel.to_le_bytes());
            self.jctx.patch(site.at, &jmp);
            self.jctx.thunk_sites.insert((block, off), site);
            return;
        }
        let Some(site) = self.jctx.linked_sites.remove(&(block, off)) else { return };
        for waiting in self.jctx.waiting.values_mut() {
            waiting.retain(|other| other.at != site.at);
        }
        self.jctx.patch(site.at, &NOP5);
        self.jctx.thunk_sites.insert((block, off), site);
    }

    /// Make the thunk site `site` jump into `target`'s JIT code, through its
    /// compensation code.
    fn stitch_thunk(&mut self, site: ThunkSite, target: BlockId) {
        let stub = self.thunk_stub(&site.window, target);
        let rel = i32::try_from(stub as isize - (site.at as isize + NOP5.len() as isize)).expect("a thunk stub within rel32 of its site");
        let mut jmp = [0xe9, 0, 0, 0, 0];
        jmp[1..].copy_from_slice(&rel.to_le_bytes());
        self.jctx.patch(site.at, &jmp);
    }

    /// The compensation code a stitched thunk site jumps to: the transfer from
    /// the thunk's `window` to `target`'s entry window, then a jump into it.
    /// The blocks of the region compiled from `root`: those reached from it, without code, that ran
    /// recently enough. See Note [Region selection].
    /// Build the SSA form of the region entered at `entry`, and record the blocks it exposes. See
    /// Note [Region SSA].
    /// The SSA of the region entered at `entry`, with frame offset `offset`, after its passes, and
    /// its blocks lowered from it if SSA lowering is on and it can be. See Note [SSA lowering].
    fn region_ssa(&mut self, entry: BlockId, offset: usize) -> Option<ssa_lower::Lowered> {
        // Its construction a span of the trace, each graph traced in it marking where a phase ends.
        #[cfg(feature = "tracing")]
        let (traced, line) = {
            self.jctx.ssa_regions += 1;
            let traced = self.jctx.ssa_regions;
            crate::tracing::begin("ssa", "construction", &[("region", traced.into())]);
            (traced, unsafe { (*self.proto).line_defined } as usize)
        };
        let jctx = &self.jctx;
        let blocks = &self.blocks;
        let region = crate::ssa::discover(
            entry,
            offset,
            |block| {
                let block = &blocks[block.0];
                let equal = block.context.as_ref().map_or_else(|| crate::ssa::Equal::from([]), |ctx| {
                    (0..ctx.types.len()).map(|slot| ctx.values.slot_class(slot as u16)).collect()
                });
                (block.pc, &block.instructions[..], equal)
            },
            |block| crate::ssa::reach(jctx.region_set.as_ref().is_none_or(|set| set.contains(&block)), jctx.blocks.contains_key(&block), jctx.exposed.contains(&block)),
        );
        let ssa = crate::ssa::Ssa::build(&region);
        #[cfg(debug_assertions)]
        ssa.verify();
        debug!("SSA of the region entered at block {}:\n{ssa}", entry.0);
        #[cfg(feature = "tracing")]
        ssa.trace(traced, "build", line);
        self.jctx.exposed.extend(ssa.exposed.iter().copied());
        use crate::ssa_passes::{dead_defs, fixpoint, forward_loads, fusions, licm, snapshot_stores, trivial_phis};
        let ssa = fixpoint(ssa, &[trivial_phis, forward_loads, fusions, licm, snapshot_stores, dead_defs], |ssa| {
            #[cfg(debug_assertions)]
            ssa.verify();
            #[cfg(feature = "tracing")]
            ssa.trace(traced, "cleanup", line);
            let _ = ssa;
        });
        #[cfg(feature = "tracing")]
        crate::tracing::end("ssa", "construction", &[("region", traced.into())]);
        if !self.jctx.lowers {
            return None;
        }
        let blocks: Vec<(BlockId, usize)> = region.iter().map(|block| (block.id, block.offset)).collect();
        let lowered = match self.jctx.lowerings.get("lowered") {
            Some(&(regions, _)) if regions >= self.jctx.lowerable => Err("past LUNACY_JIT=ssa:N"),
            _ => self.lower(&blocks, &ssa),
        };
        #[cfg(feature = "tracing")]
        crate::tracing::instant("ssa", "lowered", &[
            ("region", traced.into()),
            ("line", line.into()),
            ("entry", entry.0.into()),
            ("blocks", blocks.len().into()),
            ("lowered", u64::from(lowered.is_ok()).into()),
            ("why", lowered.as_ref().err().copied().unwrap_or("").into()),
        ]);
        let tally = self.jctx.lowerings.entry(lowered.as_ref().err().copied().unwrap_or("lowered")).or_default();
        *tally = (tally.0 + 1, tally.1 + blocks.len());
        if let Err(why) = &lowered {
            debug!("the region entered at block {} isn't lowered from its SSA: {why}", entry.0);
        }
        lowered.ok()
    }

    fn select_region(&self, root: BlockId) -> std::collections::HashSet<BlockId, FxBuildHasher> {
        let targets = |block: BlockId| {
            let residuals = &self.blocks[block.0].instructions;
            residuals[..runs_to(residuals)].iter().flat_map(jump_targets).collect::<SmallVec<[BlockId; 4]>>()
        };
        // Every block the region reaches.
        let mut reached: std::collections::HashSet<BlockId, FxBuildHasher> = Default::default();
        reached.insert(root);
        let mut work = vec![root];
        while let Some(block) = work.pop() {
            for target in targets(block) {
                if !self.jctx.blocks.contains_key(&target) && reached.insert(target) {
                    work.push(target);
                }
            }
        }
        let mut weights: HashMap<BlockId, u32, FxBuildHasher> = HashMap::default();
        for &block in &reached {
            for target in targets(block) {
                if reached.contains(&target) {
                    *weights.entry(target).or_default() += self.jctx.edges.recent(block, target) as u32;
                }
            }
        }
        let root_weight = weights.get(&root).copied().unwrap_or(0).max(HOT_EDGE as u32);
        let heavy = |block: &BlockId| weights.get(block).copied().unwrap_or(0) * 100 >= root_weight * REGION_PERCENT;
        let mut region: std::collections::HashSet<BlockId, FxBuildHasher> = Default::default();
        region.insert(root);
        let mut work = vec![root];
        while let Some(block) = work.pop() {
            for target in targets(block) {
                if reached.contains(&target) && heavy(&target) && region.insert(target) {
                    work.push(target);
                }
            }
        }
        #[cfg(feature = "tracing")]
        {
            // How many of the blocks reached weigh under each share of the root's weight.
            let under = |percent: u32| reached.iter().filter(|block| weights.get(block).copied().unwrap_or(0) * 100 < root_weight * percent).count();
            crate::tracing::instant("jit", "region", &[
                ("root", root.0.into()),
                ("reached", reached.len().into()),
                ("selected", region.len().into()),
                ("root_weight", (root_weight as u64).into()),
                ("under_1", under(1).into()),
                ("under_10", under(10).into()),
                ("under_25", under(25).into()),
                ("under_50", under(50).into()),
                ("under_100", under(100).into()),
            ]);
        }
        region
    }

    fn thunk_stub(&mut self, window: &Cache, target: BlockId) -> usize {
        #[cfg(feature = "jit_disasm")]
        let notes = self.jctx.disasm.begin();
        let block = &self.jctx.blocks[&target];
        let (ptr, entry, offset) = (block.ptr, block.window.clone(), block.offset);
        let base = self.jctx.end();
        let mut ops = dynasmrt::VecAssembler::<dynasmrt::x64::X64Relocation>::new(base.0 as usize);
        let emits = WindowAlloc::entering(window.clone()).transfer(&entry);
        jit_note!(self.jctx, ops, "from the thunk's window {} to block {}'s {}", window, target.0, entry);
        let counted = window_count!(self.jctx, &mut ops, emits);
        window_dump!(self.jctx, "thunk linked from {} into block {} entered with {}: {}{counted}", window, target.0, entry, emits_line(&emits));
        for emit in emits {
            emit_window_move(&mut ops, emit, offset);
        }
        dynasm!(ops
            ; .arch x64
            ; jmp extern ptr.0 as usize
        );
        let buf = ops.finalize().unwrap();
        self.jctx.reserve(buf.len());
        let stub = self.jctx.commit(base, &buf).expect("a committed thunk stub") as usize;
        #[cfg(feature = "jit_disasm")]
        self.jctx.disasm.committed_since(notes, stub, buf.len(), format!("thunk stub into block {}", target.0));
        self.jctx.add_to_perf_map(stub, buf.len(), &format!("jit_thunk_stub {}", target.0));
        stub
    }

    /// Plan the window allocation of the region compiled from `entry`: the blocks
    /// reachable from it not compiled yet, partitioned into traces by the JIT's
    /// policy, each trace planned by one pass. See Note [Trace register
    /// allocation].
    /// With `entered`, the entry's trace starts from that window.
    fn plan_region(&mut self, entry: BlockId, policy: Policy, entered: Option<&Cache>, offset: usize) -> Plans {
        let mut ids = vec![entry];
        // Each block's frame offset (`offset_past`), the entry's `offset`.
        let mut offsets = vec![offset];
        let mut index: HashMap<BlockId, usize, FxBuildHasher> = HashMap::default();
        index.insert(entry, 0);
        let mut next = 0;
        while let Some(&block) = ids.get(next) {
            let mut offset = offsets[next];
            next += 1;
            let residuals = &self.blocks[block.0].instructions;
            for res in &residuals[..runs_to(residuals)] {
                offset = offset_past(res, offset);
                for target in jump_targets(res) {
                    let selected = self.jctx.region_set.as_ref().is_none_or(|set| set.contains(&target));
                    if selected && !self.jctx.blocks.contains_key(&target) && !index.contains_key(&target) {
                        index.insert(target, ids.len());
                        ids.push(target);
                        offsets.push(offset);
                    }
                }
            }
        }
        let units: Vec<Unit> = ids.iter().zip(offsets).map(|(&block, offset)| Unit::of_block(block, offset, self.blocks[block.0].instructions.clone())).collect();
        self.plan_blocks(entry, &units, policy, entered)
    }

    /// Plan the window ops of `units`, the first `entry`'s, which is entered with `entered` if
    /// anything, into traces of `policy`. See Notes [Trace register allocation] and [Trace
    /// allocation].
    pub(crate) fn plan_blocks(&mut self, entry: BlockId, units: &[Unit], policy: Policy, entered: Option<&Cache>) -> Plans {
        let ids: Vec<BlockId> = units.iter().map(|unit| unit.id).collect();
        let index: HashMap<BlockId, usize, FxBuildHasher> = ids.iter().enumerate().map(|(at, &id)| (id, at)).collect();
        // The op the JIT copies for each window op, and its usable `SKIP`s; one
        // with none is called, a flush.
        let stencils = &mut self.jctx.stencils;
        let windows: Vec<Vec<Option<Rc<dyn Window>>>> = units
            .iter()
            .map(|unit| {
                unit.residuals
                    .iter()
                    .map(|res| match res {
                        Residual::ExecWindow(w) | Residual::GuardDynamic(w) => Some(stencils.effective(w)),
                        res => inline_shift(res).map(|w| stencils.effective(&w)),
                    })
                    .collect()
            })
            .collect();
        let skips: Vec<Vec<SmallVec<[usize; WINDOW]>>> = windows
            .iter()
            .map(|block| block.iter().map(|w| w.as_ref().map_or_else(SmallVec::new, |w| usable_skips(stencils, &**w))).collect())
            .collect();
        let slots_of = |placement: &Placement| {
            let mut keys = Keys::default();
            placement.iter().flatten().for_each(|&key| keys.insert(key));
            keys
        };
        // Each edge's weight between the region's blocks, how often it ran recently, and each
        // block's, the edges into it; the entry's at least what compiled it. See Note [Edge counts].
        let mut edge_weights: Vec<SmallVec<[(usize, u64); 2]>> = vec![SmallVec::new(); ids.len()];
        let mut weights = vec![0u64; ids.len()];
        for (from, &block) in ids.iter().enumerate() {
            let residuals = &units[from].residuals;
            for target in residuals[..runs_to(residuals)].iter().flat_map(jump_targets) {
                if let Some(&to) = index.get(&target) && !edge_weights[from].iter().any(|&(t, _)| t == to) {
                    let weight = self.jctx.edges.recent(block, target) as u64;
                    edge_weights[from].push((to, weight));
                    weights[to] += weight;
                }
            }
        }
        weights[0] = weights[0].max(HOT_EDGE as u64);
        // A lowered block's code, which isn't its block's residuals.
        for unit in units.iter().filter(|unit| !unit.located.is_empty()) {
            window_dump!(self.jctx, "unit {} at offset {}:", unit.id.0, unit.offset);
            for (off, res) in unit.residuals.iter().enumerate() {
                let kills = unit.kills.get(off).filter(|kills| !kills.is_empty()).map_or_else(String::new, |kills| format!(" (kills {:?})", kills.iter().collect::<Vec<_>>()));
                let located = unit.located[off].map_or_else(String::new, |Location(block, at)| format!(" @{}:{at}", block.0));
                let leaves = unit.exits.iter().filter(|(at, ..)| *at == off).map(|(_, to, stores)| format!(" leaves to {:?} storing {stores:?}", to.map(|to| to.0))).collect::<String>();
                window_dump!(self.jctx, "  {off:3} {res}{located}{kills}{leaves}");
            }
        }
        window_dump!(self.jctx, "weights {}", ids.iter().enumerate().map(|(b, id)| format!("{}={} [{}]", id.0, weights[b],
            edge_weights[b].iter().map(|&(to, weight)| format!("->{}:{weight}", ids[to].0)).collect::<Vec<_>>().join(" "))).collect::<Vec<_>>().join(", "));
        let region = Region::new(
            units
                .iter()
                .zip(&skips)
                .map(|(unit, skips)| {
                    let (block, residuals) = (&unit.id, &unit.residuals);
                    let mut events = Vec::new();
                    let mut offset = unit.offset;
                    let mut dies = None;
                    for (off, res) in residuals[..runs_to(residuals)].iter().enumerate() {
                        if let Some((_, end)) = dies.filter(|&(at, _)| at == off) {
                            events.extend(slots_from(end, offset).iter().map(Event::Write));
                        }
                        if let Some(kills) = unit.kills.get(off) {
                            events.extend(kills.iter().map(Event::Write));
                        }
                        dies = results_end(residuals, off).or(dies);
                        let at = offset;
                        offset = offset_past(res, offset);
                        match res {
                            Residual::ExecWindow(w) | Residual::GuardDynamic(w) if !skips[off].is_empty() => {
                                // Upvalues' cells may be open onto them. See Note [Window memory].
                                if let Some(cells) = w.cells() {
                                    events.extend(cell_homes(&cells, at).iter().map(Event::Read));
                                }
                                let operands = w.operands().iter().zip(w.accesses());
                                events.extend(operands.clone().filter(|(_, a)| a.reads()).map(|(&slot, _)| Event::Read(slot.wrapping_add(at))));
                                events.extend(operands.filter(|(_, a)| a.writes()).map(|(&slot, _)| Event::Write(slot + at)));
                            }
                            Residual::Emit(e) => {
                                let operands = e.operands().iter().zip(e.accesses());
                                events.extend(operands.clone().filter(|(_, a)| a.reads()).map(|(&slot, _)| Event::Read(slot.wrapping_add(at))));
                                events.extend(operands.filter(|(_, a)| a.writes()).map(|(&slot, _)| Event::Write(slot + at)));
                            }
                            res if inline_guard(res) => events.push(Event::Read(guarded_slot(res) + at)),
                            Residual::Inline { a, .. } if !skips[off].is_empty() => {
                                events.push(Event::Read(*a as usize + at));
                                events.extend(inline_kills(res, at).iter().map(Event::Write));
                            }
                            res if keeps_frame(res) => {}
                            // The base moved, the window kept. See Note [Inlined frames].
                            Residual::Enter(_) | Residual::Leave(_) => {}
                            // Reads its field through the witness, no slot.
                            Residual::GuardWitness { .. } => {}
                            Residual::Jump(_) | Residual::PatchableJump(_) | Residual::Select(_) | Residual::Branch { .. } => {
                                for target in jump_targets(res) {
                                    events.push(match index.get(&target) {
                                        Some(&i) => Event::Edge(i),
                                        // A block with code, entered with its window, or a cold
                                        // edge's exit, which stores the window. See Note [Region
                                        // selection].
                                        None => {
                                            let mut reads = self.jctx.blocks.get(&target).map_or_else(Keys::default, |block| slots_of(&block.window.regs()));
                                            reads.union(&unit.leaving_reads(off, Some(target)));
                                            Event::Exit(reads)
                                        }
                                    });
                                }
                            }
                            // An exit to the interpreter, which reads the stack.
                            Residual::Thunk(_) | Residual::Tripped(_) => events.extend(unit.leaving_reads(off, None).iter().map(Event::Read)),
                            _ => events.push(Event::Flush),
                        }
                    }
                    TraceBlock {
                        events,
                        weight: weights[index[block]],
                        weights: edge_weights[index[block]].clone(),
                        id: block.0,
                        pc: self.blocks[block.0].pc,
                        // A block whose countdown hasn't moved never ran. Every
                        // block starts hot with `immediate_jit`, so none counts.
                        ran: cfg!(feature = "immediate_jit") || self.blocks[block.0].jit_info.hotness.get() < INITIAL_HOTNESS,
                    }
                })
                .collect(),
        );
        let live_in = region.liveness();
        let loops = region.loops();
        self.jctx.region_headers = region.loop_headers().map(|header| ids[header]).collect();
        let traces = region.traces(policy);
        window_dump!(self.jctx, "traces {}", traces.iter().map(|trace| trace.iter().map(|&b| ids[b].0.to_string()).collect::<Vec<_>>().join(" ")).collect::<Vec<_>>().join(" | "));
        for (b, live) in live_in.iter().enumerate() {
            window_dump!(self.jctx, "live into block {}: {:?}", ids[b].0, live.iter().collect::<Vec<_>>());
        }
        // The window each trace's head starts from, and the block it comes
        // from: the region's entry, the window of the thunk linked into it,
        // from outside the region; another head, the window the heaviest edge
        // into it from a trace planned earlier leaves. See Note [Trace
        // allocation].
        let mut hints: HashMap<BlockId, (u64, Cache, Option<usize>), FxBuildHasher> = HashMap::default();
        if let Some(window) = entered {
            hints.insert(entry, (u64::MAX, window.clone(), None));
        }
        let mut plans = Plans::default();
        for trace in &traces {
            let head = ids[trace[0]];
            let (hint, from) = hints.get(&head).map(|(_, window, from)| (window.clone(), *from)).unwrap_or_default();
            window_dump!(self.jctx, "trace from block {} starts from {}", head.0, hint);
            let (planned, exits) = self.plan_trace(trace, &ids, units, &windows, &skips, &index, &live_in, &loops, &plans, &hint, from);
            for (from, target, window) in exits {
                let weight = self.jctx.edges.recent(from, target) as u64;
                if hints.get(&target).is_none_or(|&(heaviest, ..)| weight > heaviest) {
                    hints.insert(target, (weight, window, Some(index[&from])));
                }
            }
            plans.extend(planned);
        }
        plans
    }

    /// Plan one trace's window ops from `hint`, the window of an edge from the
    /// region's block `from` or from outside it (see Note [Trace allocation]):
    /// its blocks' residuals as steps, each block continuing into the next,
    /// the last into its hottest target unless it jumps back into the trace.
    /// Returns its blocks' plans and, per edge leaving the trace, its source,
    /// its target and the window it leaves.
    fn plan_trace(
        &self,
        trace: &[usize],
        ids: &[BlockId],
        units: &[Unit],
        windows: &[Vec<Option<Rc<dyn Window>>>],
        skips: &[Vec<SmallVec<[usize; WINDOW]>>],
        index: &HashMap<BlockId, usize, FxBuildHasher>,
        live_in: &[Keys],
        loops: &Loops,
        plans: &Plans,
        hint: &Cache,
        from: Option<usize>,
    ) -> (Vec<(BlockId, BlockPlan)>, Vec<(BlockId, BlockId, Cache)>) {
        let slots_of = |placement: &Placement| {
            let mut keys = Keys::default();
            placement.iter().flatten().for_each(|&key| keys.insert(key));
            keys
        };
        // What a block the trace leaves into reads first: its entry window's
        // slots, or those live into it; none for a side exit that never ran.
        let reads = |from: BlockId, target: BlockId, hot: bool| -> Keys {
            match (index.get(&target), self.jctx.blocks.get(&target)) {
                (None, Some(done)) => slots_of(&done.window.regs()),
                _ if !hot && !cfg!(feature = "immediate_jit") && self.jctx.edges.recent(from, target) == 0 => Keys::default(),
                (Some(&at), _) => plans.get(&target).map_or_else(|| live_in[at].clone(), |plan| slots_of(&plan.entry.unpack())),
                // A cold edge's exit stores the window. See Note [Region selection].
                (None, None) => Keys::default(),
            }
        };
        let position = |target: BlockId| trace.iter().position(|&t| ids[t] == target);
        let mut steps = Vec::new();
        let mut starts = Vec::new();
        let mut step_of = Vec::new();
        let mut leaving = Vec::new();
        // The step at which the block before leaves into this one, code following its jump.
        let mut entered_at = None;
        for (pos, &b) in trace.iter().enumerate() {
            let unit = &units[b];
            let residuals = &unit.residuals;
            let next = trace.get(pos + 1).map(|&n| ids[n]);
            // The jump the trace goes on to `next` through: the block's last to it.
            let ran = &residuals[..runs_to(residuals)];
            let flow = next.and_then(|next| ran.iter().rposition(|res| jump_targets(res).contains(&next)));
            let targets = || ran.iter().flat_map(jump_targets);
            let back = targets().any(|target| position(target).is_some_and(|at| at <= pos));
            let continues = if next.is_none() && !back {
                targets().min_by_key(|target| (std::cmp::Reverse(self.jctx.edges.recent(ids[b], *target)), target.0))
            } else {
                None
            };
            // Whether the edge into the block enters more frequent code.
            let rise = loops.entered(if pos == 0 { from } else { Some(trace[pos - 1]) }, b);
            starts.push(steps.len());
            steps.push(Step::Start {
                rise: rise.map(|(mut reads, writes)| {
                    reads.intersect(&live_in[b]);
                    Rise { reads, writes }
                }),
                // Lowered code may have a slot's store sunk to the exits, so its context's equal slots
                // needn't hold one value there.
                equal: if unit.live.is_some() { Equal::default() } else { self.equal_slots(ids[b], unit.offset) },
                live: unit.live.clone().unwrap_or_else(|| live_in[b].clone()),
                entered: entered_at.take(),
            });
            let mut of = vec![None; residuals.len()];
            let mut offset = unit.offset;
            let mut dies = None;
            for (off, res) in residuals[..runs_to(residuals)].iter().enumerate() {
                if let Some((_, end)) = dies.filter(|&(at, _)| at == off) {
                    steps.push(Step::Kill(slots_from(end, offset).into()));
                }
                // Past the jump the trace goes on through, they die on the block's other path.
                if let Some(kills) = unit.kills.get(off).filter(|kills| !kills.is_empty()) {
                    steps.push(if flow.is_some_and(|flow| off > flow) { Step::Forget(kills.clone()) } else { Step::Kill(kills.clone()) });
                }
                dies = results_end(residuals, off).or(dies);
                let at = offset;
                offset = offset_past(res, offset);
                match res {
                    Residual::ExecWindow(_) | Residual::GuardDynamic(_) if !skips[b][off].is_empty() => {
                        let w = windows[b][off].as_ref().expect("a window op");
                        // See Note [Window memory].
                        if let Some(cells) = w.cells() {
                            steps.push(Step::Store(cell_homes(&cells, at).into()));
                        }
                        of[off] = Some(steps.len());
                        steps.push(Step::Op(Framed::new(&**w, at), skips[b][off].clone()));
                        if let Some(cells) = w.cells().filter(|cells| cells.access == Access::Write) {
                            steps.push(Step::Kill(cell_homes(&cells, at).into()));
                        }
                    }
                    Residual::Emit(e) => {
                        of[off] = Some(steps.len());
                        steps.push(Step::Op(Framed::emitted(&**e, at), SmallVec::new()));
                    }
                    res if inline_guard(res) => steps.push(Step::Read(guarded_slot(res) + at)),
                    Residual::Inline { .. } if !skips[b][off].is_empty() => {
                        of[off] = Some(steps.len());
                        steps.push(Step::Op(Framed::new(&**windows[b][off].as_ref().expect("a window op"), at), skips[b][off].clone()));
                        steps.push(Step::Kill(inline_kills(res, at).into()));
                    }
                    res if keeps_frame(res) => {}
                    Residual::Enter(_) | Residual::Leave(_) => {}
                    Residual::GuardWitness { .. } => {}
                    Residual::Jump(_) | Residual::PatchableJump(_) | Residual::Select(_) | Residual::Branch { .. } => {
                        for target in jump_targets(res) {
                            if Some(off) == flow && Some(target) == next {
                                entered_at = Some(steps.len());
                                continue;
                            }
                            match position(target).filter(|&at| at <= pos) {
                                Some(at) => steps.push(Step::Back(starts[at])),
                                None => {
                                    let hot = Some(target) == continues;
                                    leaving.push((steps.len(), ids[b], target));
                                    let mut reads = reads(ids[b], target, hot);
                                    reads.union(&unit.leaving_reads(off, Some(target)));
                                    steps.push(Step::Exit { hot, reads });
                                }
                            }
                        }
                    }
                    Residual::Thunk(_) | Residual::Tripped(_) => {
                        let reads = unit.leaving_reads(off, None);
                        if !reads.is_empty() {
                            steps.push(Step::Exit { hot: false, reads });
                        }
                        steps.push(Step::Leave);
                    }
                    _ => steps.push(Step::Flush),
                }
            }
            step_of.push(of);
        }
        // The trace's steps' blocks and residuals, for the planner's trace events.
        #[cfg(feature = "tracing")]
        let traced = {
            static TRACES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            let id = TRACES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let line = self.jctx.traced_line;
            for (pos, &b) in trace.iter().enumerate() {
                let (block, pc) = (ids[b].0, self.blocks[ids[b].0].pc);
                let ops = step_of[pos].iter().enumerate().filter_map(|(off, step)| Some((off, (*step)?)));
                for (off, step) in std::iter::once((usize::MAX, starts[pos])).chain(ops) {
                    crate::tracing::instant("alloc", "step", &[
                        ("trace", id.into()),
                        ("step", step.into()),
                        ("line", line.into()),
                        ("block", block.into()),
                        ("pc", pc.into()),
                        ("off", off.into()),
                    ]);
                }
            }
            id
        };
        #[cfg(not(feature = "tracing"))]
        let traced = 0;
        let plan = plan_trace(&steps, ALLOCATED, hint, traced);
        let exits = leaving.into_iter().filter_map(|(step, from, target)| Some((from, target, plan.exits[step].clone()?))).collect();
        let placed = |of: &[Option<usize>]| of.iter().map(|step| step.map(|step| (plan.skips[step] as u8, Packed::pack(&plan.windows[step])))).collect();
        let planned = trace
            .iter()
            .enumerate()
            .map(|(pos, &b)| {
                let start = starts[pos];
                let Step::Start { rise, equal, .. } = &steps[start] else { unreachable!("a block's first step is its start") };
                let rises = !plan.trivial && rise.is_some();
                (ids[b], BlockPlan { entry: Packed::pack(&plan.windows[start]), unboxed: plan.unboxed[start].clone(), dirty: plan.dirty[start].clone(), rises, equal: equal.clone(), placed: placed(&step_of[pos]), live: units[b].live.clone().unwrap_or_else(|| live_in[b].clone()) })
            })
            .collect();
        (planned, exits)
    }

    /// The class of each window slot's value in block `id`'s context, its frame at `offset`: none
    /// for a block that isn't a version. See Note [Window allocation].
    fn equal_slots(&self, id: BlockId, offset: usize) -> Equal {
        let Some(ctx) = &self.blocks[id.0].context else { return Equal::default() };
        (0..offset + ctx.types.len()).map(|slot| slot.checked_sub(offset).and_then(|slot| ctx.values.slot_class(slot as u16))).collect()
    }

    /// JIT compile one block, returning the JIT code offset and optionally the next block to
    /// compile.
    pub fn jit_block(&mut self, id: BlockId, depth: usize, offset: usize, ops: &mut Assembler, pool: &mut Pool, owner: &mut Owner, plans: &Plans) -> (AssemblyOffset, Option<BlockId>) {
        let mut site = BlockSite::new(id, &self.blocks[id.0].instructions, plans, ops);
        self.jit_code(&mut site, depth, offset, ops, pool, owner)
    }

    /// The code for the residuals `site` gives, in its frame at `depth` and `offset`: where it
    /// starts, and the block it suggests compiling next. See `Site`.
    pub(crate) fn jit_code(&mut self, site: &mut impl Site, depth: usize, offset: usize, ops: &mut Assembler, pool: &mut Pool, owner: &mut Owner) -> (AssemblyOffset, Option<BlockId>) {
        let id = site.block();
        // How many inlined calls deep the code being emitted is, its frame's offset
        // (`offset_past`), and each depth's exit. See Note [Inlined calls].
        let depth = core::cell::Cell::new(depth);
        let offset = core::cell::Cell::new(offset);
        let exits = pool.exits.clone();
        pool.deepest = pool.deepest.max(depth.get());
        // The address `JitHelper::dynamic_call` gets: this code only runs while
        // `self`, which owns it, is alive and in place.
        let spec = &*self as *const Self as i64;
        // We try to bias the default exit as the next block to compile. This is only a suggestion,
        // and doesn't affect correctness; `GUARD; JMP failure; RET;` for example may say that
        // `failure` is the "next block" despite not quite being correct.
        let mut successor = None;
        // Where the op just copied has the exit it doesn't fall through to go,
        // whether its copy is aligned, and which it falls through to, for the
        // `Select` or `Branch` after it to lay its ways: that residual then tests
        // no `select`. See Note [Window exits].
        let mut fused: Option<(DynamicLabel, bool, usize)> = None;
        let entry = ops.offset();
        let x = self.jctx.memory.get_mut().as_ptr();
        let block = &self.blocks[id.0];
        let mut alloc = WindowAlloc::entering(site.entry(&self.jctx));
        window_dump!(self.jctx, "block {} hotness {} pc {} entered with {}", id.0, block.jit_info.hotness.get(), block.pc, alloc.cache());
        jit_note!(self.jctx, ops, "block {} (pc {}, function {}, hotness {}{}) entered with {}", id.0, block.pc, self.jctx.functions.get(&id).map_or("?", String::as_str), block.jit_info.hotness.get(),
            if block.promoted.is_empty() { String::new() } else {
                format!(", promoted {}", block.promoted.iter().map(|(pc, value)| format!("pc {pc} = {value}")).collect::<Vec<_>>().join(", "))
            }, alloc.cache());
        // See `BLOCK_COUNTS`.
        #[cfg(feature = "block_counts")]
        {
            let counter = &BLOCK_COUNTS[0][id.0] as *const _ as i64;
            dynasm!(ops
                ; .arch x64
                ; push rax
                ; mov rax, QWORD counter
                ; add QWORD [rax], 1
                ; pop rax
            );
        }

        let emit_bailout = |ops: &mut Assembler, id: BlockId, off: usize| {
            if off == 0 {
                // If we're trying to bailout from the first instruction, we
                // need to record it as a JIT exit so that we don't try to call
                // this same function again immediately in a loop.
                dynasm!(ops
                    ; .arch x64
                    ; mov WORD r12 => RunState.current_off, (off as i16)
                    ; mov rax, QWORD (((-1i32 as u64) << 32 | (id.0 as u64)) as i64)
                    ; mov BYTE r12 => RunState.trap, 1
                    ; jmp =>exits[depth.get()]
                );
            } else {
                // Fallback to interpreter for other residuals
                dynasm!(ops
                    ; .arch x64
                    ; mov rax, QWORD (Location(BlockId(id.0), off).pack().bits() as i64)
                    ; mov BYTE r12 => RunState.trap, 1
                    ; jmp =>exits[depth.get()]
                );
            }
        };

        // Charge `cost` residuals of gas at residual `off`, exiting if it runs out
        // (after `stores`, which bring the stack up to date with the window).
        #[cfg(feature = "gas")]
        let emit_gas_check = |ops: &mut Assembler, id: BlockId, off: usize, cost: usize, stores: &[Emit]| {
            dynasm!(ops
                ; sub QWORD r12 => RunState.gas, cost as i32
                ; mov WORD r12 => RunState.current_off, (off as i16)
                ; ja >have_gas
            );
            for &emit in stores {
                emit_window_move(ops, emit, offset.get());
            }
            dynasm!(ops
                ; mov QWORD r12 => RunState.gas_base_ptr, r13
                ; mov rax, QWORD (((-1i32 as u64) << 32 | (id.0 as u64)) as i64)
                ; mov BYTE r12 => RunState.trap, 1
                ; jmp =>exits[depth.get()]
                ; have_gas:
            );
        };

        // The window carries values across window residuals, the inline type
        // guards between them, and jumps to other blocks (see Note [Window
        // allocation]). A thunk stores the dirty registers before it exits; any
        // other residual flushes the window after its label, since a guard's
        // success edge may jump there with the window live. A guard's failure
        // edge is an ordinary fall through (docs/jit-register-cache.md, "Flush
        // points"). Every edge into a label carries the same window: a jump or
        // thunk leaves the window as it was, for the guard success edge that
        // reaches the residual after it, and a window residual following another
        // gets no label, so a jump to one fails to assemble. A `GuardDynamic` is a
        // window residual whose op is the guard's test.
        // A call to whatever slot `a` holds, through `JitHelper::dynamic_call`: a
        // native has run, a Lua function's JIT entry is called with its frame
        // pushed, and anything else bails out for the interpreter to call.
        // `helper` is `dynamic_call`, or `lua_call` for a `LuaCall`, which takes the call's
        // version if it has code by then. A native's results are in place, so it
        // continues past the `Arrive` after the call (Note [Returns]).
        // `natives`: whether the callee may be a native, after which the code skips the call's
        // `Arrive` (a `LuaCall`'s is a Lua function's, which returns to the residual after it).
        let emit_dynamic_call = |ops: &mut Assembler, here: &Here, a: u16, b: u16, c: u16, helper: usize, natives: bool| {
            let (id, off) = (here.id, here.off);
            let ret = Location(BlockId(id.0), off + 1).pack().bits() as u64;
            dynasm!(ops
                ; .arch x64
                ; mov rdi, QWORD spec
                ; mov rsi, r12 // state
                ; mov rdx, QWORD (ret as i64)
                ; mov ecx, a as i32
                ; mov r8d, b as i32
                ; mov r9d, c as i32
                ; call extern (helper)
            );
            if natives {
                assert!(matches!(here.next, Some(Residual::Arrive { .. })), "a call not followed by its `Arrive`");
                let past_arrive = here.pass();
                dynasm!(ops
                    ; .arch x64
                    // A native's error exits as an exec's trap does. See Note [Errors].
                    ; cmp BYTE r12 => RunState.trap, 0
                    ; jz >no_trap
                    ; mov rax, QWORD (((-1i32 as u64) << 32 | (id.0 as u64)) as i64)
                    ; jmp =>exits[depth.get()]
                    ; no_trap:
                    ; cmp rax, 1
                    // One, we just fully called a native function and we need to skip the Arrive
                    // operation immediately after this.
                    ; je =>past_arrive
                );
            }
            dynasm!(ops
                ; .arch x64
                ; test rax, rax
                // Zero, so need to bailout so the interpreter can do the call instead.
                ; jz >bail
                // Function pointer to more JIT code, and the helper pushed a frame for us.
                // Do the call.
                ; mov r10, rax
                // The callee's base: vals.stack_ptr + base * sizeof(LBoxed)
                ; lea rcx, r12 => RunState.vals
                ; mov rax, QWORD rcx => ValueStack<'src, 'intern>.stack_ptr
                ; mov rcx, QWORD r12 => RunState.base
                ; lea r13, [rax + rcx * 8]
                ; call r10
                ; mov r13, QWORD [rsp - 0]
                ; cmp BYTE r12 => RunState.trap, 0
                ; jnz =>exits[depth.get()]
                ; jmp >done
                ; bail:
            );
            emit_bailout(ops, id, off);
            dynasm!(ops
                ; .arch x64
                ; done:
            );
        };
        while let Some(here) = site.next(ops) {
            let (id, off, res) = (here.id, here.off, &here.res);
            if let Some(end) = here.dies {
                alloc.forget(&slots_from(end, offset.get()));
            }
            if let Some(kills) = &here.kills {
                alloc.forget(kills);
            }
            alloc.set_dying(here.ending.clone().unwrap_or_default());
            if let Some(live) = &here.live {
                let lost: Vec<usize> = live.iter().filter(|&key| !alloc.cache().has_value(key)).collect();
                assert!(lost.is_empty(), "SSA values {lost:?} live before residual {off} of block {} lost from the window {}", site.block().0, alloc.cache());
            }
            debug!("JIT operation {res:?}");
            window_dump!(self.jctx, "  {off:3} {res}");
            jit_note!(self.jctx, ops, "  {off:3} {res}");
            // An inlined call shifting to its callee's frame by a window op is laid out as the op,
            // the caller's frame kept before it. See Note [Inlined calls].
            let shifted = inline_shift(res).map(Residual::ExecWindow);
            if here.in_run {
                // Inside a run of window residuals, charged for with its first.
            } else {
                let label = here.label;
                dynasm!(ops
                    ; => label
                );
                if !keeps_window(res) && !alloc.is_empty() {
                    let stores = alloc.flush();
                    let counted = window_count!(self.jctx, ops, stores);
                    window_dump!(self.jctx, "      flush: {}{counted}", emits_line(&stores));
                    for emit in stores {
                        emit_window_move(ops, emit, offset.get());
                    }
                }
                // Not between an op and the `Branch` or `Select` taking its exit, which JIT code
                // takes by where it goes, not by `select`, which the interpreter would read.
                #[cfg(feature = "gas")]
                if here.resumes && !matches!(res, Residual::Branch { .. } | Residual::Select(_)) {
                    emit_gas_check(ops, id, off, here.run, &alloc.stores());
                }
            }
            let call = res;
            if shifted.is_some() {
                let &Residual::Inline { continuation, .. } = call else { unreachable!() };
                jit_note!(self.jctx, ops, "        keep the caller's frame");
                dynasm!(ops
                    ; .arch x64
                    ; push QWORD r12 => RunState.clos
                    ; push QWORD r12 => RunState.base
                    ; push QWORD r12 => RunState.witness_base
                    ; push QWORD r12 => RunState.witness_top
                    ; mov rax, QWORD continuation as i64
                    ; push rax
                    ; sub rsp, 8
                );
            }
            let res = shifted.as_ref().unwrap_or(res);
            loop { match res {
                res if inline_guard(res) => {
                    // A check of the value in `STACK[idx]`: in the window register caching
                    // it, or else loaded from its stack home. A *match* jumps to the
                    // success continuation at `off + 2`, a *mismatch* falls through to the
                    // failure edge at `off + 1`, both with the window live. `v` holds the
                    // value: its window register, or else r10.
                    let idx = &guarded_slot(res);
                    let v = match alloc.register_of(*idx + offset.get()) {
                        // Unboxed, boxed into r10 for the test, the window as it was.
                        Some(reg) if alloc.cache().loc(reg).unboxed => {
                            window_dump!(self.jctx, "      tests r10 <- x{reg} boxed");
                            dynasm!(ops
                                ; .arch x64
                                ; vmovq r10, Rx(xmm(reg))
                                ; sub r10, r14
                            );
                            10 // r10
                        }
                        Some(reg) => {
                            window_dump!(self.jctx, "      tests w{reg}");
                            WINDOW_REGS[reg]
                        }
                        None => {
                            // Counted as the load it is, into r10.
                            let counted = window_count!(self.jctx, ops, [()]);
                            window_dump!(self.jctx, "      tests r10 <- [{idx}]{counted}");
                            let key = *idx + offset.get();
                            match alloc.cache().home(key) {
                                crate::window_alloc::Home::Slot(slot) => dynasm!(ops
                                    ; .arch x64
                                    ; mov r10, QWORD [r13 + home(slot, offset.get())]
                                ),
                                crate::window_alloc::Home::Spill(spill) => dynasm!(ops
                                    ; .arch x64
                                    ; mov r10, QWORD [rbp + spill_disp(spill)]
                                ),
                            }
                            10 // r10
                        }
                    };
                    match res {
                        Residual::Guard { expected, .. } => emit_type_test(ops, v, *expected, false, here.pass()),
                        Residual::NumericGuard { expected, .. } => emit_type_test(ops, v, *expected, true, here.pass()),
                        // The value is a raw `Gc` (GcInner base) of the `LClosure` (`GcInner.val`,
                        // valid since TCell is transparent), whose `prototype` is the identity.
                        Residual::LuaGuard { ptr, .. } => {
                            let prototype = (core::mem::offset_of!(GcInner<TLCell<TlcOwner, LClosure<'src, 'intern>>>, val)
                                + core::mem::offset_of!(LClosure<'src, 'intern>, prototype)) as i32;
                            dynasm!(ops
                                ; .arch x64
                                ; mov rax, QWORD (*ptr as i64)
                                ; cmp rax, QWORD [Rq(v) + prototype]
                                ; jz =>here.pass()
                            );
                        }
                        // The value is a raw (leaked) `NClosureCell` pointer, whose `native` fn
                        // pointer is the identity.
                        Residual::NativeGuard { ptr, .. } => {
                            let native = core::mem::offset_of!(NClosureCell, native) as i32;
                            dynasm!(ops
                                ; .arch x64
                                ; mov rax, QWORD (*ptr as i64)
                                ; cmp rax, QWORD [Rq(v) + native]
                                ; jz =>here.pass()
                            );
                        }
                        res => unreachable!("not an inline guard: {res}"),
                    }
                },
                Residual::GuardWitness { href, expected } => {
                    // A `Guard` of hash key `href`'s field: its value, through the
                    // frame's witness of it (Note [Hash witnesses]), into r10,
                    // then the same test, with the window live.
                    window_dump!(self.jctx, "      tests r10 <- witness {}", href.0);
                    let witnesses = (core::mem::offset_of!(RunState<'static, 'static>, hash_witnesses) + Witnesses::DATA) as i32;
                    let base = core::mem::offset_of!(RunState<'static, 'static>, witness_base) as i32;
                    let size = core::mem::size_of::<HashWitness>() as i32;
                    let value = (href.0 as i32) * size + core::mem::offset_of!(HashWitness, value) as i32;
                    dynasm!(ops
                        ; .arch x64
                        ; mov r10, QWORD [r12 + witnesses]
                        ; imul rax, QWORD [r12 + base], size
                        ; mov r10, QWORD [r10 + rax + value]
                        ; mov r10, QWORD [r10]
                    );
                    emit_type_test(ops, 10, *expected, false, here.pass());
                },
                Residual::Guard { idx, expected, .. } => {
                    // A type with no inline test: ask `check_guard`. The window was
                    // flushed, since the call clobbers it.
                    let expected_u8 = *expected as u8;
                    dynasm!(ops
                        ; .arch x64
                        ; mov rdi, r12 // state
                        ; mov rsi, WORD (*idx as i32) // idx
                        ; mov rdx, WORD (expected_u8 as i32) // expected
                        ; call extern (JitHelper::check_guard as *const () as usize)
                        ; test al, 1 // a returned bool is bit 0: the rest of al may not be zero
                        ; jnz =>here.pass()
                        // Fail: fallthrough to next (off + 1)
                    );
                },
                Residual::EpochCheck { tab, href, place } => {
                    let href_u8 = href.0;
                    dynasm!(ops
                        ; .arch x64
                        ; mov rdi, r12 // state
                        ; mov rsi, QWORD (*tab as i64)
                        ; mov rdx, WORD (href_u8 as i32)
                        ; mov rcx, WORD (place.bits() as i32)
                        ; call extern (JitHelper::check_epoch as *const () as usize)
                        ; test al, 1 // a returned bool is bit 0: the rest of al may not be zero
                        ; jnz =>here.pass()
                        // Fail: fallthrough to next (off + 1)
                    );
                },
                Residual::HashGuard { tab, href, key, expected } => {
                    let href_u8 = href.0;
                    let expected_u8 = *expected as u8;
                    dynasm!(ops
                        ; .arch x64
                        ; mov rdi, r12 // state
                        ; mov rsi, QWORD (*tab as i64)
                        ; mov rdx, WORD (href_u8 as i32)
                        ; mov rcx, WORD (expected_u8 as i32)
                        ; mov r8, QWORD (*key as i64)
                        ; call extern (JitHelper::check_hash_guard as *const () as usize)
                        ; test al, 1 // a returned bool is bit 0: the rest of al may not be zero
                        ; jnz =>here.pass()
                        // Fail: fallthrough to next (off + 1)
                    );
                },
                Residual::Exec(f) => {
                    let (this_obj, this_vtable, this_call) = get_ptr_from_closure(f.body.as_ref());
                    debug!("JIT memory @ {:?}, operation @ {:#x}, desired {:?}", x, this_call, &mut JitHelper::check_guard as &mut _ as *mut _ as *mut core::ffi::c_void);
                    dynasm!(ops
                        ; .arch x64
                        ; mov rsi, QWORD FORGED_OWNER // owner
                        ; mov rdx, r12 // state
                        ; mov rdi, QWORD (this_obj as i64)
                        ; mov rax, QWORD (this_vtable as i64)
                        // Lua wants to see PC+1, and also we want to resume to PC+1 if we trap.
                        ; mov WORD r12 => RunState.current_off, ((off + 1) as i16)
                        ; call extern (this_call)
                        //// Check for trap
                        ; mov al, BYTE r12 => RunState.trap
                        ; test al, al
                        ; jz >no_trap
                        //// Trap 4 so specializer can handle it
                        ; mov rax, QWORD (((-1i32 as u64) << 32 | (id.0 as u64)) as i64)
                        ; jmp =>exits[depth.get()]
                        ; no_trap:
                    );
                },
                Residual::LuaCall { entry, a, b, c, stack, vararg, callee, .. } => {
                    // The callee's version's code, if the call has found the version
                    // and it has some; a version with none yet is linked when it has
                    // some (Note [Call linking]); else the call goes as one to a
                    // function the JIT doesn't know. See Note [Call sites].
                    // `PushFrame` pushes the frame of a function that isn't vararg
                    // only: a call of a vararg one goes as one to a function the JIT
                    // doesn't know. See Note [Vararg frames].
                    let version = match entry {
                        CallEntry::Block(block) if !*vararg => Some(*block),
                        _ => None,
                    };
                    let code = version.and_then(|block| self.blocks[block.0].jit_info.entry);
                    match version {
                        None => emit_dynamic_call(ops, &here, *a, *b, *c, JitHelper::lua_call as *const () as usize, false),
                        Some(version) => {
                            let site = ops.offset().0;
                            if code.is_none() {
                                dynasm!(ops
                                    ; .arch x64
                                    ; jmp >lua_call
                                );
                            }
                            // The frame, pushed by `PushFrame` returning here, with what its
                            // entry would hold kept on the native stack: put back when it
                            // returns, or written as its entry if it bails out. See Note
                            // [Frame ops].
                            // The callee's frame past a fixed count of arguments is
                            // nilled here, a store a slot, but for a big one, which
                            // `PushFrame` nils, as it does past a count up to the top.
                            let packed_ret = Location(BlockId(id.0), off + 1).pack();
                            let hold = crate::specialize::Count::hold;
                            let (held_a, held_b) = (hold(*a), hold(*b));
                            let nils = (*b != 0).then(|| (*b as usize - 1)..*stack as usize).filter(|nils| nils.len() <= INLINE_NILS);
                            // The callee's frame size, which the copy holds in an entry of its own
                            // that the JIT patches as the size grows; with no copy, the op reads it.
                            // See Note [Inlined calls].
                            let push = |frame: u64| match nils {
                                Some(_) => frame_op!(PushFrame [false,] (held_a, held_b, frame); *a, *b),
                                None => frame_op!(PushFrame [true,] (held_a, held_b, frame); *a, *b),
                            };
                            let mut push = push(unsafe { (**callee).frame_size.get() } as u64);
                            if self.jctx.stencils.body(&*push, 0, 0).is_err() {
                                push = match nils {
                                    Some(_) => frame_op!(PushFrame [false,] (held_a, held_b, 0u64); *a, *b),
                                    None => frame_op!(PushFrame [true,] (held_a, held_b, 0u64); *a, *b),
                                };
                            }
                            jit_note!(self.jctx, ops, "        keep the caller's frame");
                            dynasm!(ops
                                ; .arch x64
                                ; push QWORD r12 => RunState.clos
                                ; push QWORD r12 => RunState.base
                                ; push QWORD r12 => RunState.witness_base
                                ; push QWORD r12 => RunState.witness_top
                            );
                            jit_note!(self.jctx, ops, "        PushFrame");
                            if let Some(entry) = emit_frame_op_owning(ops, &mut self.jctx.stencils, pool, &push, Some(2)) {
                                self.jctx.region_frames.push((*callee as usize, entry));
                            }
                            self.jctx.frame_ops.push(push);
                            jit_note!(self.jctx, ops, "        enter the callee");
                            dynasm!(ops
                                ; .arch x64
                                // Reload r13 = callee base ptr = vals.stack_ptr + base*sizeof(LBoxed)
                                ; lea rcx, r12 => RunState.vals
                                ; mov rax, QWORD rcx => ValueStack<'src, 'intern>.stack_ptr
                                ; mov rcx, QWORD r12 => RunState.base
                                ; lea r13, [rax + rcx * 8]
                            );
                            // Nil in rax once, free past the callee's base: each store of it, of
                            // a slot near the base, is 4 bytes.
                            let nils = nils.unwrap_or_default();
                            if !nils.is_empty() {
                                let nil = i32::try_from(LBoxed::NIL.bits()).expect("nil is a sign-extended imm32");
                                dynasm!(ops ; .arch x64 ; mov eax, nil);
                            }
                            for slot in nils {
                                match i8::try_from(slot * 8) {
                                    Ok(disp) => dynasm!(ops ; .arch x64 ; mov QWORD [BYTE r13 + disp], rax),
                                    Err(_) => dynasm!(ops ; .arch x64 ; mov QWORD [DWORD r13 + (slot * 8) as i32], rax),
                                }
                            }
                            // state is already in r12
                            match code {
                                Some(code) => dynasm!(ops
                                    ; .arch x64
                                    ; call extern (code as usize)
                                ),
                                None => {
                                    // A placeholder target, linked to the version's code.
                                    self.jctx.region_calls.push((version, site, ops.offset().0));
                                    dynasm!(ops
                                        ; .arch x64
                                        ; call >lua_call
                                    );
                                },
                            }
                            jit_note!(self.jctx, ops, "        put back the caller's frame, or unwind");
                            dynasm!(ops
                                ; .arch x64
                                // A bailout in the callee: its frame's entry is written from
                                // what was kept, and the bailout goes on to this code's caller.
                                ; cmp BYTE r12 => RunState.trap, 0
                                ; jz >call_returned
                                ; mov rdi, r12
                                ; mov rsi, rsp
                                ; mov rdx, QWORD (packed_ret.bits() as i64)
                                ; mov rcx, rax
                                ; call extern (JitHelper::unwind_frame as *const () as usize)
                                ; add rsp, 32
                                ; jmp =>exits[depth.get()]
                                ; call_returned:
                                ; pop QWORD r12 => RunState.witness_top
                                ; pop QWORD r12 => RunState.witness_base
                                ; pop QWORD r12 => RunState.base
                                ; pop QWORD r12 => RunState.clos
                                ; mov r13, QWORD [rsp - 0]
                            );
                            if code.is_none() {
                                dynasm!(ops
                                    ; .arch x64
                                    ; jmp >lua_call_done
                                    ; lua_call:
                                );
                                emit_dynamic_call(ops, &here, *a, *b, *c, JitHelper::lua_call as *const () as usize, false);
                                dynasm!(ops
                                    ; .arch x64
                                    ; lua_call_done:
                                );
                            }
                        },
                    }
                },
                Residual::TailCall { entry: CallEntry::Block(version), a, b, closes, vararg, effects, callee_effects } => {
                    // The frame, replaced by `TailFrame`; then this code's own native
                    // frame is left, as the region's epilogue leaves it, and the callee's
                    // version's code entered with a jump, so its return is to what called
                    // this code. See Note [Tail calls].
                    let hold = |count: u16| crate::specialize::Count::hold(count) as u64;
                    let (ab, effects, callee) = (hold(*a) | hold(*b) << 16, *effects as u64, *callee_effects as u64);
                    // The callee's version is known, and so whether it is vararg.
                    let callee_vararg = unsafe { (*(self.blocks[version.0].proto as crate::vm::LProto<'src, 'intern>)).is_vararg } != 0;
                    let tail = match (*closes, *vararg, callee_vararg) {
                        (false, false, false) => frame_op!(TailFrame [false, false, false,] (ab, effects, callee); *a, *b),
                        (false, false, true) => frame_op!(TailFrame [false, false, true,] (ab, effects, callee); *a, *b),
                        (false, true, false) => frame_op!(TailFrame [false, true, false,] (ab, effects, callee); *a, *b),
                        (false, true, true) => frame_op!(TailFrame [false, true, true,] (ab, effects, callee); *a, *b),
                        (true, false, false) => frame_op!(TailFrame [true, false, false,] (ab, effects, callee); *a, *b),
                        (true, false, true) => frame_op!(TailFrame [true, false, true,] (ab, effects, callee); *a, *b),
                        (true, true, false) => frame_op!(TailFrame [true, true, false,] (ab, effects, callee); *a, *b),
                        (true, true, true) => frame_op!(TailFrame [true, true, true,] (ab, effects, callee); *a, *b),
                    };
                    jit_note!(self.jctx, ops, "        TailFrame");
                    emit_frame_op(ops, &mut self.jctx.stencils, pool, &tail);
                    self.jctx.frame_ops.push(tail);
                    jit_note!(self.jctx, ops, "        leave this code's frame, and enter the callee");
                    dynasm!(ops
                        ; .arch x64
                        ; pop r13
                        ; add rsp, (FRAME_WORDS * 8) as i32
                        ; pop rbx
                        ; pop rbp
                        // The callee's base: vals.stack_ptr + base * sizeof(LBoxed)
                        ; lea rcx, r12 => RunState.vals
                        ; mov rax, QWORD rcx => ValueStack<'src, 'intern>.stack_ptr
                        ; mov rcx, QWORD r12 => RunState.base
                        ; lea r13, [rax + rcx * 8]
                    );
                    match self.blocks[version.0].jit_info.entry {
                        Some(code) => dynasm!(ops
                            ; .arch x64
                            ; jmp extern (code as usize)
                        ),
                        None => {
                            // Linked to the version's code once it has some. See Note [Call
                            // linking].
                            self.jctx.region_tail_calls.push((*version, ops.offset().0));
                            dynasm!(ops
                                ; .arch x64
                                ; jmp >no_code
                                ; no_code:
                                // The interpreter enters the version, as it enters any block:
                                // counting its hotness, so a function only JIT code tail calls
                                // tiers up too.
                                ; mov rax, QWORD (Location(*version, 0).pack().bits() as i64)
                                ; mov BYTE r12 => RunState.trap, 1
                                ; ret
                            );
                        },
                    }
                },
                Residual::NativeCall { nf, a, b, c } if *c == 0 => {
                    // Taking every result, which may be more than the call's slots
                    // (`unpack`): `call_native` makes room for them.
                    // An error it raises exits as an exec's trap does. See Note [Errors].
                    dynasm!(ops
                        ; .arch x64
                        ; mov rdi, r12 // state
                        ; mov rsi, QWORD (*nf as usize as i64)
                        ; mov edx, *a as i32
                        ; mov ecx, *b as i32
                        ; mov WORD r12 => RunState.current_off, ((off + 1) as i16)
                        ; call extern (JitHelper::native_call as *const () as usize)
                        ; cmp BYTE r12 => RunState.trap, 0
                        ; jz >no_trap
                        ; mov rax, QWORD (((-1i32 as u64) << 32 | (id.0 as u64)) as i64)
                        ; jmp =>exits[depth.get()]
                        ; no_trap:
                    );
                },
                Residual::NativeCall { nf, a, b, c } => {
                    // Native signature `fn(seq, args, returns, owner)` with ZST seq/owner,
                    // so the two `&[LBoxed]` slice views arrive as (rdi=args ptr, rsi=args
                    // len, rdx=returns ptr, rcx=returns len); r13 is `&vals[base]`. `a/b/c`
                    // are compile-time constants, so specialize the lengths per site: a
                    // fixed count when b/c are non-zero, else up to `RunState.top` for the
                    // "to top-of-stack" (0) shape. Then call the native directly.
                    let (a, b, c) = (*a as i32, *b as i32, *c as i32);
                    if b == 0 {
                        dynasm!(ops
                            ; .arch x64
                            ; mov rax, QWORD r12 => RunState.top
                            ; sub rax, QWORD r12 => RunState.base
                            ; sub rax, (a + 1)
                            ; mov rsi, rax
                        );
                    } else {
                        dynasm!(ops ; .arch x64 ; mov rsi, (b - 1));
                    }
                    // Every result goes in the slots the function and its
                    // arguments took: `b` of them, or up to the top.
                    if c == 0 && b == 0 {
                        dynasm!(ops
                            ; .arch x64
                            ; mov rax, QWORD r12 => RunState.top
                            ; sub rax, QWORD r12 => RunState.base
                            ; sub rax, a
                            ; mov rcx, rax
                        );
                    } else if c == 0 {
                        dynasm!(ops ; .arch x64 ; mov rcx, b);
                    } else if c == 1 {
                        dynasm!(ops ; .arch x64 ; xor ecx, ecx);
                    } else {
                        dynasm!(ops ; .arch x64 ; mov rcx, (c - 1));
                    }
                    dynasm!(ops
                        ; .arch x64
                        ; lea rdi, [r13 + ((a + 1) * 8)] // args ptr = &vals[base + a + 1]
                        ; lea rdx, [r13 + (a * 8)]       // returns ptr = &vals[base + a]
                        ; call extern (*nf as usize)     // direct, statically-known target
                    );
                    // It returns a `Result<usize, LBoxed>`: in al bit 0 whether it's an
                    // error, and in rdx the count or the error. An error exits as an
                    // exec's trap does. See Note [Errors].
                    dynasm!(ops
                        ; .arch x64
                        ; test al, 1
                        ; jz >native_ok
                        ; mov rdi, r12
                        ; mov rsi, rdx
                        ; mov WORD r12 => RunState.current_off, ((off + 1) as i16)
                        ; call extern (JitHelper::raise as *const () as usize)
                        ; mov rax, QWORD (((-1i32 as u64) << 32 | (id.0 as u64)) as i64)
                        ; jmp =>exits[depth.get()]
                        ; native_ok:
                    );
                    // A tripped watchpoint exits, after the call. See Note [Watched tables].
                    dynasm!(ops
                        ; .arch x64
                        ; mov r10, QWORD (&crate::vm::TRIPPED as *const _ as i64)
                        ; cmp BYTE [r10], 0
                        ; jz >untripped
                        ; mov WORD r12 => RunState.current_off, ((off + 1) as i16)
                        ; mov BYTE r12 => RunState.trap, 1
                        ; mov rax, QWORD (((-1i32 as u64) << 32 | (id.0 as u64)) as i64)
                        ; jmp =>exits[depth.get()]
                        ; untripped:
                        ; mov rax, rdx
                    );
                    // Taking every result, the caller reads up to the top: the
                    // native returns how many it wrote, within the slots it got.
                    if c == 0 {
                        if b == 0 {
                            dynasm!(ops
                                ; .arch x64
                                ; mov rcx, QWORD r12 => RunState.top
                                ; sub rcx, QWORD r12 => RunState.base
                                ; sub rcx, a
                            );
                        } else {
                            dynasm!(ops ; .arch x64 ; mov rcx, b);
                        }
                        dynasm!(ops
                            ; .arch x64
                            ; cmp rax, rcx
                            ; cmova rax, rcx
                            ; add rax, QWORD r12 => RunState.base
                            ; add rax, a
                            ; mov QWORD r12 => RunState.top, rax
                        );
                    }
                    // Wanting `c - 1`, the ones it didn't write are nil.
                    let nil = i32::try_from(LBoxed::NIL.bits()).expect("nil is a sign-extended imm32");
                    for i in 0..(c - 1).max(0) {
                        dynasm!(ops
                            ; .arch x64
                            ; cmp rax, i
                            ; ja >written
                            ; mov QWORD [r13 + ((a + i) * 8)], nil
                            ; written:
                        );
                    }
                },
                Residual::Call { a, b, c } => {
                    // A Lua function whose entry has code is called as a `LuaCall` is, its frame
                    // pushed without an entry (whatever its size: `PushFrame` reads it and nils the
                    // frame), so inside frames JIT code called too; anything else as a dynamic call.
                    // See Note [Frame ops].
                    let packed_ret = Location(BlockId(id.0), off + 1).pack();
                    let hold = crate::specialize::Count::hold;
                    let push = frame_op!(PushFrame [true,] (hold(*a), hold(*b), 0u64); *a, *b);
                    dynasm!(ops
                        ; .arch x64
                        ; mov rdi, QWORD spec
                        ; mov rsi, r12 // state
                        ; mov edx, *a as i32
                        ; call extern (JitHelper::lua_code as *const () as usize)
                        ; test rax, rax
                        ; jz >dynamic
                        // The code, under the caller's frame kept as `LuaCall` keeps it.
                        ; sub rsp, 8
                        ; push rax
                    );
                    jit_note!(self.jctx, ops, "        keep the caller's frame");
                    dynasm!(ops
                        ; .arch x64
                        ; push QWORD r12 => RunState.clos
                        ; push QWORD r12 => RunState.base
                        ; push QWORD r12 => RunState.witness_base
                        ; push QWORD r12 => RunState.witness_top
                    );
                    jit_note!(self.jctx, ops, "        PushFrame");
                    emit_frame_op_owning(ops, &mut self.jctx.stencils, pool, &push, Some(2));
                    self.jctx.frame_ops.push(push);
                    jit_note!(self.jctx, ops, "        enter the callee");
                    dynasm!(ops
                        ; .arch x64
                        ; lea rcx, r12 => RunState.vals
                        ; mov rax, QWORD rcx => ValueStack<'src, 'intern>.stack_ptr
                        ; mov rcx, QWORD r12 => RunState.base
                        ; lea r13, [rax + rcx * 8]
                        ; call QWORD [rsp + 32]
                    );
                    jit_note!(self.jctx, ops, "        put back the caller's frame, or unwind");
                    dynasm!(ops
                        ; .arch x64
                        ; cmp BYTE r12 => RunState.trap, 0
                        ; jz >call_returned
                        ; mov rdi, r12
                        ; mov rsi, rsp
                        ; mov rdx, QWORD (packed_ret.bits() as i64)
                        ; mov rcx, rax
                        ; call extern (JitHelper::unwind_frame as *const () as usize)
                        ; add rsp, 48
                        ; jmp =>exits[depth.get()]
                        ; call_returned:
                        ; pop QWORD r12 => RunState.witness_top
                        ; pop QWORD r12 => RunState.witness_base
                        ; pop QWORD r12 => RunState.base
                        ; pop QWORD r12 => RunState.clos
                        ; add rsp, 16
                        ; mov r13, QWORD [rsp - 0]
                        ; jmp >lua_called
                        ; dynamic:
                    );
                    emit_dynamic_call(ops, &here, *a, *b, *c, JitHelper::dynamic_call as *const () as usize, true);
                    dynasm!(ops
                        ; .arch x64
                        ; lua_called:
                    );
                },
                Residual::ReturnedFrom(from) => {
                    // The call's return value, still in rax, from the `Ret` expected: its
                    // continuation goes on to `off + 2`, else falls through to the thunk for the
                    // next return. See Note [Call continuations].
                    let from = pool.value(ops, *from);
                    dynasm!(ops
                        ; .arch x64
                        ; cmp rax, QWORD [=>from]
                        ; je =>here.pass()
                    );
                },
                Residual::Arrived { a, c, returned } => {
                    // The results, as `Arrive` takes them, of a return of `returned`: the
                    // missing ones nil. See Note [Call continuations].
                    if *c != 0 {
                        let (at, end) = (*a as usize, *a as usize + *c as usize - 1);
                        let nil = i32::try_from(LBoxed::NIL.bits()).expect("nil is a sign-extended imm32");
                        for slot in (at + *returned as usize)..end {
                            dynasm!(ops
                                ; .arch x64
                                ; mov QWORD [r13 + (slot * 8) as i32], nil
                            );
                        }
                        dynasm!(ops
                            ; .arch x64
                            ; mov rax, QWORD r12 => RunState.base
                            ; add rax, end as i32
                            ; mov QWORD r12 => RunState.top, rax
                        );
                    }
                },
                Residual::Arrive { a, c } => {
                    // The call's results, taken by `Arrive`, which keeps no register
                    // but `state`'s: the base pointer is loaded again. See Note
                    // [Returns].
                    let hold = |count: u16| crate::specialize::Count::hold(count) as u64;
                    let arrive = frame_op!(Arrive [] (hold(*a) | hold(*c) << 16); *a, *c);
                    emit_frame_op(ops, &mut self.jctx.stencils, pool, &arrive);
                    self.jctx.frame_ops.push(arrive);
                    dynasm!(ops
                        ; .arch x64
                        ; mov r13, QWORD [rsp - 0]
                    );
                },
                Residual::PatchableJump(target) => {
                    // A jump, or relaxed to a fall-through a NOP5, the 5 bytes unlinking it patches
                    // to a jump to its exit.
                    let skip = here.last && site.falls_into(&self.jctx, target);
                    let (moves, to, count, window) = site.jump(&mut self.jctx, ops, &alloc, target, skip, true, depth.get(), offset.get()).expect("a deferred jump's moves");
                    if let Some(at) = count {
                        emit_count(ops, at);
                    }
                    for emit in moves {
                        emit_window_move(ops, emit, offset.get());
                    }
                    let snapshot = pool.snapshot(ops, Location(id, off), depth.get(), offset.get(), WindowAlloc::entering(window.clone()).stores());
                    let exit = ops.new_dynamic_label();
                    pool.stubs.push((exit, Stub::Exit { snapshot }));
                    let at = ops.offset().0;
                    self.jctx.region_patchables.push((id, off, at, exit, window));
                    match to {
                        _ if skip => ops.extend(&NOP5),
                        JumpTo::Code(code) => dynasm!(ops ; .arch x64 ; jmp extern code),
                        JumpTo::Label(label) => dynasm!(ops ; .arch x64 ; jmp =>label),
                    }
                    assert_eq!(ops.offset().0 - at, NOP5.len(), "a patchable jump of 5 bytes");
                    successor = Some(*target);
                },
                Residual::Jump(target) => {
                    // If the block ends in a jump, and the block hasn't already been emitted, then
                    // we can elide a jump and instead fallthrough. We will use the target as
                    // `successor`, and so the JIT worklist will compile it immediately after this
                    // code.
                    let skip = here.last && site.falls_into(&self.jctx, target);
                    site.jump(&mut self.jctx, ops, &alloc, target, skip, false, depth.get(), offset.get());
                    successor = Some(*target);
                },
                Residual::Ret(pc, a, b, closes, vararg, returns, effects) => {
                    // The frame, popped by `PopFrame`, and the JIT code left with the
                    // return (`RETURNED | effects << EFFECTS_SHIFT | id`), or for the
                    // outermost frame's, the exit. See Notes [Frame ops], [Call
                    // continuations] and [Call effects].
                    let hold = crate::specialize::Count::hold;
                    // With the id of what it returns. See Note [Call continuations].
                    let (held_a, held_b, returns) = (hold(*a as u16), hold(*b), *returns);
                    let (effects, at) = (*effects as u64, Location(BlockId(id.0), off).pack().bits() as u64);
                    let pop = match (*closes, *vararg) {
                        (false, false) => frame_op!(PopFrame [false, false,] (held_a, held_b, returns, effects, at); *a as u16, *b),
                        (false, true) => frame_op!(PopFrame [false, true,] (held_a, held_b, returns, effects, at); *a as u16, *b),
                        (true, false) => frame_op!(PopFrame [true, false,] (held_a, held_b, returns, effects, at); *a as u16, *b),
                        (true, true) => frame_op!(PopFrame [true, true,] (held_a, held_b, returns, effects, at); *a as u16, *b),
                    };
                    jit_note!(self.jctx, ops, "        PopFrame");
                    emit_frame_op(ops, &mut self.jctx.stencils, pool, &pop);
                    self.jctx.frame_ops.push(pop);
                    jit_note!(self.jctx, ops, "        leave, with what it returned");
                    dynasm!(ops
                        ; .arch x64
                        ; mov rax, QWORD r12 => RunState.exit
                        ; jmp =>exits[depth.get()]
                    );
                },
                Residual::Inline { a, b, stack, continuation } => {
                    // The callee's frame, moved to by `ShiftFrameFilled`, which keeps no register
                    // but `state`'s and nils the frame; what the frame's entry would hold kept as
                    // `RunState::adopt_inlined` lays it out, the code after the call above the
                    // callee's base pointer, which is last, where the code after a call takes it
                    // back from. See Note [Inlined calls].
                    let hold = crate::specialize::Count::hold;
                    let (held_a, held_b) = (hold(*a), hold(*b));
                    let shift = frame_op!(ShiftFrameFilled [] (held_a, held_b, *stack); *a, *b);
                    jit_note!(self.jctx, ops, "        keep the caller's frame");
                    dynasm!(ops
                        ; .arch x64
                        ; push QWORD r12 => RunState.clos
                        ; push QWORD r12 => RunState.base
                        ; push QWORD r12 => RunState.witness_base
                        ; push QWORD r12 => RunState.witness_top
                        ; mov rax, QWORD *continuation as i64
                        ; push rax
                        ; sub rsp, 8
                    );
                    jit_note!(self.jctx, ops, "        ShiftFrameFilled");
                    emit_frame_op(ops, &mut self.jctx.stencils, pool, &shift);
                    self.jctx.frame_ops.push(shift);
                    dynasm!(ops
                        ; .arch x64
                        ; mov r13, QWORD [rsp + (crate::vm::INLINE_KEPT * 8) as i32]
                        ; add r13, (*a as i32 + 1) * 8
                        ; mov QWORD [rsp], r13
                    );
                    depth.set(depth.get() + 1);
                    offset.set(offset_past(res, offset.get()));
                    pool.deepest = pool.deepest.max(depth.get());
                },
                // The base moved to an inlined call's frame, or back, none of it made: the window
                // names slots from the outermost frame's base, so it keeps. See Note [Inlined
                // frames].
                Residual::Enter(by) | Residual::Leave(by) => {
                    let by = if matches!(res, Residual::Enter(_)) { *by as i32 } else { -(*by as i32) };
                    jit_note!(self.jctx, ops, "        move the base");
                    dynasm!(ops
                        ; .arch x64
                        ; add QWORD r12 => RunState.base, by
                        ; add QWORD r12 => RunState.shifted, by
                        ; add r13, by * 8
                    );
                    offset.set(offset_past(res, offset.get()));
                },
                Residual::InlineReturn { .. } if keeps_frame(res) => {
                    // Its results moved by the window ops after it, the caller's frame put back
                    // from what `Inline` kept, keeping the window. See Note [Inlined calls].
                    jit_note!(self.jctx, ops, "        put back the caller's frame");
                    dynasm!(ops
                        ; .arch x64
                        ; dec QWORD r12 => RunState.jit_depth
                        // The witnesses it wrote are its caller's: the top stays. See Note
                        // [Hash witnesses].
                        ; add rsp, 24
                        ; pop QWORD r12 => RunState.witness_base
                        ; pop QWORD r12 => RunState.base
                        ; pop QWORD r12 => RunState.clos
                        ; mov r13, QWORD [rsp - 0]
                    );
                    depth.set(depth.get() - 1);
                    offset.set(offset_past(res, offset.get()));
                },
                Residual::InlineReturn { a, b, closes, call, moves } => {
                    // The results moved by `UnshiftFrame`, then the caller's frame put back from
                    // what `Inline` kept, and the base pointer with it. See Note [Inlined calls].
                    let _ = call;
                    let hold = crate::specialize::Count::hold;
                    let (held_a, held_b) = (hold(*a), hold(*b));
                    let unshift = match (closes, moves) {
                        (false, false) => frame_op!(UnshiftFrame [false, false,] (held_a, held_b); *a, *b),
                        (false, true) => frame_op!(UnshiftFrame [false, true,] (held_a, held_b); *a, *b),
                        (true, false) => frame_op!(UnshiftFrame [true, false,] (held_a, held_b); *a, *b),
                        (true, true) => frame_op!(UnshiftFrame [true, true,] (held_a, held_b); *a, *b),
                    };
                    jit_note!(self.jctx, ops, "        UnshiftFrame");
                    emit_frame_op(ops, &mut self.jctx.stencils, pool, &unshift);
                    self.jctx.frame_ops.push(unshift);
                    jit_note!(self.jctx, ops, "        put back the caller's frame");
                    dynasm!(ops
                        ; .arch x64
                        // The witnesses it wrote are its caller's: the top stays. See Note
                        // [Hash witnesses].
                        ; add rsp, 24
                        ; pop QWORD r12 => RunState.witness_base
                        ; pop QWORD r12 => RunState.base
                        ; pop QWORD r12 => RunState.clos
                        ; mov r13, QWORD [rsp - 0]
                    );
                    depth.set(depth.get() - 1);
                    offset.set(offset_past(res, offset.get()));
                },
                Residual::Uninline { entry, witnesses, .. } => {
                    // `Inline` kept what a call keeps, and the continuation. Without the continuation
                    // the record is a call's, so the callee's version is called on the frame as it
                    // is. A version with no code yet is linked once it has some. Until then the
                    // interpreter changes the frame. See Note [Sealed inlined calls].
                    let version = *entry;
                    let code = self.blocks[version.0].jit_info.entry;
                    let packed_ret = Location(BlockId(id.0), off + 1).pack();
                    let site = ops.offset().0;
                    if code.is_none() {
                        dynasm!(ops
                            ; .arch x64
                            ; jmp >uninline_exit
                        );
                    }
                    jit_note!(self.jctx, ops, "        make the frame a call's");
                    dynasm!(ops
                        ; .arch x64
                        ; add rsp, 16
                        ; mov rdi, r12
                        ; mov rsi, QWORD witnesses.as_ptr() as i64
                        ; mov rdx, QWORD witnesses.len() as i64
                        ; call extern (JitHelper::own_frame as *const () as usize)
                        // The stack may have moved.
                        ; lea rcx, r12 => RunState.vals
                        ; mov rax, QWORD rcx => ValueStack<'src, 'intern>.stack_ptr
                        ; mov rcx, QWORD r12 => RunState.base
                        ; lea r13, [rax + rcx * 8]
                    );
                    let inlined = depth.get();
                    depth.set(inlined - 1);
                    match code {
                        Some(code) => dynasm!(ops
                            ; .arch x64
                            ; call extern (code as usize)
                        ),
                        None => {
                            self.jctx.region_calls.push((version, site, ops.offset().0));
                            dynasm!(ops
                                ; .arch x64
                                ; call >uninline_exit
                            );
                        },
                    }
                    jit_note!(self.jctx, ops, "        put back the caller's frame, or unwind");
                    dynasm!(ops
                        ; .arch x64
                        ; cmp BYTE r12 => RunState.trap, 0
                        ; jz >uninline_returned
                        ; mov rdi, r12
                        ; mov rsi, rsp
                        ; mov rdx, QWORD (packed_ret.bits() as i64)
                        ; mov rcx, rax
                        ; call extern (JitHelper::unwind_frame as *const () as usize)
                        ; add rsp, 32
                        ; jmp =>exits[depth.get()]
                        ; uninline_returned:
                        ; pop QWORD r12 => RunState.witness_top
                        ; pop QWORD r12 => RunState.witness_base
                        ; pop QWORD r12 => RunState.base
                        ; pop QWORD r12 => RunState.clos
                        ; mov r13, QWORD [rsp - 0]
                    );
                    if code.is_none() {
                        dynasm!(ops
                            ; .arch x64
                            ; jmp >uninline_done
                            ; uninline_exit:
                        );
                        depth.set(inlined);
                        emit_bailout(ops, id, off);
                        depth.set(inlined - 1);
                        dynasm!(ops
                            ; .arch x64
                            ; uninline_done:
                        );
                    }
                    offset.set(offset_past(res, offset.get()));
                },
                Residual::Branch { hot, cold } => {
                    match fused.take() {
                        // The op falls through to exit 0, the hot way; exit 1, its cold
                        // path's, goes off the hot path. See Notes [Window exits] and [Optimistic ops].
                        Some((label, aligned, _)) => {
                            let (moves, to, count, _) = site.jump(&mut self.jctx, ops, &alloc, cold, false, true, depth.get(), offset.get()).expect("a deferred jump's moves");
                            pool.stubs.push((label, Stub::Way { aligned, moves, to, count, offset: offset.get() }));
                            let skip = site.falls_into(&self.jctx, hot);
                            site.jump(&mut self.jctx, ops, &alloc, hot, skip, false, depth.get(), offset.get());
                        },
                        // An op run by its body on the stack, which selected.
                        None => {
                            dynasm!(ops
                                ; cmp QWORD r12 => RunState.select, 0
                                ; jnz >cold_way
                            );
                            site.jump(&mut self.jctx, ops, &alloc, hot, false, false, depth.get(), offset.get());
                            dynasm!(ops ; cold_way:);
                            site.jump(&mut self.jctx, ops, &alloc, cold, false, false, depth.get(), offset.get());
                        },
                    }
                    successor = Some(*hot);
                },
                // The op before it took exit 0, falling through, or exit 1 to its
                // way. See Note [Window exits].
                Residual::Select(targets) if fused.is_some() => {
                    let (label, aligned, fall_exit) = fused.take().expect("a fused exit");
                    let first = targets[0].1;
                    if fall_exit == 1 {
                        // As the test of `select` would be laid out: exit 1's way after
                        // the op, exit 0 past it to the first target, laid out next.
                        site.jump(&mut self.jctx, ops, &alloc, &targets[1].1, false, false, depth.get(), offset.get());
                        dynasm!(ops ; .arch x64 ; =>label);
                        if aligned {
                            dynasm!(ops ; .arch x64 ; add rsp, 8);
                        }
                    } else {
                        // Exit 1 comes only from its cold path: its way off the hot path.
                        let (moves, to, count, _) = site.jump(&mut self.jctx, ops, &alloc, &targets[1].1, false, true, depth.get(), offset.get()).expect("a deferred jump's moves");
                        pool.stubs.push((label, Stub::Way { aligned, moves, to, count, offset: offset.get() }));
                    }
                    let skip = site.falls_into(&self.jctx, &first);
                    site.jump(&mut self.jctx, ops, &alloc, &first, skip, false, depth.get(), offset.get());
                    successor = Some(first);
                },
                Residual::Select(targets) => {
                    dynasm!(ops
                        ; mov rax, QWORD r12 => RunState.select
                    );
                    // A taken target's transfer may use rax (`SCRATCH`): the
                    // comparisons only continue on the paths not taken.
                    //
                    // `select` is always one of the targets. Debug builds test
                    // each and trap on anything else. Release builds fall
                    // through to the heaviest edge's target and test the rest.
                    let heaviest = (0..targets.len()).min_by_key(|&i| (std::cmp::Reverse(self.jctx.edges.recent(id, targets[i].1)), i)).expect("a Select's targets");
                    for (i, target) in targets.iter().enumerate().filter(|&(i, _)| cfg!(debug_assertions) || i != heaviest) {
                        #[cfg(feature = "align_selects")]
                        if (self.jctx.region_base + ops.offset().0) % CACHE_LINE + SELECT_TEST > CACHE_LINE {
                            pad(ops, self.jctx.region_base, CACHE_LINE);
                        }
                        let test = ops.offset().0;
                        dynasm!(ops
                            ; cmp rax, i as i32
                            ; jnz >next_target
                        );
                        debug_assert_eq!(ops.offset().0 - test, SELECT_TEST, "a Select's test");
                        site.jump(&mut self.jctx, ops, &alloc, &target.1, false, false, depth.get(), offset.get());
                        dynasm!(ops
                            ; next_target:
                        );
                    }
                    if cfg!(debug_assertions) {
                        dynasm!(ops
                            ; ud2
                        );
                    } else {
                        // The heaviest edge's target is laid out next if it isn't compiled
                        // yet, as a `Jump`'s is: falling through, it needs no jump.
                        debug_assert!(here.last, "a Select ends its block");
                        let next = targets[heaviest].1;
                        let skip = site.falls_into(&self.jctx, &next);
                        site.jump(&mut self.jctx, ops, &alloc, &next, skip, false, depth.get(), offset.get());
                        successor = Some(next);
                    }
                },
                Residual::GC => {
                    dynasm!(ops
                        ; .arch x64
                        ; call extern (JitHelper::gc_safepoint as *const () as usize)
                    );
                },
                // Its code on the registers planned for its operands, or streaming, those the
                // window has. See Note [Emitted ops].
                Residual::Emit(e) => {
                    let framed = Framed::emitted(&**e, offset.get());
                    let (regs, emits) = match here.placed.flatten() {
                        Some((out, want)) => {
                            let want = want.unpack();
                            let regs = framed.placed(&want, out as usize);
                            let mut emits = alloc.reconcile(&want, &framed, &regs);
                            emits.extend(alloc.emitted(&framed, &regs));
                            (regs, emits)
                        }
                        None => {
                            let regs = alloc.free_regs(&framed);
                            let emits = alloc.emitted(&framed, &regs);
                            (regs, emits)
                        }
                    };
                    let counted = window_count!(self.jctx, ops, emits);
                    window_dump!(self.jctx, "      {}{counted}", emits_line(&emits));
                    let machine: SmallVec<[u8; WINDOW]> = regs.iter().enumerate()
                        .map(|(i, &reg)| if e.doubles().contains(i) { xmm(reg) } else { WINDOW_REGS[reg] })
                        .collect();
                    // Its exits as a copied op's: before a `Branch` or `Select`, that residual's
                    // ways, else stored to `select`; its cold path through the site's record into
                    // the cold code every site on its registers shares. See Notes [Window exits],
                    // [Cold stencils] and [Emitted ops].
                    let fuses = match here.next.as_ref() {
                        Some(Residual::Branch { .. }) => true,
                        Some(Residual::Select(targets)) => targets.len() == EXITS,
                        _ => false,
                    };
                    let fall = ops.new_dynamic_label();
                    let other = e.selects().then(|| ops.new_dynamic_label());
                    let exits = crate::emitted::Exits { exit1: other.unwrap_or(fall), cold: ops.new_dynamic_label() };
                    if let Some(cold) = e.cold() {
                        let record = pool.record(ops, [fall, other.unwrap_or(fall)], e.name(), &e.captures().into_iter().collect());
                        let key = (e.name(), machine.clone());
                        let to = match self.jctx.emitted_colds.get(&key) {
                            Some(&code) => JumpTo::Code(code),
                            None => JumpTo::Label(*pool.colds.entry(key.clone()).or_insert_with(|| {
                                let label = ops.new_dynamic_label();
                                pool.stubs.push((label, Stub::EmittedCold { cold, regs: machine.clone(), key }));
                                label
                            })),
                        };
                        pool.stubs.push((exits.cold, Stub::ColdEntry { record, cold: to }));
                    }
                    for emit in emits {
                        match emit {
                            Emit::Emitted => e.emit(ops, &machine, &exits),
                            emit => emit_window_move(ops, emit, offset.get()),
                        }
                    }
                    dynasm!(ops ; .arch x64 ; =>fall);
                    match other {
                        Some(label) if fuses => fused = Some((label, false, 0)),
                        // Selected, for whatever reads `select` after it.
                        Some(label) => {
                            let join = ops.new_dynamic_label();
                            pool.stubs.push((label, Stub::Select { aligned: false, exit: 1, join }));
                            dynasm!(ops
                                ; .arch x64
                                ; mov QWORD r12 => RunState.select, 0
                                ; =>join
                            );
                        }
                        None => {}
                    }
                },
                Residual::ExecWindow(w) | Residual::GuardDynamic(w) => {
                    // The op copied for it, as planning placed. See Note [Unboxed
                    // doubles].
                    let w = self.jctx.stencils.effective(w);
                    let w = &w;
                    let stencils = &mut self.jctx.stencils;
                    // See Note [Window memory].
                    if let Some(cells) = w.cells() {
                        let stores = alloc.clean(&cell_homes(&cells, offset.get()));
                        window_dump!(self.jctx, "      cells: store {}", emits_line(&stores));
                        for emit in stores {
                            emit_window_move(ops, emit, offset.get());
                        }
                    }
                    let emits = match here.placed {
                        // A `Move` planned as a rename. See `WindowAlloc::rename`.
                        Some(placed) if placed.is_some_and(|(skip, _)| skip as usize >= RENAME) => {
                            let framed = Framed::new(&**w, offset.get());
                            let store = placed.is_some_and(|(skip, _)| skip as usize == RENAME_STORE);
                            Some(alloc.rename(framed.slots()[0], framed.slots()[1], store))
                        }
                        Some(placed) => placed.map(|(skip, want)| {
                            let framed = Framed::new(&**w, offset.get());
                            let mut emits = alloc.reconcile(&want.unpack(), &framed, &framed.run(skip as usize));
                            emits.extend(alloc.op(&Framed::new(&**w, offset.get()), [skip as usize]).expect("a placed op runs at its SKIP"));
                            emits
                        }),
                        // Streaming: the op picks its `SKIP` from the window it finds.
                        None => {
                            alloc.op(&Framed::new(&**w, offset.get()), usable_skips(stencils, &**w))
                        }
                    };
                    // How its exits are laid out: a guard falls through to its failure
                    // edge, exit 1 jumping to its pass edge; before a `Select` it falls
                    // through to exit 1's way, as the test of `select` would, when its
                    // stencil can (exit 1 only from its cold path otherwise); before a
                    // `Branch`, to exit 0, the hot way. See Note [Window exits].
                    let next = here.next.as_ref();
                    let fuses = match next {
                        Some(Residual::Branch { .. }) => true,
                        Some(Residual::Select(targets)) => targets.len() == EXITS,
                        _ => false,
                    };
                    let fall_exit = match next {
                        Some(Residual::Select(_)) if fuses && w.exit1().is_some() => 1,
                        _ => 0,
                    };
                    let (other, unalign) = match res {
                        Residual::GuardDynamic(_) => (Some(here.pass()), Unalign::Inline),
                        _ if w.selects() => (Some(ops.new_dynamic_label()), Unalign::Target),
                        _ => (None, Unalign::Target),
                    };
                    let mut copied = None;
                    match emits {
                        Some(emits) => {
                            let counted = window_count!(self.jctx, ops, emits);
                            window_dump!(self.jctx, "      {}{counted}", emits_line(&emits));
                            for emit in emits {
                                match emit {
                                    // A load from an upvalue's cell, into the op's register. See
                                    // Note [Upvalue cells].
                                    Emit::Op { skip } if let Some(CellOp::Load(cell)) = cell_op(&**w) => {
                                        dynasm!(ops
                                            ; .arch x64
                                            ; mov Rq(WINDOW_REGS[skip]), QWORD [rbp + cell_disp(cell)]
                                        );
                                        emit_check_cell(ops, WINDOW_REGS[skip], w.captures()[0] as usize, cell);
                                    }
                                    Emit::Op { skip } => {
                                        let body = stencils.body(&**w, skip, fall_exit).expect("a usable skip");
                                        splat(ops, &body, w.name(), &w.captures(), pool, other, unalign);
                                        copied = Some(body.aligned);
                                        // The value loaded from or stored into an upvalue, into
                                        // its cell too.
                                        if let Some(CellOp::Store(cell)) = cell_op(&**w) {
                                            dynasm!(ops
                                                ; .arch x64
                                                ; mov QWORD [rbp + cell_disp(cell)], Rq(WINDOW_REGS[skip])
                                            );
                                        }
                                    }
                                    emit => emit_window_move(ops, emit, offset.get()),
                                }
                            }
                        }
                        // No stencil to copy: call the op's body on the stack.
                        None => {
                            // A value with no stack home there means the window allocation is wrong.
                            let framed = Framed::new(&**w, offset.get());
                            assert!(framed.slots().iter().all(|&key| key < SLOT_KEYS), "{} run on the stack with an SSA value's operand: {:?}", w.name(), framed.slots());
                            let stores = alloc.flush();
                            let counted = window_count!(self.jctx, ops, stores);
                            window_dump!(self.jctx, "      no stencil: flush {}, then call window_interp{counted}", emits_line(&stores));
                            for emit in stores {
                                emit_window_move(ops, emit, offset.get());
                            }
                            let (op, vtable) = (Rc::as_ptr(w) as *const dyn Window).to_raw_parts();
                            let vtable: *const () = unsafe { core::mem::transmute(vtable) };
                            dynasm!(ops
                                ; .arch x64
                                ; mov rdi, r12 // state
                                ; mov rsi, QWORD (op as i64)
                                ; mov rdx, QWORD (vtable as i64)
                                ; call extern (JitHelper::window_interp as *const () as usize)
                            );
                            // Its value, from the stack, into the upvalue's cell. See Note
                            // [Upvalue cells].
                            if let Some(CellOp::Store(cell)) = cell_op(&**w) {
                                dynasm!(ops
                                    ; .arch x64
                                    ; mov rax, QWORD [r13 + (w.operands()[0] * 8) as i32]
                                    ; mov QWORD [rbp + cell_disp(cell)], rax
                                );
                            }
                        }
                    }
                    // Its sets of upvalues may have been of their stack homes.
                    if let Some(cells) = w.cells().filter(|cells| cells.access == Access::Write) {
                        alloc.forget(&cell_homes(&cells, offset.get()));
                    }
                    match (res, other, copied) {
                        // Its body ran on the stack, and selected: as an inline guard, a
                        // pass jumps to `off + 2`, a failure falls through to `off + 1`,
                        // both with the window live.
                        (Residual::GuardDynamic(_), _, None) => {
                            #[cfg(feature = "align_selects")]
                            if (self.jctx.region_base + ops.offset().0) % CACHE_LINE + GUARD_TEST > CACHE_LINE {
                                pad(ops, self.jctx.region_base, CACHE_LINE);
                            }
                            let test = ops.offset().0;
                            dynasm!(ops
                                ; .arch x64
                                ; cmp QWORD r12 => RunState.select, 1
                                ; jz =>here.pass()
                            );
                            debug_assert_eq!(ops.offset().0 - test, GUARD_TEST, "a GuardDynamic's test");
                        }
                        (Residual::GuardDynamic(_), ..) => {}
                        (_, Some(label), Some(aligned)) if fuses => fused = Some((label, aligned, fall_exit)),
                        // Selected, for whatever reads `select` after it.
                        (_, Some(label), Some(aligned)) => {
                            let join = ops.new_dynamic_label();
                            pool.stubs.push((label, Stub::Select { aligned, exit: 1, join }));
                            dynasm!(ops
                                ; .arch x64
                                ; mov QWORD r12 => RunState.select, 0
                                ; =>join
                            );
                        }
                        _ => {}
                    }
                },
                Residual::Thunk(_) | Residual::Tripped(_) => {
                    // Room for a `jmp rel32` past the exit, once the thunk is a
                    // jump. See Note [Thunk stitching]. A trip always exits. See Note
                    // [Watched tables].
                    // Its own stores first, which a stitched jump runs too.
                    let (first, alloc) = leaving(&alloc, &here.leaves);
                    for emit in first {
                        emit_window_move(ops, emit, offset.get());
                    }
                    if matches!(res, Residual::Thunk(_)) {
                        self.jctx.region_sites.push((id, off, ops.offset().0, alloc.cache().clone()));
                        ops.extend(&NOP5);
                    }
                    let stores = alloc.stores();
                    let counted = window_count!(self.jctx, ops, stores);
                    window_dump!(self.jctx, "      exit after {}{counted}", emits_line(&stores));
                    // See Note [Snapshots].
                    let snapshot = pool.snapshot(ops, Location(id, off), depth.get(), offset.get(), stores);
                    dynasm!(ops
                        ; .arch x64
                        ; lea rax, [=>snapshot]
                        ; jmp extern self.jctx.exit_snapshot
                    );
                },
                _ => {
                    emit_bailout(ops, id, off)
                }
            }; break; }
            if shifted.is_some() {
                let &Residual::Inline { a, b, stack, .. } = call else { unreachable!() };
                // The window op keeps r13, the caller's base pointer, and the stack, which the
                // callee's frame is within, stays where it is.
                jit_note!(self.jctx, ops, "        enter the callee's frame");
                dynasm!(ops
                    ; .arch x64
                    ; add r13, (a as i32 + 1) * 8
                    ; mov QWORD [rsp], r13
                );
                // Past its arguments, its frame's slots hold nil, the caller's dead temporaries
                // before.
                alloc.forget(&inline_kills(call, offset.get()));
                let nil = i32::try_from(LBoxed::NIL.bits()).expect("nil is a sign-extended imm32");
                let nils = b as usize - 1..stack as usize;
                if !nils.is_empty() {
                    dynasm!(ops ; .arch x64 ; mov eax, nil);
                }
                for slot in nils {
                    match i8::try_from(slot * 8) {
                        Ok(disp) => dynasm!(ops ; .arch x64 ; mov QWORD [BYTE r13 + disp], rax),
                        Err(_) => dynasm!(ops ; .arch x64 ; mov QWORD [DWORD r13 + (slot * 8) as i32], rax),
                    }
                }
                depth.set(depth.get() + 1);
                offset.set(offset_past(call, offset.get()));
                pool.deepest = pool.deepest.max(depth.get());
            }
            window_dump!(self.jctx, "      window {}", alloc.cache());
        }

        (entry, successor)
    }
}


#[path = "ssa_lower.rs"]
mod ssa_lower;

#[cfg(test)]
mod tests {
    use super::*;

    /// Equal values share one pool entry; each address gets its own.
    #[test]
    fn pool_dedups_values() {
        let mut ops = Assembler::new(0);
        let mut pool = Pool::default();
        let a = pool.value(&mut ops, 7);
        let b = pool.value(&mut ops, 9);
        assert_eq!(pool.value(&mut ops, 7), a);
        assert_ne!(a, b);
        let fall = ops.new_dynamic_label();
        assert_ne!(pool.address(&mut ops, fall), pool.address(&mut ops, fall));
        assert_eq!(pool.entries.len(), 4);
    }
}
