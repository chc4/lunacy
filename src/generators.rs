#![allow(unused_variables, unused_assignments, unused)]

use std::borrow::Cow;
use std::collections::HashMap;
use std::ops::{Coroutine, CoroutineState, Deref};
use std::pin::Pin;
use std::rc::Rc;
use std::cell::{Cell, RefCell};

use crate::vm::{CallstackEntry, HashWitness, NClosure, NativeFunc, Opcode, Location, Upvalue};
use qcell::{LCell, LCellOwner};
use crate::Owner;
use crate::vm::{Tc, Vm, Widen};
use crate::vm::{BlockId, HashRef};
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

use crate::specialize::*;
#[cfg(feature = "unreachable")]
use crate::unreachable;

macro_rules! define_exec {
    ($name:ident, [$($cap:ident: $cap_ty:ty),*], [$($const_param:ident: $const_ty:ty),*],
        |$owner:ident, $state:ident, $($args:ident),*| $body:block) =>
    {
        #[derive(Clone)]
        pub struct $name<$(const $const_param: $const_ty),*> {
            $(pub $cap: $cap_ty),*
        }

        impl<$(const $const_param: $const_ty),*> FnOnce<(&mut Owner, &mut RunState<'_, '_>)> for $name<$($const_param),*> {
            type Output = ();
            #[inline(always)]
            extern "rust-call" fn call_once(self, args: (&mut Owner, &mut RunState<'_, '_>)) {
                self.call(args)
            }
        }

        impl<$(const $const_param: $const_ty),*> FnMut<(&mut Owner, &mut RunState<'_, '_>)> for $name<$($const_param),*> {
            #[inline(always)]
            extern "rust-call" fn call_mut(&mut self, args: (&mut Owner, &mut RunState<'_, '_>)) {
                self.call(args)
            }
        }

        impl<$(const $const_param: $const_ty),*> Fn<(&mut Owner, &mut RunState<'_, '_>)> for $name<$($const_param),*> {
            #[inline(always)]
            extern "rust-call" fn call(&self, (owner, state): (&mut Owner, &mut RunState<'_, '_>)) {
                let $name { $($cap),* } = self;
                $(let $args = *$cap;)*
                let $owner = owner;
                let $state = state;
                $body
            }
        }
    };
}

/// An arithmetic operation's instance of a `Window`, specialized for the specific constant `OP:
/// Opcode`.
macro_rules! dispatch_numeric_window {
    ($opcode:expr, $name:ident, [$($p:expr),*], ($($arg:expr),*)) => {
        match $opcode {
            Opcode::ADD => Rc::new($name::<{Opcode::ADD} $(, {$p})*>::new($($arg),*)) as Rc<dyn Window>,
            Opcode::SUB => Rc::new($name::<{Opcode::SUB} $(, {$p})*>::new($($arg),*)),
            Opcode::MUL => Rc::new($name::<{Opcode::MUL} $(, {$p})*>::new($($arg),*)),
            Opcode::DIV => Rc::new($name::<{Opcode::DIV} $(, {$p})*>::new($($arg),*)),
            Opcode::MOD => Rc::new($name::<{Opcode::MOD} $(, {$p})*>::new($($arg),*)),
            Opcode::POW => Rc::new($name::<{Opcode::POW} $(, {$p})*>::new($($arg),*)),
            _ => unreachable!(),
        }
    };
}

/// `dispatch_numeric_window`, for the integer ops. See Note [Integers].
macro_rules! dispatch_integer_window {
    ($opcode:expr, $name:ident, ($($arg:expr),*)) => {
        match $opcode {
            Opcode::ADD => Rc::new($name::<{Opcode::ADD}>::new($($arg),*)) as Rc<dyn Window>,
            Opcode::SUB => Rc::new($name::<{Opcode::SUB}>::new($($arg),*)),
            Opcode::MUL => Rc::new($name::<{Opcode::MUL}>::new($($arg),*)),
            Opcode::MOD => Rc::new($name::<{Opcode::MOD}>::new($($arg),*)),
            _ => unreachable!(),
        }
    };
}

macro_rules! dispatch_compare_window {
    ($opcode:expr, $name:ident, [$($p:expr),*], ($($arg:expr),*)) => {
        match $opcode {
            Opcode::EQ => Rc::new($name::<{Opcode::EQ} $(, {$p})*>::new($($arg),*)) as Rc<dyn Window>,
            Opcode::LT => Rc::new($name::<{Opcode::LT} $(, {$p})*>::new($($arg),*)),
            Opcode::LE => Rc::new($name::<{Opcode::LE} $(, {$p})*>::new($($arg),*)),
            _ => unreachable!(),
        }
    };
}

/// Whether an operand is in the integer encoding. A constant operand is always
/// treated as a double. See Note [Integers].
macro_rules! integer_encoded {
    ($rk:expr) => {{
        if ($rk & 0x100) != 0 {
            false
        } else {
            (yield YieldOp::GuardCType($rk, CType::Type(LType::Integer))) == ResumeArg::Matched
        }
    }};
}

/// Whether a numeric op computes on integers: both its operands are, an
/// integral constant counting as one. See Note
/// [Integers].
///
/// Only an operand already known to be an integer (a register typed so, or an
/// integral constant) makes the other register's integer-ness worth asking:
/// asking can transition that slot's static type, modifying the specialization
/// context and duplicating versions. Not asking when the other operand is an
/// integral constant would compute an integer register plus a constant as a
/// double, changing its encoding, so a counter the context can't type (an
/// upvalue, a field) would alternate between encodings.
///
/// The other register is asked about even when its type is already known, so
/// the path through this macro always results in a stable `SubPc` that allows
/// for reuse. See Note [Subblocks].
macro_rules! integer_operands {
    ($lhs:expr, $rhs:expr) => {{
        let integer = ResumeArg::Type(CType::Type(LType::Integer));
        let lt = if ($lhs & 0x100) != 0 { (yield YieldOp::IntegralK($lhs & 0xff)) == ResumeArg::Matched } else { (yield YieldOp::TypeofRk($lhs)) == integer };
        let rt = if ($rhs & 0x100) != 0 { (yield YieldOp::IntegralK($rhs & 0xff)) == ResumeArg::Matched } else { (yield YieldOp::TypeofRk($rhs)) == integer };
        if lt && ($rhs & 0x100) == 0 {
            integer_encoded!($rhs)
        } else if rt && ($lhs & 0x100) == 0 {
            integer_encoded!($lhs)
        } else {
            lt && rt
        }
    }};
}

// The constant's boxed value is the op's hole: a whole number is an integer, any other a double.
// See Note [Integers].
windowed!(LoadK, [bits: u64], [], |owner, state, base| (out dest) {
    // A constant's value lives as long as its prototype.
    *dest = LBoxed::from_bits(bits);
});

pub fn emit_loadk(bx: u32, c: LType, dest: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        match c {
            LType::Integer | LType::Double => {
                let whole = (yield YieldOp::IntegralK(bx as usize)) == ResumeArg::Matched;
                match yield YieldOp::EncodeK(dest, bx as usize) {
                    encoding if whole && encoding != ResumeArg::Type(CType::Type(LType::Double)) => {
                        let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(bx as usize)) else { unreachable!() };
                        yield YieldOp::ExecWindow(Rc::new(LoadK::new(LBoxed::from_int(k).bits(), &[dest])));
                        yield YieldOp::SetTypes(vec![(dest, LType::Integer)]);
                        // Rebuilt without the fact, it isn't introduced.
                        if encoding != ResumeArg::Failed {
                            yield YieldOp::HoldsK(dest, bx as usize);
                        }
                    },
                    // Not whole, or rebuilt to load it as a double. See Note [Contraction].
                    _ => {
                        let ResumeArg::Type(t) = (yield YieldOp::TypeofK(bx as usize)) else { unreachable!() };
                        let ResumeArg::Boxed(bits) = (yield YieldOp::BoxedK(bx as usize)) else { unreachable!() };
                        yield YieldOp::ExecWindow(Rc::new(LoadK::new(bits, &[dest])));
                        yield YieldOp::SetCTypes(vec![(dest, t)]);
                    },
                }
            },
            LType::String => {
                let ResumeArg::Boxed(bits) = (yield YieldOp::BoxedK(bx as usize)) else { unreachable!() };
                yield YieldOp::ExecWindow(Rc::new(LoadK::new(bits, &[dest])));
                yield YieldOp::SetTypes(vec![(dest, LType::String)]);
            },
            _ => unreachable!(),
        }
        return arg;
    }
}

/// `R(A) := (Bool)B; if (C) pc++`, `pc` being the next instruction's.
pub fn emit_loadbool(dest: usize, value: bool, skip: bool, pc: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        windowed!(LoadBool, [value: u8], [], |owner, state, base| (out dest) {
            *dest = LBoxed::from_bool(value != 0);
        });
        yield YieldOp::ExecWindow(Rc::new(LoadBool::new(value as u8, &[dest])));
        yield YieldOp::SetTypes(vec![(dest, LType::Bool)]);
        if skip {
            arg = yield YieldOp::GetBlockKeeping(pc + 1, dest);
            let ResumeArg::BlockId(target) = arg else { unreachable!() };
            arg = yield YieldOp::Jump(target);
        }
        arg
    }
}

/// `R(A) := ... := R(B) := nil`.
// `R(dest) := nil`.
windowed!(LoadNil, [], [], |owner, state, base| (out dest) {
    *dest = LBoxed::NIL;
});

// `R(to) := R(from)`.
windowed!(copy Move, [], [], |owner, state, base| (from, out to) {
    *to = from;
});

pub fn emit_loadnil(a: usize, b: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        for dest in a..=b {
            yield YieldOp::ExecWindow(Rc::new(LoadNil::new(&[dest])));
        }
        yield YieldOp::SetTypes((a..=b).map(|dest| (dest, LType::Nil)).collect());
        arg
    }
}

// Load a field through its hash key's witness. See Note [Hash witnesses].
/// `receiver[key]` as Lua reads it, through `__index`: the cold paths of the
/// loads that found nil. `rust-cold` (LLVM's `preserve_most`), so a cold
/// stencil calling it with its window live needn't save the window around the
/// call. See Notes [Table metatables] and [Cold stencils].
extern "rust-cold" fn index_value<'src, 'intern>(owner: &mut Owner, state: &mut RunState<'src, 'intern>, receiver: LBoxed<'src, 'intern>, key: LBoxed<'src, 'intern>) -> LBoxed<'src, 'intern> {
    LBoxed::box_lvalue(receiver.unbox().gettable(owner, Cow::Owned(key.unbox()), &state.index_key, state.intern))
}

// A field through its hash key's witness.
windowed!(GetTableHref, [href: u8], [], |owner, state, base| (out dest) {
    // Written by the frame's `href_init` already. See Note [Hash
    // witnesses].
    let witness = state.hash_witnesses[state.witness_base + href as usize];
    debug!("gettable_href with {:?}", &witness);
    // The witness holds for the table (its epoch, or no hazard
    // since), so its value's address does. See Note [Hash witnesses].
    let val1 = *witness.value.cast::<LBoxed<'_, '_>>();

    debug!("gettable_href fetched {val1:?}");
    *dest = val1;
});

// GETGLOBAL and SETGLOBAL through a global's cache, at `cache`. See Note
// [Global caches].
// A cache that misses is refilled out of line.
windowed!(writes GetGlobal, [cache: usize], [], |owner, state, base| (out dest) {
    let cache = &*(cache as *const GlobalCache);
    match cache.hit() {
        Some(entry) => {
            #[cfg(debug_assertions)]
            {
                let key: &LCanon<'_, '_> = core::mem::transmute(&cache.key);
                assert_eq!(state._G.ro(owner).hash.get(key).map(|value| value as *const _ as usize), Some(entry as usize), "a stale global cache");
            }
            *dest = *entry.cast();
            false
        },
        None => true,
    }
} rejoin {
    let cache = &*(cache as *const GlobalCache);
    // A global the environment lacks is its `__index`'s. See Note [Table metatables].
    *dest = match cache.refill(owner, &state._G) {
        Some(entry) => *entry.cast(),
        None => {
            let key: &LCanon<'_, '_> = core::mem::transmute(&cache.key);
            let env = LBoxed::box_lvalue(LValue::Table(state._G.clone()));
            index_value(owner, state, env, key.boxed())
        },
    };
});
// A string's field, from the strings' table through the cache of its constant
// key. See Note [String methods].
windowed!(writes GetStringMethod, [cache: usize], [], |owner, state, base| (out dest) {
    let cache = &*(cache as *const GlobalCache);
    match cache.hit() {
        Some(entry) => {
            *dest = *entry.cast();
            false
        },
        None => true,
    }
} rejoin {
    let cache = &*(cache as *const GlobalCache);
    *dest = cache.refill(owner, &state.strings).map_or(LBoxed::NIL, |entry| *entry.cast());
});
// A store that hits the cache and keeps the field's type stores in place; any
// other, or one needing the write barrier, goes out of line.
windowed!(writes SetGlobal, [cache: usize], [], |owner, state, base| (value) {
    let cache = &*(cache as *const GlobalCache);
    match cache.hit() {
        // Hash keys of registers holding the environment know a field's type
        // by its epoch. See Note [Field types].
        Some(entry) if !state._G.barrier_pending() && (*entry.cast::<LBoxed<'_, '_>>()).unbox().typeof_() == value.unbox().typeof_() => {
            *entry.cast::<LBoxed<'_, '_>>() = value;
            false
        },
        _ => true,
    }
} rejoin {
    let cache = &*(cache as *const GlobalCache);
    match cache.hit().or_else(|| cache.refill(owner, &state._G)) {
        Some(entry) => {
            let entry = &mut *entry.cast::<LBoxed<'_, '_>>();
            // See Note [Field types].
            if entry.unbox().typeof_() != value.unbox().typeof_() {
                state._G.rw(owner).epoch += 1;
            }
            *entry = value;
            // Last. See Note [Write barriers].
            state._G.barrier_back();
        },
        None => set_global(owner, state, cache, value),
    }
});

/// A store to a global the environment lacks.
fn set_global<'src, 'intern>(owner: &mut Owner, state: &mut RunState<'src, 'intern>, cache: &GlobalCache, value: LBoxed<'src, 'intern>) {
    let key: LCanon<'src, 'intern> = unsafe { core::mem::transmute(cache.key) };
    let mut env = state._G.clone();
    env.set(owner, key.boxed(), value, state.intern);
}

/// GETGLOBAL: `R(A) := Gbl[Kst(Bx)]`, with `k` = Bx. See Note [Global caches].
pub fn emit_getglobal(dest: usize, k: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin + 'static {
    #[coroutine]
    move |mut arg: ResumeArg| {
        let ResumeArg::Cache(cache) = (yield YieldOp::GlobalCache(k)) else { unreachable!() };
        arg = yield YieldOp::ExecWindow(Rc::new(GetGlobal::new(cache as usize, &[dest])));
        yield YieldOp::SetCTypes(vec![(dest, CType::Unknown)]);
        // What's known of the global's value. See Note [Field facts].
        yield YieldOp::LoadGlobal(dest, k);
        arg
    }
}

/// SETGLOBAL: `Gbl[Kst(Bx)] := R(A)`, with `k` = Bx. See Note [Global caches].
pub fn emit_setglobal(src: usize, k: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin + 'static {
    #[coroutine]
    move |mut arg: ResumeArg| {
        // A watched environment trips first. See Note [Watched tables].
        yield YieldOp::Trip(None);
        let ResumeArg::Cache(cache) = (yield YieldOp::GlobalCache(k)) else { unreachable!() };
        // A store to a metamethod moves the environment to a new epoch, as only the
        // generic store does. See Note [Table metatables].
        arg = if (yield YieldOp::IsMetamethod(k)) == ResumeArg::Matched {
            let cache = cache as usize;
            yield YieldOp::Exec(ResidualExec::new("setglobal_index", Rc::new(move |owner, state| {
                let value = state.vals[state.base + src];
                set_global(owner, state, unsafe { &*(cache as *const GlobalCache) }, value);
            })))
        } else {
            yield YieldOp::ExecWindow(Rc::new(SetGlobal::new(cache as usize, &[src])))
        };
        // A register may hold the environment: its hash keys of this global must
        // check the epoch again.
        yield YieldOp::SetKeyHazards(k);
        arg
    }
}

// `GuardDynamic` tests: whether a `CType::Type(LType::Integer)` key, in a register or the
// constant `k`, is in a table's array part. See Note [Dynamic guards].
crate::window::windowed!(reads guard InArray, [], [], |owner, state, base| (table, acc key) {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    integer_slot(key.as_int()) < tab.ro(owner).array.len()
});
crate::window::windowed!(reads guard InArrayK, [k: i32], [], |owner, state, base| (table) {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    integer_slot(k) < tab.ro(owner).array.len()
});
// Whether a value is the boxed `bits`: a watch site's. See Note [Watched tables].
crate::window::windowed!(guard IsValue, [bits: u64], [], |owner, state, base| (value) {
    value.bits() == bits
});
// A frozen table's element, as it was when the load was compiled. The table still holds it while
// the load runs: a store into it trips first, which unpublishes the load. See Note [Frozen tables].
windowed!(LoadFrozen, [bits: u64], [], |owner, state, base| (out dest) {
    *dest = LBoxed::from_bits(bits);
});
// Whether an integer is `k`: a promote's guard. See Note [Promoted values].
crate::window::windowed!(guard EqualsK, [k: i32], [], |owner, state, base| (value) {
    value.as_int() == k
});
// And whether the element there isn't nil.
crate::window::windowed!(reads guard InArrayHeld, [], [], |owner, state, base| (table, key) {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    tab.ro(owner).array.get(integer_slot(key.as_int())).is_some_and(|v| !v.is_nil())
});
crate::window::windowed!(reads guard InArrayHeldK, [k: i32], [], |owner, state, base| (table) {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    tab.ro(owner).array.get(integer_slot(k)).is_some_and(|v| !v.is_nil())
});


/// R(A) := R(B)[RK(C)] for any table, userdata or string and key, through
/// `gettable`; a string's from the strings' table. See Note [String methods]. It writes only R(A): it follows `__index` through tables, running
/// no Lua code.
fn gettable(a: usize, b: usize, c: usize) -> ResidualExec {
    ResidualExec::framed("gettable", Rc::new(move |owner, state| {
        let kc: Cow<'_, LValue<'_, '_>> = match Vm::rk(state.clos.ro(owner).prototype, state.base, &state.vals, c as u16) {
            Ok(c) => Cow::Owned(LValue::from(c)),
            Err(lv) => Cow::Owned(lv.unbox()),
        };
        debug!("gettable {:?}", &kc);
        let val_b = state.vals[state.base + b as usize].unbox();
        state.vals[state.base + a as usize] = match val_b {
            LValue::Table(tab) => tab.index(owner, &LBoxed::box_lvalue(kc.into_owned()), &state.index_key, state.intern),
            LValue::InternedString(_) | LValue::OwnedString(_) => {
                let key = LBoxed::box_lvalue(kc.into_owned());
                state.strings.get(owner, &key, state.intern).unwrap_or(LBoxed::NIL)
            },
            _ => LBoxed::box_lvalue(val_b.gettable(owner, kc, &state.index_key, state.intern)),
        };
    })).writing(&[a])
}

pub fn emit_gettable(a: usize, b: usize, c: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    // R(A) := R(B)[k] from the table's own field, for a string key `k` with bits `key` and hash
    // `hash`. `hint` is the address of a cell holding the index of the pair the field was last
    // found in. Exit 1, with the table in R(A), if the table's own field is nil. See Note
    // [Single-use hash keys].
    windowed!(reads LoadField, [key: u64, hash: u64, hint: usize], [], |owner, state, base| (table, acc out dest) {
        let LValue::Table(tab) = table.unbox() else { unreachable!() };
        let hint = unsafe { &*(hint as *const std::cell::Cell<usize>) };
        match tab.ro(owner).field_at(hint.get(), key) {
            Some(value) => {
                *dest = value;
                false
            },
            None => true,
        }
    } cold {
        let LValue::Table(tab) = table.unbox() else { unreachable!() };
        let hint = unsafe { &*(hint as *const std::cell::Cell<usize>) };
        match tab.ro(owner).field(key, hash) {
            Some((at, value)) => {
                hint.set(at);
                *dest = value;
                0
            },
            None => {
                *dest = table;
                1
            },
        }
    });
    // `LoadField` of a table expected to lack the key: exit 0, with the table in R(A), if its own
    // field is nil, and exit 1 with the field otherwise.
    windowed!(reads select LoadLacking, [key: u64, hash: u64], [], |owner, state, base| (table, acc out dest) {
        let LValue::Table(tab) = table.unbox() else { unreachable!() };
        match tab.ro(owner).field(key, hash) {
            Some((_, value)) => {
                *dest = value;
                1
            },
            None => {
                *dest = table;
                0
            },
        }
    });
    // R(A) := R(A)[k] down the `__index` chain of the table in R(A), which lacks its own field
    // `k`. `index` is the address of a cell holding where `__index` was last found in the
    // metatable's hash part, and `field` of one holding where `k` was last found in that
    // `__index` table's.
    windowed!(reads LoadIndexed, [key: u64, hash: u64, index: usize, field: usize], [], |owner, state, base| (table, acc out dest) {
        let LValue::Table(tab) = table.unbox() else { unreachable!() };
        let (index, field) = unsafe { (&*(index as *const std::cell::Cell<usize>), &*(field as *const std::cell::Cell<usize>)) };
        let found = tab.ro(owner).metatable.as_ref()
            .and_then(|meta| meta.ro(owner).hash.get_index(index.get()).filter(|(k, _)| **k == state.index_key).map(|(_, value)| *value))
            .and_then(|value| value.as_table())
            .and_then(|next| next.ro(owner).field_at(field.get(), key));
        match found {
            Some(value) => {
                *dest = value;
                false
            },
            None => true,
        }
    } rejoin {
        let LValue::Table(tab) = table.unbox() else { unreachable!() };
        let (index, field) = unsafe { (&*(index as *const std::cell::Cell<usize>), &*(field as *const std::cell::Cell<usize>)) };
        if let Some(at) = tab.ro(owner).metatable.as_ref().and_then(|meta| meta.ro(owner).hash.get_index_of(&state.index_key)) {
            index.set(at);
        }
        *dest = match tab.index_table(owner, &state.index_key) {
            Some(next) => match next.ro(owner).field(key, hash) {
                Some((at, value)) => {
                    field.set(at);
                    value
                },
                None => next.index(owner, &LBoxed::from_bits(key), &state.index_key, state.intern),
            },
            None => LBoxed::NIL,
        };
    });
    #[coroutine]
    move |mut arg: ResumeArg| {
        let table = (yield YieldOp::Guard(b, LType::Table)) == ResumeArg::Matched;
        // A userdata's fields are its `__index` table's. See Note [Userdata fields].
        if !table && (yield YieldOp::Guard(b, LType::Userdata)) != ResumeArg::Matched {
            // A string's fields are the strings' table's: a constant string key's
            // through a cache. See Note [String methods].
            if (yield YieldOp::Guard(b, LType::String)) == ResumeArg::Matched {
                let constant = c & 0x100 != 0 && (yield YieldOp::TypeofK(c & 0xff)) == ResumeArg::Type(CType::Type(LType::String));
                arg = if constant {
                    let ResumeArg::Cache(cache) = (yield YieldOp::GlobalCache(c & 0xff)) else { unreachable!() };
                    yield YieldOp::ExecWindow(Rc::new(GetStringMethod::new(cache as usize, &[a])))
                } else {
                    yield YieldOp::Exec(gettable(a, b, c))
                };
                yield YieldOp::SetCTypes(vec![(a, CType::Unknown)]);
                return arg;
            }
            let have = yield YieldOp::Typeof(b);
            arg = yield YieldOp::Exec(ResidualExec::new("gettable_meta", Rc::new(move |owner, state| {
                panic!("gettable_meta {:?} {:?} {:?}", &state.vals, &state.vals[state.base + b], have)
            })));
            yield YieldOp::SetCTypes(vec![(a, CType::Unknown)]);
            return arg;
        }
        if table && let ResumeArg::Element(bits, ctype, constant) = (yield YieldOp::FrozenElement(b, c)) {
            arg = yield YieldOp::ExecWindow(Rc::new(LoadFrozen::new(bits, &[a])));
            yield YieldOp::Discovered(a, bits, ctype, constant);
            return arg;
        }
        // Object shape specialization
        arg = yield YieldOp::HashKey(b, c, true);
        if let ResumeArg::HashRef(hc, _) = arg {
            arg = yield YieldOp::ExecWindow(Rc::new(GetTableHref::new(hc.0, &[a])));
            // Its type: the hash key's, or found out. See Note [Field types].
            yield YieldOp::FieldType(a, hc);
        } else if arg == ResumeArg::FieldLoad {
            // A field load with no hash key. See Note [Single-use hash keys].
            let ResumeArg::Field(lacked, key, hash) = (yield YieldOp::FieldKey(b, c)) else { unreachable!() };
            let lacks = if lacked {
                (yield YieldOp::OptimisticExec(Rc::new(LoadLacking::new(key, hash, &[b, a])))) == ResumeArg::Matched
            } else {
                let ResumeArg::Hint(hint) = (yield YieldOp::Hint(0)) else { unreachable!() };
                (yield YieldOp::OptimisticExec(Rc::new(LoadField::new(key, hash, hint as usize, &[b, a])))) == ResumeArg::Failed
            };
            if lacks {
                let ResumeArg::Hint(index) = (yield YieldOp::Hint(1)) else { unreachable!() };
                let ResumeArg::Hint(field) = (yield YieldOp::Hint(2)) else { unreachable!() };
                arg = yield YieldOp::ExecWindow(Rc::new(LoadIndexed::new(key, hash, index as usize, field as usize, &[a, a])));
            }
            yield YieldOp::SetCTypes(vec![(a, CType::Unknown)]);
        } else if !table {
            arg = yield YieldOp::Exec(gettable(a, b, c));
            yield YieldOp::SetCTypes(vec![(a, CType::Unknown)]);
        } else {
            // An integer key in the array part, potentially from a constant `k`. See Note [Dynamic guards].
            // A double key an i32 holds exactly, narrowed. See Note [Narrowing].
            if c & 0x100 == 0 {
                yield YieldOp::Narrow(c);
            }
            let integer = match yield YieldOp::GuardCType(c, CType::Type(LType::Integer)) {
                ResumeArg::MatchedConst(k) => {
                    let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(k)) else { unreachable!() };
                    Some(Some(k))
                },
                ResumeArg::Matched => Some(None),
                _ => None,
            };
            // Where the table is, asked before a load into its register overwrites it.
            let ResumeArg::Subject(table_subject) = (yield YieldOp::Subject(b)) else { unreachable!() };
            // A nil element of a table with a metatable is its `__index`'s: an array
            // of a kind that isn't nil holds none. See Note [Table metatables].
            let holds = matches!(yield YieldOp::ArrayKind(b), ResumeArg::Type(CType::Type(t)) if t != LType::Nil);
            // A nil element looks the key up again, in the table and key the load read;
            // a load into either's register has overwritten it by then. So that load,
            // unless the array holds no nil, tests the element there isn't nil in
            // place of only that it's in the array part, and is plain past the test.
            let overwrites = a == b || (c & 0x100 == 0 && a == c);
            let held = overwrites && !holds;
            let in_array = match integer {
                Some(Some(k)) if held => yield YieldOp::GuardDynamic(Rc::new(InArrayHeldK::new(k, &[b]))),
                Some(None) if held => yield YieldOp::GuardDynamic(Rc::new(InArrayHeld::new(&[b, c]))),
                Some(Some(k)) => yield YieldOp::GuardDynamic(Rc::new(InArrayK::new(k, &[b]))),
                Some(None) => yield YieldOp::GuardDynamic(Rc::new(InArray::new(&[b, c]))),
                None => yield YieldOp::Decided(false),
            };
            let chains = !(in_array == ResumeArg::Matched && (holds || held));
            windowed!(reads GetTableArray, [k: i32], [], |owner, state, base| (table, acc out dest) {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                *dest = tab.ro(owner).array[integer_slot(k)];
            });
            windowed!(reads GetTableInteger, [], [], |owner, state, base| (table, acc key, acc out dest) {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                *dest = tab.ro(owner).array[integer_slot(key.as_int())];
            });
            // A load that may find nil takes its cold path on nil, the way on from
            // which looks the key up down the chain. See Note [Optimistic ops].
            windowed!(reads GetTableArrayChain, [k: i32], [], |owner, state, base| (table, acc out dest) {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                *dest = tab.ro(owner).array[integer_slot(k)];
                dest.is_nil()
            } cold {
                1
            });
            windowed!(reads GetTableIntegerChain, [], [], |owner, state, base| (table, acc key, acc out dest) {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                *dest = tab.ro(owner).array[integer_slot(key.as_int())];
                dest.is_nil()
            } cold {
                1
            });
            // The key of a load in the array part: a constant, or none for the key's register. Its
            // ops are made as they are yielded, never kept across a yield: a clone of this
            // coroutine clones what it kept there even moved out of, which may be an op nothing
            // else holds by then.
            let key = match (integer, &in_array) {
                (Some(key), ResumeArg::Matched) => Some(key),
                _ => None,
            };
            if let Some(key) = key {
                // As one step each way, as the nil test is. See Note [Subblocks].
                if !chains {
                    yield YieldOp::Decided(true);
                    arg = yield YieldOp::ExecWindow(match key {
                        Some(k) => Rc::new(GetTableArray::new(k, &[b, a])),
                        None => Rc::new(GetTableInteger::new(&[b, c, a])),
                    });
                } else if (yield YieldOp::OptimisticExec(match key {
                    Some(k) => Rc::new(GetTableArrayChain::new(k, &[b, a])),
                    None => Rc::new(GetTableIntegerChain::new(&[b, c, a])),
                })) != ResumeArg::Matched {
                    arg = yield YieldOp::Exec(gettable(a, b, c));
                    yield YieldOp::SetCTypes(vec![(a, CType::Unknown)]);
                    return arg;
                }
                yield YieldOp::ArrayType(a, table_subject);
            } else {
                // Any other key: through `gettable`.
                arg = yield YieldOp::Exec(gettable(a, b, c));
                yield YieldOp::SetCTypes(vec![(a, CType::Unknown)]);
            }
        }
        arg
    }
}

/// What a store through a hash key's witness does to its field's type, which
/// the context knows as the hash key's type (`known_type`). See Note [Hash
/// witnesses].
#[derive(Debug, Clone, Copy, PartialEq, Eq, core::marker::ConstParamTy)]
pub enum Retype {
    /// The value has the field's known type.
    Same,
    /// The value has another known type, which becomes the field's: the table
    /// moves to a new epoch, and the witness with it.
    Known,
    /// The value's type is unknown, and the field keeps its known type
    /// (`UpdateHashRef`): the table moves to a new epoch but the witness
    /// doesn't, so the next access checks the field's type (`HashGuard`).
    Unknown,
}

/// Widen `tab`'s kind for a store of `value`, as `W` says.
#[inline(always)]
fn store_kind<'src, 'intern, const W: Widen>(owner: &mut Owner, tab: &Tc<Table<'src, 'intern>>, value: LBoxed<'src, 'intern>) {
    tab.rw(owner).widen_by(W, value);
}

/// Store `value` into `tab`'s array part at `slot`, widening its kind as `W`
/// says. A value that `MAY_BE_NIL` and is nil drops the nils ending the array,
/// and past its end stores nothing (so the store repeats safely, as
/// `check_windows` repeats it). See Note [Array length].
#[inline(always)]
fn store_array<'src, 'intern, const W: Widen, const MAY_BE_NIL: bool>(owner: &mut Owner, tab: &Tc<Table<'src, 'intern>>, slot: usize, value: LBoxed<'src, 'intern>) {
    if MAY_BE_NIL && value.is_nil() {
        if slot < tab.ro(owner).array.len() {
            // Nil itself rather than `value`, which `is_nil` leaves unknown, so its
            // kind is known here.
            tab.rw(owner).array[slot] = LBoxed::NIL;
            store_kind::<W>(owner, tab, LBoxed::NIL);
            tab.rw(owner).trim();
        }
        return;
    }
    tab.rw(owner).array[slot] = value;
    store_kind::<W>(owner, tab, value);
}

/// `$make!` of the const `Widen` that `$how` is.
macro_rules! with_widen {
    ($how:expr, $make:ident) => {
        match $how {
            Widen::No => $make!({ Widen::No }),
            Widen::Decode => $make!({ Widen::Decode }),
            Widen::Bit(LType::Nil) => $make!({ Widen::Bit(LType::Nil) }),
            Widen::Bit(LType::Bool) => $make!({ Widen::Bit(LType::Bool) }),
            Widen::Bit(LType::String) => $make!({ Widen::Bit(LType::String) }),
            Widen::Bit(LType::Closure) => $make!({ Widen::Bit(LType::Closure) }),
            Widen::Bit(LType::Table) => $make!({ Widen::Bit(LType::Table) }),
            Widen::Bit(LType::Integer) => $make!({ Widen::Bit(LType::Integer) }),
            Widen::Bit(LType::Double) => $make!({ Widen::Bit(LType::Double) }),
            Widen::Bit(LType::Userdata) => $make!({ Widen::Bit(LType::Userdata) }),
        }
    };
}

/// How storing a value of type `new_type` changes a field known as `htype`. A
/// field whose type isn't known yet is never `Same`: its value may have any
/// type. See Note [Field types].
fn retype(new_type: Option<LType>, htype: &CType) -> Retype {
    match new_type {
        Some(new_type) if *htype == CType::Type(new_type) => Retype::Same,
        None => Retype::Unknown,
        Some(_) => Retype::Known,
    }
}

/// The representations a field of type `htype` may hold, as `LType::bit`s.
fn holds_bits(htype: &CType) -> u8 {
    match htype {
        CType::Type(t) => t.bit(),
        CType::Number => LType::Integer.bit() | LType::Double.bit(),
        _ => u8::MAX,
    }
}

/// Store through `href`'s witness into `tab`, bumping the table's epoch if the
/// field's type changes (see `Retype`), and leaving its write barrier to the
/// caller, after it. `expected` is the representations the field holds, as `holds_bits`.
fn store_field<'src, 'intern>(owner: &mut Owner, state: &mut RunState<'src, 'intern>, tab: &Tc<Table<'src, 'intern>>, value: LBoxed<'src, 'intern>, href: u8, expected: u8, retype: Retype) {
    let hidx = state.witness_base + href as usize;
    let witness = state.hash_witnesses[hidx];
    debug!("settable_href with {:?} {:?}", &witness, expected);
    // See Note [Hash witnesses].
    let val1 = unsafe { &mut *witness.value.cast::<LBoxed<'src, 'intern>>() };
    debug!("settable_href {:?} {:?}", &val1, expected);
    #[cfg(debug_assertions)]
    assert!(expected & val1.unbox().typeof_().bit() != 0);
    *val1 = value;
    match retype {
        Retype::Same => {}
        Retype::Known => {
            tab.rw(owner).epoch += 1;
            state.hash_witnesses[hidx].epoch = tab.rw(owner).epoch;
        }
        Retype::Unknown => tab.rw(owner).epoch += 1,
    }
}

// Store through a hash key's witness into a register's table.
// With `DOUBLE`, an integer value is stored as a double: into a field that has held both,
// which then holds doubles. See Note [Widening].
windowed!(writes SetTableHref, [href: u8, expected: u8], [RETYPE: Retype, DOUBLE: bool], |owner, state, base| (table, value) {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    let value = if DOUBLE && value.is_int() { LBoxed::from_double(value.as_int() as f64) } else { value };
    store_field(owner, state, &tab, value, href, expected, RETYPE);
    // Last. See Note [Write barriers].
    tab.barrier_pending()
} rejoin {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    tab.barrier_slow();
});
windowed!(writes SetTableHrefK, [href: u8, expected: u8, value: u64], [RETYPE: Retype], |owner, state, base| (table) {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    // A constant's value lives as long as its prototype.
    let value = LBoxed::from_bits(value);
    store_field(owner, state, &tab, value, href, expected, RETYPE);
    // Last. See Note [Write barriers].
    tab.barrier_pending()
} rejoin {
    let LValue::Table(tab) = table.unbox() else { unreachable!() };
    tab.barrier_slow();
});

pub fn emit_settable(a: usize, b: usize, c: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::Guard(a, LType::Table);
        // A watched table trips first. See Note [Watched tables].
        if arg == ResumeArg::Matched {
            yield YieldOp::Trip(Some(a));
        }
        if arg != ResumeArg::Matched {
            arg = yield YieldOp::Exec(ResidualExec::framed("settable_meta", Rc::new(move |owner, state| {
                let key: LValue = match Vm::rk(state.clos.ro(owner).prototype, state.base, &state.vals, b as u16) {
                    Ok(b) => LValue::from(b),
                    Err(lv) => lv.unbox(),
                };
                // The debugging key `closure.__jit = ...` (feature `magic`): the
                // closure's entry blocks compile when next entered. See
                // `Specializer::force_jit`.
                match (state.vals[state.base + a].unbox(), key) {
                    #[cfg(feature = "magic")]
                    (LValue::LClosure(lc), LValue::InternedString(key)) if key.as_bytes() == b"__jit" => {
                        state.force_jit.push(lc.ro(owner).prototype);
                    },
                    _ => panic!("settable_meta {:?}", &state.vals),
                }
            })));
            arg = yield YieldOp::SetHazards(None, None);
            return arg;
        }
        // An integer key in the array part. Potentially from a constant (`k`).
        // See Note [Dynamic guards].
        // A double key an i32 holds exactly, narrowed. See Note [Narrowing].
        if b & 0x100 == 0 {
            yield YieldOp::Narrow(b);
        }
        let integer = match yield YieldOp::GuardCType(b, CType::Type(LType::Integer)) {
            ResumeArg::MatchedConst(k) => {
                let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(k)) else { unreachable!() };
                Some(Some(k))
            },
            ResumeArg::Matched => Some(None),
            _ => None,
        };
        // A whole constant stored at an integer key, into the array part or appended to it, is
        // stored in the integer encoding, as it is loaded, unless the array is known to hold
        // doubles: then a constant is stored in the double encoding, and a slot a fact says holds
        // one is widened first. See Note [Widening].
        let doubles = integer.is_some() && (yield YieldOp::ArrayKind(a)) == ResumeArg::Type(CType::Type(LType::Double));
        let narrowed = if integer.is_some() && !doubles && c & 0x100 != 0 && (yield YieldOp::IntegralK(c & 0xff)) == ResumeArg::Matched {
            let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(c & 0xff)) else { unreachable!() };
            Some(k)
        } else {
            None
        };
        if doubles && c & 0x100 == 0 {
            yield YieldOp::WidenConstant(c);
        }
        // Into an array part known to hold integers, any double an i32 holds exactly is
        // narrowed, so it keeps its kind. See Note [Narrowing].
        // Its type found out first: a value of unknown type isn't narrowed.
        if integer.is_some() && c & 0x100 == 0 && (yield YieldOp::ArrayKind(a)) == ResumeArg::Type(CType::Type(LType::Integer)) {
            yield YieldOp::GuardCType(c, CType::Number);
            yield YieldOp::Narrow(c);
        }
        let in_array = match integer {
            Some(Some(k)) => yield YieldOp::GuardDynamic(Rc::new(InArrayK::new(k, &[a]))),
            Some(None) => yield YieldOp::GuardDynamic(Rc::new(InArray::new(&[a, b]))),
            None => yield YieldOp::Decided(false),
        };
        // A constant value's boxed value is the op's hole.
        let constant = if c & 0x100 != 0 && matches!(in_array, ResumeArg::Matched) {
            if let Some(k) = narrowed {
                Some(LBoxed::from_int(k).bits())
            } else {
                let ResumeArg::Boxed(bits) = (yield YieldOp::BoxedK(c & 0xff)) else { unreachable!() };
                Some(bits)
            }
        } else {
            None
        };
        // Counts the store about to be emitted in `PerfCounters::$counters` by
        // what's known of the value's type.
        #[cfg(feature = "store_types")]
        macro_rules! count_store {
            ($counters:ident) => {
                let ResumeArg::Type(t) = (yield YieldOp::TypeofRk(c)) else { unreachable!() };
                let known = match t { CType::Unknown => 0, CType::Number => 1, _ => 2 };
                yield YieldOp::Exec(ResidualExec::new("count_store", Rc::new(move |owner, state| {
                    state.counters.$counters[known].increment();
                })));
            };
        }
        #[cfg(not(feature = "store_types"))]
        macro_rules! count_store {
            ($counters:ident) => {};
        }
        if let (Some(_), ResumeArg::Matched) = (integer, &in_array) {
            count_store!(array_stores);
        }
        // The stored value's representation, which widens the array's kind: found
        // out by the store if the context doesn't know it (`None`). See Note
        // [Array kinds].
        let ResumeArg::Type(stored) = (yield YieldOp::TypeofRk(c)) else { unreachable!() };
        let stored = if narrowed.is_some() { Some(LType::Integer) } else { stored.as_ltype() };
        // A value of the array's known kind keeps it, and so does one of its
        // elements: the store needn't widen it, and an element changes no kind.
        let own = c & 0x100 == 0 && (yield YieldOp::IsElementOf(c, a)) == ResumeArg::Matched;
        // A mixed array stays mixed whatever is stored into it.
        let known = yield YieldOp::ArrayKind(a);
        let widen = !(own
            || known == ResumeArg::Type(CType::Unknown)
            || stored.is_some_and(|stored| known == ResumeArg::Type(CType::Type(stored))));
        // Whether the value may be nil, which may shorten the array part. See
        // Note [Array length].
        let nil = matches!(stored, Some(LType::Nil) | None);
        // How the store widens the array's kind: not at all, by the value's
        // representation, known here, or by the value's found out.
        let how = match (widen, stored) {
            (false, _) => Widen::No,
            (true, None) => Widen::Decode,
            (true, Some(stored)) => Widen::Bit(stored),
        };
        if let (Some(Some(k)), ResumeArg::Matched) = (integer, &in_array) {
            windowed!(writes SetTableArray, [k: i32], [W: Widen, N: bool], |owner, state, base| (table, acc value) {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                store_array::<W, N>(owner, &tab, integer_slot(k), value);
                // Last. See Note [Write barriers].
                tab.barrier_pending()
            } rejoin {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                tab.barrier_slow();
            });
            windowed!(writes SetTableArrayK, [k: i32, value: u64], [W: Widen, N: bool], |owner, state, base| (table) {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                // A constant's value lives as long as its prototype.
                let value = LBoxed::from_bits(value);
                store_array::<W, N>(owner, &tab, integer_slot(k), value);
                // Last. See Note [Write barriers].
                tab.barrier_pending()
            } rejoin {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                tab.barrier_slow();
            });
            arg = yield YieldOp::ExecWindow(match constant {
                None => {
                    macro_rules! make { ($W:tt) => { if nil { Rc::new(SetTableArray::<$W, true>::new(k, &[a, c])) as Rc<dyn Window> } else { Rc::new(SetTableArray::<$W, false>::new(k, &[a, c])) as Rc<dyn Window> } } }
                    with_widen!(how, make)
                }
                Some(value) => {
                    macro_rules! make { ($W:tt) => { if nil { Rc::new(SetTableArrayK::<$W, true>::new(k, value, &[a])) as Rc<dyn Window> } else { Rc::new(SetTableArrayK::<$W, false>::new(k, value, &[a])) as Rc<dyn Window> } } }
                    with_widen!(how, make)
                }
            });
            // A store that widens no kind falsifies no table's: its own keeps its kind, and a
            // table of another known kind isn't the one stored into. See Note [Array kinds].
            if widen {
                yield YieldOp::Effect(Effect::ArrayStore(stored));
            }
        } else if let (Some(None), ResumeArg::Matched) = (integer, &in_array) {
            windowed!(writes SetTableInteger, [], [W: Widen, N: bool], |owner, state, base| (table, key, acc value) {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                store_array::<W, N>(owner, &tab, integer_slot(key.as_int()), value);
                // Last. See Note [Write barriers].
                tab.barrier_pending()
            } rejoin {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                tab.barrier_slow();
            });
            windowed!(writes SetTableIntegerK, [value: u64], [W: Widen, N: bool], |owner, state, base| (table, key) {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                // A constant's value lives as long as its prototype.
                let value = LBoxed::from_bits(value);
                store_array::<W, N>(owner, &tab, integer_slot(key.as_int()), value);
                // Last. See Note [Write barriers].
                tab.barrier_pending()
            } rejoin {
                let LValue::Table(tab) = table.unbox() else { unreachable!() };
                tab.barrier_slow();
            });
            arg = yield YieldOp::ExecWindow(match constant {
                None => {
                    macro_rules! make { ($W:tt) => { if nil { Rc::new(SetTableInteger::<$W, true>::new(&[a, b, c])) as Rc<dyn Window> } else { Rc::new(SetTableInteger::<$W, false>::new(&[a, b, c])) as Rc<dyn Window> } } }
                    with_widen!(how, make)
                }
                Some(value) => {
                    macro_rules! make { ($W:tt) => { if nil { Rc::new(SetTableIntegerK::<$W, true>::new(value, &[a, b])) as Rc<dyn Window> } else { Rc::new(SetTableIntegerK::<$W, false>::new(value, &[a, b])) as Rc<dyn Window> } } }
                    with_widen!(how, make)
                }
            });
            // A store that widens no kind falsifies no table's: its own keeps its kind, and a
            // table of another known kind isn't the one stored into. See Note [Array kinds].
            if widen {
                yield YieldOp::Effect(Effect::ArrayStore(stored));
            }
        } else if let ResumeArg::Matched | ResumeArg::MatchedConst(_) = (yield YieldOp::GuardCType(b, CType::Number)) {
            // Any other number key, or one past the array part: through `set`.
            count_store!(array_stores);
            // A closure for each way of widening, which it knows as a constant.
            macro_rules! make {
                ($W:tt) => {
                    ResidualExec::framed("settable_array", Rc::new(move |owner, state| {
                        let kb: LValue = match Vm::rk(state.clos.ro(owner).prototype, state.base, &state.vals, b as u16) {
                            Ok(b) => LValue::from(b),
                            Err(lv) => lv.unbox(),
                        };
                        let Some(kb) = kb.as_f64() else { unreachable!() };
                        let kc: LBoxed = match (narrowed, Vm::rk(state.clos.ro(owner).prototype, state.base, &state.vals, c as u16)) {
                            (Some(k), _) => LBoxed::from_int(k),
                            (None, Ok(c)) => LBoxed::from(c),
                            (None, Err(lv)) => *lv,
                        };
                        let LValue::Table(mut t) = state.vals[state.base + a].unbox() else { unreachable!() };
                        t.set_widening::<$W>(owner, LBoxed::from_number(kb), kc, state.intern);
                    })).writing(&[])
                };
            }
            arg = yield YieldOp::Exec(with_widen!(how, make));
            // See Note [Call effects].
            yield YieldOp::Effect(Effect::ArrayStore(stored));
        } else {
            // Hash part set
            arg = yield YieldOp::HashKey(a, b, false);
            if let ResumeArg::HashRef(hb, htype) = arg {
                count_store!(field_stores);
                // A whole constant stored into a field known to hold integers is stored as one, so
                // the field keeps its type. See Note [Widening].
                // A field that has held doubles holds doubles. See Note [Widening].
                let doubles = matches!(htype, CType::Type(LType::Double) | CType::Number);
                let whole = if c & 0x100 != 0 && !doubles && (yield YieldOp::IntegralK(c & 0xff)) == ResumeArg::Matched {
                    let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(c & 0xff)) else { unreachable!() };
                    Some(k)
                } else {
                    None
                };
                let ResumeArg::Type(value_type) = (yield YieldOp::TypeofRk(c)) else { unreachable!() };
                // A number stored into a field that has held both encodings goes in as a double.
                let to_double = c & 0x100 == 0 && htype == CType::Number && matches!(value_type, CType::Number | CType::Type(LType::Integer));
                let new_type = if whole.is_some() { Some(LType::Integer) } else if to_double { Some(LType::Double) } else { value_type.as_ltype() };
                // A store to a metamethod moves the table to a new epoch, whatever it
                // stores. See Note [Table metatables].
                let index = b & 0x100 != 0 && (yield YieldOp::IsMetamethod(b & 0xff)) == ResumeArg::Matched;
                let retype = match retype(new_type, &htype) {
                    Retype::Same if index => Retype::Known,
                    retype => retype,
                };
                let expected = holds_bits(&htype);
                if c & 0x100 == 0 {
                    arg = yield YieldOp::ExecWindow(match retype {
                        Retype::Same => Rc::new(SetTableHref::<{ Retype::Same }, false>::new(hb.0, expected, &[a, c])) as Rc<dyn Window>,
                        Retype::Known if to_double => Rc::new(SetTableHref::<{ Retype::Known }, true>::new(hb.0, expected, &[a, c])),
                        Retype::Known => Rc::new(SetTableHref::<{ Retype::Known }, false>::new(hb.0, expected, &[a, c])),
                        Retype::Unknown => Rc::new(SetTableHref::<{ Retype::Unknown }, false>::new(hb.0, expected, &[a, c])),
                    });
                } else {
                    let value = match whole {
                        Some(k) => LBoxed::from_int(k).bits(),
                        None => {
                            let ResumeArg::Boxed(bits) = (yield YieldOp::BoxedK(c & 0xff)) else { unreachable!() };
                            bits
                        }
                    };
                    arg = yield YieldOp::ExecWindow(match retype {
                        Retype::Same => Rc::new(SetTableHrefK::<{ Retype::Same }>::new(hb.0, expected, value, &[a])) as Rc<dyn Window>,
                        Retype::Known => Rc::new(SetTableHrefK::<{ Retype::Known }>::new(hb.0, expected, value, &[a])),
                        Retype::Unknown => unreachable!("a constant of unknown type"),
                    });
                }
                arg = match retype {
                    Retype::Same => yield YieldOp::SetHazards(Some(a), Some(hb)),
                    // The table moves to a new epoch: the hash key's known type
                    // is the value's, if known. This also sets hazards.
                    Retype::Known | Retype::Unknown => yield YieldOp::UpdateHashRef(hb, new_type),
                };
            } else {
                // A whole constant into a field not known to hold doubles is an integer. See Note
                // [Widening].
                let whole = if c & 0x100 != 0 && (yield YieldOp::IntegralK(c & 0xff)) == ResumeArg::Matched {
                    let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(c & 0xff)) else { unreachable!() };
                    Some(k)
                } else {
                    None
                };
                arg = yield YieldOp::Exec(ResidualExec::framed("settable_hash", Rc::new(move |owner, state| {
                    let kb: LBoxed = match Vm::rk(state.clos.ro(owner).prototype, state.base, &state.vals, b as u16) {
                        Ok(b) => LBoxed::from(b),
                        Err(lv) => *lv,
                    };
                    let kb = LCanon::new(kb, state.intern);
                    let kc: LBoxed = match (whole, Vm::rk(state.clos.ro(owner).prototype, state.base, &state.vals, c as u16)) {
                        (Some(k), _) => LBoxed::from_int(k),
                        (None, Ok(c)) => LBoxed::from(c),
                        (None, Err(lv)) => *lv,
                    };
                    let LValue::Table(t) = state.vals[state.base + a].unbox() else { unreachable!() };
                    // A field's type is a number's encoding. See Note [Field types].
                    let kc_type = kc.unbox().typeof_();
                    let metamethod = crate::vm::is_metamethod(kb.boxed());
                    if let Some(existing) = t.rw(owner).insert_hash(kb, kc) {
                        info!("settable_hash with existing key {:?} {:?}", &existing, kc);
                        // See Note [Table metatables].
                        if existing.unbox().typeof_() != kc_type || metamethod {
                            t.rw(owner).epoch += 1;
                        }
                    } else {
                        // Set new key, which implies keys that previously chained through the
                        // metatable or resolved to nil are invalidated.
                        t.rw(owner).epoch += 1;
                    }
                    // Last. See Note [Write barriers].
                    t.barrier_back();
                })).writing(&[]));
                arg = yield YieldOp::SetHazards(None, None);
            }
        }
        arg
    }
}

pub fn emit_newtable(a: usize, b: usize, c: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::Exec(ResidualExec::new("newtable", Rc::new(move |owner, state| {
            // TODO: properly decode the "floating point byte" size hints instead
            state.vals[state.base + a as usize] = LBoxed::box_lvalue(LValue::Table(Tc::new(Table::new(b as usize, c as usize))));
        })).writing(&[a]));
        yield YieldOp::SetTypes(vec![(a, LType::Table)]);
        yield YieldOp::Created(a);
        yield YieldOp::CollectGarbage;
        arg
    }
}

pub fn emit_setlist(a: usize, b: usize, c: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        // We don't need to guard on LType::Table, because this instruction is only ever used for
        // table initialization, which means it is definitely a table and doesn't e.g. have a
        // metatable we have to chain to.
        arg = yield YieldOp::Exec(ResidualExec::framed("setlist", Rc::new(move |owner, state| {
            match state.vals[state.base + a as usize].unbox() {
                LValue::Table(tab) => {
                    assert_ne!(c, 0);
                    tab.barrier_back();
                    let start = state.base + a as usize + 1;
                    let end = if b == 0 { state.top } else { start + b as usize };
                    // The first batch replaces the whole array part: its kind is
                    // its values', as are a later batch's added.
                    let mut kind = if c == 1 { 0 } else { tab.ro(owner).kind };
                    let src = state.vals[start..end].iter().map(|v| {
                        kind |= v.representation().bit();
                        *v
                    });
                    tab.rw(owner).array.splice(
                        (c as usize-1)*50..,
                        src
                    ).for_each(drop);
                    tab.rw(owner).kind = kind;
                    // See Note [Array length].
                    tab.rw(owner).trim();
                },
                _ => unreachable!(),
            };
        })).writing(&[]));
        yield YieldOp::SetTypes(vec![(a, LType::Table)]);
        // See Note [Call effects].
        yield YieldOp::Effect(Effect::ArrayStore(None));
        arg
    }
}

/// A numeric operand as a double, decoded from the integer encoding if `INT`.
/// See Note [Integers].
#[inline(always)]
unsafe fn number<'src, 'intern, const INT: bool>(v: LBoxed<'src, 'intern>, tag: u64) -> f64 {
    if INT {
        (unsafe { v.as_int() }) as f64
    } else {
        unsafe { v.as_double_tagged(tag) }
    }
}

/// The double op `OP` on `l` and `r`.
#[inline(always)]
unsafe fn arith_value<const OP: Opcode>(l: f64, r: f64) -> f64 {
    match OP {
        Opcode::ADD => l + r,
        Opcode::SUB => l - r,
        Opcode::MUL => l * r,
        Opcode::DIV => l / r,
        Opcode::MOD => crate::vm::lua_mod(l, r),
        Opcode::POW => l.powf(r),
        _ => unsafe { core::hint::unreachable_unchecked() },
    }
}

/// The double op `OP` on `l` and `r`, boxed. See Note [Arithmetic NaNs].
#[inline(always)]
unsafe fn arith<'src, 'intern, const OP: Opcode>(l: f64, r: f64, tag: u64) -> LBoxed<'src, 'intern> {
    unsafe { LBoxed::from_arith_tagged(arith_value::<OP>(l, r), tag) }
}

/// An integer op's result that doesn't fit the integer encoding, from its cold
/// path: the double op's, with a NaN canonical. Run by the interpreter, the cold
/// path is inlined after the test that failed, and LLVM may fold a NaN result
/// to its own constant, where the cold stencil computes x86's default NaN.
#[inline(always)]
unsafe fn overflowed<'src, 'intern, const OP: Opcode>(l: i32, r: i32) -> LBoxed<'src, 'intern> {
    LBoxed::from_double(unsafe { arith_value::<OP>(l as f64, r as f64) })
}

/// The integer op `OP`'s result, if it fits the integer encoding: it must be in
/// range, and neither -0 nor NaN. See Note [Integers].
#[inline(always)]
/// Whether `opcode`'s integer op on `l` and `r` gives an integer, as its hot path does.
fn integer_fits(opcode: Opcode, l: i32, r: i32) -> bool {
    match opcode {
        Opcode::ADD => integer_op::<{ Opcode::ADD }>(l, r).is_some(),
        Opcode::SUB => integer_op::<{ Opcode::SUB }>(l, r).is_some(),
        Opcode::MUL => integer_op::<{ Opcode::MUL }>(l, r).is_some(),
        Opcode::MOD => integer_op::<{ Opcode::MOD }>(l, r).is_some(),
        _ => unreachable!("an integer op of {opcode:?}"),
    }
}

fn integer_op<const OP: Opcode>(l: i32, r: i32) -> Option<i32> {
    match OP {
        Opcode::ADD => l.checked_add(r),
        Opcode::SUB => l.checked_sub(r),
        // Zero times a negative number is -0.
        Opcode::MUL => l.checked_mul(r).filter(|&p| p != 0 || (l | r) >= 0),
        // Floored, as `lua_mod`. By zero, it is NaN.
        Opcode::MOD => (r != 0).then(|| {
            let m = l.wrapping_rem(r);
            if m != 0 && (m ^ r) < 0 { m + r } else { m }
        }),
        _ => unsafe { core::hint::unreachable_unchecked() },
    }
}

// The double ops on registers, `LI`/`RI` if in the integer encoding, and
// constants, `k` their value. Unchecked, so that no panic path follows the
// stencil's `become` and the copy can slice it off.
crate::window::windowed!(NumericRR, [], [OP: Opcode, LI: bool, RI: bool], |owner, state, base, tag| (lhs, rhs, out dest) {
    *dest = arith::<OP>(number::<LI>(lhs, tag), number::<RI>(rhs, tag), tag);
});
crate::window::windowed!(NumericKR, [k: f64], [OP: Opcode, RI: bool], |owner, state, base, tag| (rhs, tied out dest) {
    *dest = arith::<OP>(k, number::<RI>(rhs, tag), tag);
});
crate::window::windowed!(NumericRK, [k: f64], [OP: Opcode, LI: bool], |owner, state, base, tag| (lhs, tied out dest) {
    *dest = arith::<OP>(number::<LI>(lhs, tag), k, tag);
});

// Twins of the double ops on doubles, taking and giving them unboxed. See Note
// [Unboxed doubles].
crate::window::windowed!(NumericRRX, [], [OP: Opcode], |owner, state, base| (f64 lhs, f64 rhs, out f64 dest) {
    *dest = arith_value::<OP>(lhs, rhs);
});
crate::window::windowed!(NumericKRX, [k: f64], [OP: Opcode], |owner, state, base| (f64 rhs, tied out f64 dest) {
    *dest = arith_value::<OP>(k, rhs);
});
crate::window::windowed!(NumericRKX, [k: f64], [OP: Opcode], |owner, state, base| (f64 lhs, tied out f64 dest) {
    *dest = arith_value::<OP>(lhs, k);
});
impl<const OP: Opcode> crate::window::Twin for NumericRR<OP, false, false> {
    fn twin(&self) -> Option<Rc<dyn Window>> {
        Some(Rc::new(NumericRRX::<OP>::new(Window::operands(self))))
    }
}
impl<const OP: Opcode> crate::window::Twin for NumericKR<OP, false> {
    fn twin(&self) -> Option<Rc<dyn Window>> {
        Some(Rc::new(NumericKRX::<OP>::new(self.k, Window::operands(self))))
    }
}
impl<const OP: Opcode> crate::window::Twin for NumericRK<OP, false> {
    fn twin(&self) -> Option<Rc<dyn Window>> {
        Some(Rc::new(NumericRKX::<OP>::new(self.k, Window::operands(self))))
    }
}

/// `NumericRR` for `opcode`, reading integer registers as `li`/`ri` say.
fn numeric_rr(opcode: Opcode, li: bool, ri: bool, operands: &[usize]) -> Rc<dyn Window> {
    match (li, ri) {
        (false, false) => dispatch_numeric_window!(opcode, NumericRR, [false, false], (operands)),
        (false, true) => dispatch_numeric_window!(opcode, NumericRR, [false, true], (operands)),
        (true, false) => dispatch_numeric_window!(opcode, NumericRR, [true, false], (operands)),
        (true, true) => dispatch_numeric_window!(opcode, NumericRR, [true, true], (operands)),
    }
}

/// `NumericKR` for `opcode`, reading an integer register if `ri`.
fn numeric_kr(opcode: Opcode, ri: bool, k: f64, operands: &[usize]) -> Rc<dyn Window> {
    match ri {
        false => dispatch_numeric_window!(opcode, NumericKR, [false], (k, operands)),
        true => dispatch_numeric_window!(opcode, NumericKR, [true], (k, operands)),
    }
}

/// `NumericRK` for `opcode`, reading an integer register if `li`.
fn numeric_rk(opcode: Opcode, li: bool, k: f64, operands: &[usize]) -> Rc<dyn Window> {
    match li {
        false => dispatch_numeric_window!(opcode, NumericRK, [false], (k, operands)),
        true => dispatch_numeric_window!(opcode, NumericRK, [true], (k, operands)),
    }
}

pub fn emit_numeric(opcode: Opcode, dest: usize, lhs: usize, rhs: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        let integer = ResumeArg::Type(CType::Type(LType::Integer));
        // --- Int Path --- See Note [Integers]. First, as finding out whether an
        // unknown operand is an integer finds out its type too.
        if matches!(opcode, Opcode::ADD | Opcode::SUB | Opcode::MUL | Opcode::MOD) {
            // The integer ops on registers and constants (`k`, their value), each with
            // its result in the integer encoding on its hot path, and in the double one,
            // as the double op would have it, on its cold path if it doesn't fit. See
            // Notes [Integers] and [Optimistic ops].
            let integers = integer_operands!(lhs, rhs);
            let (lk, rk) = ((lhs & 0x100) != 0, (rhs & 0x100) != 0);
            // `+`, `-` and `*` are emitted ops: the instruction on whichever registers their
            // operands are in, overflowing into a cold path computing the double op's result,
            // which takes exit 1. See Notes [Emitted ops] and [Optimistic ops].
            use crate::emitted::{Assembler, Emitted};
            use dynasmrt::{dynasm, DynasmApi, DynasmLabelApi};
            // xmm15 `OP` xmm14, boxed into `dest`.
            fn double_result(ops: &mut Assembler, op: Opcode, dest: u8) {
                match op {
                    Opcode::ADD => dynasm!(ops ; .arch x64 ; vaddsd xmm15, xmm15, xmm14),
                    Opcode::SUB => dynasm!(ops ; .arch x64 ; vsubsd xmm15, xmm15, xmm14),
                    _ => dynasm!(ops ; .arch x64 ; vmulsd xmm15, xmm15, xmm14),
                }
                dynasm!(ops ; .arch x64 ; vmovq rax, xmm15 ; sub rax, r14 ; mov Rq(dest), rax);
            }
            // Zero times a negative number is -0: a product of zero, in eax, takes the cold path if
            // either factor is negative, their or in r10d.
            fn negative_zero(ops: &mut Assembler, cold: dynasmrt::DynamicLabel) {
                dynasm!(ops
                    ; .arch x64
                    ; test eax, eax
                    ; jnz >product
                    ; test r10d, r10d
                    ; js =>cold
                    ; product:
                );
            }
            crate::emitted::emitted!(ArithRR, [], [OP: Opcode], |ops, exits| (lhs, rhs, out dest) {
                dynasm!(ops ; .arch x64 ; mov eax, Rd(lhs));
                match OP {
                    Opcode::ADD => dynasm!(ops ; .arch x64 ; add eax, Rd(rhs) ; jo =>exits.cold),
                    Opcode::SUB => dynasm!(ops ; .arch x64 ; sub eax, Rd(rhs) ; jo =>exits.cold),
                    _ => {
                        dynasm!(ops ; .arch x64 ; imul eax, Rd(rhs) ; jo =>exits.cold ; mov r10d, Rd(lhs) ; or r10d, Rd(rhs));
                        negative_zero(ops, exits.cold);
                    },
                }
                dynasm!(ops ; .arch x64 ; or rax, r14 ; mov Rq(dest), rax);
            } cold |record| {
                dynasm!(ops ; .arch x64 ; vcvtsi2sd xmm15, xmm15, Rd(lhs) ; vcvtsi2sd xmm14, xmm14, Rd(rhs));
                double_result(ops, OP, dest);
                record.exit(ops, 1);
            });
            crate::emitted::emitted!(ArithRK, [k: i32], [OP: Opcode], |ops, exits| (lhs, out dest) {
                match OP {
                    Opcode::ADD => dynasm!(ops ; .arch x64 ; mov eax, Rd(lhs) ; add eax, k ; jo =>exits.cold),
                    Opcode::SUB => dynasm!(ops ; .arch x64 ; mov eax, Rd(lhs) ; sub eax, k ; jo =>exits.cold),
                    _ => {
                        dynasm!(ops ; .arch x64 ; imul eax, Rd(lhs), k ; jo =>exits.cold ; mov r10d, Rd(lhs) ; or r10d, k);
                        negative_zero(ops, exits.cold);
                    },
                }
                dynasm!(ops ; .arch x64 ; or rax, r14 ; mov Rq(dest), rax);
            } cold |record| {
                record.capture(ops, k, 0);
                dynasm!(ops ; .arch x64 ; vcvtsi2sd xmm15, xmm15, Rd(lhs) ; vcvtsi2sd xmm14, xmm14, eax);
                double_result(ops, OP, dest);
                record.exit(ops, 1);
            });
            crate::emitted::emitted!(ArithKR, [k: i32], [OP: Opcode], |ops, exits| (rhs, out dest) {
                match OP {
                    Opcode::ADD => dynasm!(ops ; .arch x64 ; mov eax, Rd(rhs) ; add eax, k ; jo =>exits.cold),
                    Opcode::SUB => dynasm!(ops ; .arch x64 ; mov eax, k ; sub eax, Rd(rhs) ; jo =>exits.cold),
                    _ => {
                        dynasm!(ops ; .arch x64 ; imul eax, Rd(rhs), k ; jo =>exits.cold ; mov r10d, Rd(rhs) ; or r10d, k);
                        negative_zero(ops, exits.cold);
                    },
                }
                dynasm!(ops ; .arch x64 ; or rax, r14 ; mov Rq(dest), rax);
            } cold |record| {
                record.capture(ops, k, 0);
                dynasm!(ops ; .arch x64 ; vcvtsi2sd xmm15, xmm15, eax ; vcvtsi2sd xmm14, xmm14, Rd(rhs));
                double_result(ops, OP, dest);
                record.exit(ops, 1);
            });
            macro_rules! dispatch_arith {
                ($name:ident, ($($arg:expr),*)) => {
                    match opcode {
                        Opcode::ADD => Some(Rc::new($name::<{Opcode::ADD}>::new($($arg),*)) as Rc<dyn Emitted>),
                        Opcode::SUB => Some(Rc::new($name::<{Opcode::SUB}>::new($($arg),*))),
                        Opcode::MUL => Some(Rc::new($name::<{Opcode::MUL}>::new($($arg),*))),
                        _ => None,
                    }
                };
            }
            let mut emitted: Option<Rc<dyn Emitted>> = None;
            // The op, whether its result can fail to fit, and whether it fits for the values its
            // operands have. A constant operand is its value, as `k`; luac folds two.
            let op: Option<(Rc<dyn Window>, bool, Option<crate::specialize::Fits>)> = if !integers || (lk && rk) {
                None
            } else if lk {
                let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(lhs & 0xff)) else { unreachable!() };
                crate::window::windowed!(IntegerKR, [k: i32], [OP: Opcode], |owner, state, base, tag| (rhs, tied out dest) {
                    match integer_op::<OP>(k, rhs.as_int()) {
                        Some(n) => { *dest = LBoxed::from_int_tagged(n, tag); false },
                        None => { core::intrinsics::cold_path(); true },
                    }
                } cold {
                    *dest = overflowed::<OP>(k, rhs.as_int());
                    1
                });
                let fits = crate::specialize::Fits(Rc::new(move |state: &RunState| integer_fits(opcode, k, unsafe { state.vals[state.base + rhs].as_int() })));
                emitted = dispatch_arith!(ArithKR, (k, &[rhs, dest]));
                Some((dispatch_integer_window!(opcode, IntegerKR, (k, &[rhs, dest])), true, Some(fits)))
            } else if rk {
                let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(rhs & 0xff)) else { unreachable!() };
                crate::window::windowed!(IntegerRK, [k: i32], [OP: Opcode], |owner, state, base, tag| (lhs, tied out dest) {
                    match integer_op::<OP>(lhs.as_int(), k) {
                        Some(n) => { *dest = LBoxed::from_int_tagged(n, tag); false },
                        None => { core::intrinsics::cold_path(); true },
                    }
                } cold {
                    *dest = overflowed::<OP>(lhs.as_int(), k);
                    1
                });
                // MOD by a constant other than zero always fits.
                crate::window::windowed!(ModRK, [k: i32], [], |owner, state, base, tag| (lhs, tied out dest) {
                    *dest = LBoxed::from_int_tagged(crate::unchecked_unwrap(integer_op::<{ Opcode::MOD }>(lhs.as_int(), k)), tag);
                });
                // MOD by a positive power of two is a mask: floored, the remainder of a
                // two's complement integer by 2^n is its low n bits, negative or not.
                crate::window::windowed!(MaskRK, [mask: i32], [], |owner, state, base, tag| (lhs, tied out dest) {
                    *dest = LBoxed::from_int_tagged(lhs.as_int() & mask, tag);
                });
                Some(match opcode == Opcode::MOD && k != 0 {
                    true if k > 0 && k & (k - 1) == 0 => (Rc::new(MaskRK::new(k - 1, &[lhs, dest])) as Rc<dyn Window>, false, None),
                    true => (Rc::new(ModRK::new(k, &[lhs, dest])) as Rc<dyn Window>, false, None),
                    false => {
                        let fits = crate::specialize::Fits(Rc::new(move |state: &RunState| integer_fits(opcode, unsafe { state.vals[state.base + lhs].as_int() }, k)));
                        emitted = dispatch_arith!(ArithRK, (k, &[lhs, dest]));
                        (dispatch_integer_window!(opcode, IntegerRK, (k, &[lhs, dest])), true, Some(fits))
                    },
                })
            } else {
                crate::window::windowed!(IntegerRR, [], [OP: Opcode], |owner, state, base, tag| (lhs, acc rhs, acc out dest) {
                    match integer_op::<OP>(lhs.as_int(), rhs.as_int()) {
                        Some(n) => { *dest = LBoxed::from_int_tagged(n, tag); false },
                        None => { core::intrinsics::cold_path(); true },
                    }
                } cold {
                    *dest = overflowed::<OP>(lhs.as_int(), rhs.as_int());
                    1
                });
                let fits = crate::specialize::Fits(Rc::new(move |state: &RunState| unsafe {
                    integer_fits(opcode, state.vals[state.base + lhs].as_int(), state.vals[state.base + rhs].as_int())
                }));
                emitted = dispatch_arith!(ArithRR, (&[lhs, rhs, dest]));
                Some((dispatch_integer_window!(opcode, IntegerRR, (&[lhs, rhs, dest])), true, Some(fits)))
            };
            // As one step each way, as a guard of whether the result fits is
            // (Note [Subblocks]). Cloned out of, never moved: cloning the generator
            // across these yields clones `op` too, which must stay whole.
            let window = |op: &Option<(Rc<dyn Window>, bool, Option<crate::specialize::Fits>)>| op.as_ref().unwrap().0.clone();
            match op.as_ref().map(|(_, fallible, fits)| (*fallible, fits.is_some())) {
                Some((true, true)) => {
                    // In the integer encoding if it fits when it first runs, until it
                    // overflows, which rebuilds it to compute in the double one. See Note
                    // [Optimistic ops].
                    let fits = op.as_ref().and_then(|(_, _, fits)| fits.clone()).unwrap();
                    if (yield YieldOp::Encoding(fits)) != ResumeArg::Type(CType::Type(LType::Double)) {
                        let fits = match &emitted {
                            Some(op) => yield YieldOp::OptimisticEmit(op.clone()),
                            None => yield YieldOp::OptimisticExec(window(&op)),
                        };
                        let ty = if fits == ResumeArg::Matched { LType::Integer } else { LType::Double };
                        yield YieldOp::SetCTypes(vec![(dest, CType::Type(ty))]);
                        return arg;
                    }
                    yield YieldOp::Decided(false);
                },
                Some(_) => {
                    yield YieldOp::Decided(true);
                    yield YieldOp::ExecWindow(window(&op));
                    yield YieldOp::SetCTypes(vec![(dest, CType::Type(LType::Integer))]);
                    return arg;
                },
                None => {
                    yield YieldOp::Decided(false);
                },
            }
        }
        // --- Number Path ---
        // Each register decoded from the encoding it is in. See Note [Integers].
        let larg = yield YieldOp::GuardCType(lhs, CType::Number);
        let rarg = yield YieldOp::GuardCType(rhs, CType::Number);
        let numbers = matches!(larg, ResumeArg::Matched | ResumeArg::MatchedConst(_))
            && matches!(rarg, ResumeArg::Matched | ResumeArg::MatchedConst(_));
        let (lint, rint) = if numbers { (integer_encoded!(lhs), integer_encoded!(rhs)) } else { (false, false) };
        let mut quotient = None;
        // Of doubles, `+`, `-`, `*` and `/` are emitted ops: an instruction on whichever registers
        // their operands are in. See Note [Emitted ops].
        use crate::emitted::{Assembler, Emitted};
        use dynasmrt::{dynasm, DynasmApi};
        fn double_op(ops: &mut Assembler, op: Opcode, dst: u8, lhs: u8, rhs: u8) {
            match op {
                Opcode::ADD => dynasm!(ops ; .arch x64 ; vaddsd Rx(dst), Rx(lhs), Rx(rhs)),
                Opcode::SUB => dynasm!(ops ; .arch x64 ; vsubsd Rx(dst), Rx(lhs), Rx(rhs)),
                Opcode::MUL => dynasm!(ops ; .arch x64 ; vmulsd Rx(dst), Rx(lhs), Rx(rhs)),
                Opcode::DIV => dynasm!(ops ; .arch x64 ; vdivsd Rx(dst), Rx(lhs), Rx(rhs)),
                _ => unreachable!("a double op emitted: {op:?}"),
            }
        }
        crate::emitted::emitted!(DoubleRR, [op: Opcode], [], |ops, exits| (f64 lhs, f64 rhs, out f64 dest) {
            double_op(ops, op, dest, lhs, rhs);
        });
        // `k` into xmm15, an emitted op's scratch.
        crate::emitted::emitted!(DoubleRK, [op: Opcode, k: f64], [], |ops, exits| (f64 lhs, out f64 dest) {
            dynasm!(ops ; .arch x64 ; mov rax, QWORD k.to_bits() as i64 ; vmovq xmm15, rax);
            double_op(ops, op, dest, lhs, 15);
        });
        crate::emitted::emitted!(DoubleKR, [op: Opcode, k: f64], [], |ops, exits| (f64 rhs, out f64 dest) {
            dynasm!(ops ; .arch x64 ; mov rax, QWORD k.to_bits() as i64 ; vmovq xmm15, rax);
            double_op(ops, op, dest, 15, rhs);
        });
        let emitted = matches!(opcode, Opcode::ADD | Opcode::SUB | Opcode::MUL | Opcode::DIV);
        let mut emit: Option<Rc<dyn Emitted>> = None;
        let window = match (larg, rarg) {
            (ResumeArg::Matched, ResumeArg::Matched) if emitted && !lint && !rint => {
                emit = Some(Rc::new(DoubleRR::new(opcode, &[lhs, rhs, dest])));
                None
            },
            (ResumeArg::Matched, ResumeArg::Matched) => Some(numeric_rr(opcode, lint, rint, &[lhs, rhs, dest])),
            (ResumeArg::MatchedConst(lhsc), ResumeArg::MatchedConst(rhsc)) => {
                let ResumeArg::Number(l) = (yield YieldOp::NumberK(lhsc)) else { unreachable!() };
                let ResumeArg::Number(r) = (yield YieldOp::NumberK(rhsc)) else { unreachable!() };
                // A constant's NaN is canonicalized when it is captured (`NumberK`), as it
                // came from outside the encoding. See Note [Arithmetic NaNs].
                crate::window::windowed!(NumericKK, [kl: f64, kr: f64], [OP: Opcode], |owner, state, base, tag| (out dest) {
                    *dest = arith::<OP>(kl, kr, tag);
                });
                Some(dispatch_numeric_window!(opcode, NumericKK, [], (l, r, &[dest])))
            },
            (ResumeArg::MatchedConst(lhsc), ResumeArg::Matched) => {
                let ResumeArg::Number(k) = (yield YieldOp::NumberK(lhsc)) else { unreachable!() };
                if emitted && !rint {
                    emit = Some(Rc::new(DoubleKR::new(opcode, k, &[rhs, dest])));
                    None
                } else {
                    Some(numeric_kr(opcode, rint, k, &[rhs, dest]))
                }
            },
            (ResumeArg::Matched, ResumeArg::MatchedConst(rhsc)) => {
                let ResumeArg::Number(k) = (yield YieldOp::NumberK(rhsc)) else { unreachable!() };
                // An integer's quotient by a positive whole constant, as `math.floor` can compute
                // it again from the integer. See Note [Quotients].
                if opcode == Opcode::DIV && lint && dest != lhs && k >= 1.0 && k <= i32::MAX as f64 && k.fract() == 0.0 {
                    quotient = Some(k as i32);
                }
                if emitted && !lint {
                    emit = Some(Rc::new(DoubleRK::new(opcode, k, &[lhs, dest])));
                    None
                } else {
                    Some(numeric_rk(opcode, lint, k, &[lhs, dest]))
                }
            },
            _ => None,
        };
        if let Some(op) = emit {
            yield YieldOp::Emit(op);
            yield YieldOp::SetCTypes(vec![(dest, CType::Type(LType::Double))]);
            return arg;
        }
        if let Some(window) = window {
            yield YieldOp::ExecWindow(window);
            yield YieldOp::SetCTypes(vec![(dest, CType::Type(LType::Double))]);
            if let Some(by) = quotient {
                yield YieldOp::Quotient(dest, lhs, by);
            }
            return arg;
        }

        // --- Str Path ---
        arg = yield YieldOp::GuardRk(lhs, LType::String);
        if let ResumeArg::Matched | ResumeArg::MatchedConst(_) = arg {
            arg = yield YieldOp::GuardRk(rhs, LType::String);
            if let ResumeArg::Matched | ResumeArg::MatchedConst(_) = arg {
                yield YieldOp::Exec(ResidualExec::new("numeric_str_str", Rc::new(move |owner, state| {
                    //let RValue::Str(l) = &vals[lhs] else { unreachable!() };
                    //let RValue::Str(r) = &vals[rhs] else { unreachable!() };
                    //vals[dest] = RValue::Str(l.clone() + r);
                    unimplemented!()
                })));
                yield YieldOp::SetTypes(vec![(dest, LType::String)]);
                return arg;
            } else {
                debug!("fail 2");
            }
        } else {
            debug!("fail 1");
        }

        // Operands that aren't both numbers: a metamethod's. See Note [Arithmetic metamethods].
        let event: &'static [u8] = match opcode {
            Opcode::ADD => b"__add",
            Opcode::SUB => b"__sub",
            Opcode::MUL => b"__mul",
            Opcode::DIV => b"__div",
            Opcode::MOD => b"__mod",
            Opcode::POW => b"__pow",
            _ => unreachable!("an arithmetic opcode: {opcode:?}"),
        };
        let mut metamethod = emit_metamethod(Metamethod::Arith(event), dest, lhs, Some(rhs));
        drain!(metamethod, arg);
        ResumeArg::Start
    }
}

/// The instruction a metamethod is called for. See Note [Arithmetic metamethods].
#[derive(Clone, Copy)]
enum Metamethod {
    /// Arithmetic, of this event, whose handler a table or a userdata may have.
    Arith(&'static [u8]),
    /// LEN, whose handler only a userdata has: a table's length is its own.
    Len,
}

/// An instruction of RK(`lhs`) and RK(`rhs`), or nil, that `kind` calls a metamethod for: the
/// handler of the left one's metatable, else the right one's, called on both, its result into
/// R(`dest`). With neither, the error Lua raises. See Note [Arithmetic metamethods].
fn emit_metamethod(kind: Metamethod, dest: usize, lhs: usize, rhs: Option<usize>) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        let event: &'static [u8] = match kind {
            Metamethod::Arith(event) => event,
            Metamethod::Len => b"__len",
        };
        for operand in [Some(lhs), rhs].into_iter().flatten() {
            // A metatable only a table or a userdata has.
            if operand & 0x100 != 0 {
                continue;
            }
            let table = matches!(kind, Metamethod::Arith(_)) && (yield YieldOp::Guard(operand, LType::Table)) == ResumeArg::Matched;
            if !table && (yield YieldOp::Guard(operand, LType::Userdata)) != ResumeArg::Matched {
                continue;
            }
            let ResumeArg::HashRef(handler, _) = (yield YieldOp::MetaKey(operand, event)) else { continue };
            // The handler and its operands past the frame's registers, as a call's.
            let ResumeArg::Integer(f) = (yield YieldOp::Reserve(3)) else { unreachable!() };
            let f = f as usize;
            yield YieldOp::ExecWindow(Rc::new(GetTableHref::new(handler.0, &[f])));
            yield YieldOp::FieldType(f, handler);
            for (to, from) in [(f + 1, Some(lhs)), (f + 2, rhs)] {
                let Some(from) = from else {
                    yield YieldOp::ExecWindow(Rc::new(LoadNil::new(&[to])));
                    yield YieldOp::SetCTypes(vec![(to, CType::Type(LType::Nil))]);
                    continue;
                };
                if from & 0x100 != 0 {
                    let ResumeArg::Boxed(bits) = (yield YieldOp::BoxedK(from & 0xff)) else { unreachable!() };
                    let ResumeArg::Type(t) = (yield YieldOp::TypeofRk(from)) else { unreachable!() };
                    yield YieldOp::ExecWindow(Rc::new(LoadK::new(bits, &[to])));
                    yield YieldOp::SetCTypes(vec![(to, t)]);
                } else {
                    let ResumeArg::Type(t) = (yield YieldOp::Typeof(from)) else { unreachable!() };
                    yield YieldOp::ExecWindow(Rc::new(Move::new(&[from, to])));
                    yield YieldOp::SetCTypes(vec![(to, t)]);
                    yield YieldOp::Copy(to, from);
                }
            }
            yield YieldOp::CallResume(CallTarget::Dynamic(f, 3, 2));
            let ResumeArg::Type(t) = (yield YieldOp::Typeof(f)) else { unreachable!() };
            yield YieldOp::ExecWindow(Rc::new(Move::new(&[f, dest])));
            yield YieldOp::SetCTypes(vec![(dest, t)]);
            yield YieldOp::Copy(dest, f);
            yield YieldOp::Release(f);
            return arg;
        }
        arg = yield YieldOp::Exec(ResidualExec::new("metamethod_error", Rc::new(move |owner, state| {
            let value = |rk: usize| match Vm::rk(state.clos.ro(owner).prototype, state.base, &state.vals, rk as u16) {
                Ok(k) => LBoxed::from(k),
                Err(v) => *v,
            };
            // The operand named is the left one, unless it's a number.
            let culprit = match (value(lhs), rhs) {
                (v, Some(rhs)) if v.as_number().is_some() => value(rhs),
                (v, _) => v,
            };
            let name = String::from_utf8_lossy(crate::library::type_name(culprit));
            let message = match kind {
                Metamethod::Arith(_) => format!("attempt to perform arithmetic on a {name} value"),
                Metamethod::Len => format!("attempt to get length of a {name} value"),
            };
            state.raise(LBoxed::box_lvalue(LValue::OwnedString(crate::gc::Gc::string(message.as_bytes()))));
        })));
        yield YieldOp::SetCTypes(vec![(dest, CType::Unknown)]);
        arg
    }
}

/// A compare's exit: 0 to take the jump, when the condition isn't `a`. `OP` is
/// a const param, so each stencil compares one way. Unchecked, so that no panic
/// path follows the stencil's `become`. See Note [Window exits].
#[inline(always)]
unsafe fn compare_exit<const OP: Opcode, T: PartialOrd>(a: u8, l: T, r: T) -> usize {
    let cond = match OP {
        Opcode::EQ => l == r,
        Opcode::LT => l < r,
        Opcode::LE => l <= r,
        _ => unsafe { core::hint::unreachable_unchecked() },
    };
    if (cond as u8) != a { 0 } else { 1 }
}

// Compares of numbers: registers, `LI`/`RI` if in the integer encoding, and a
// constant, `k` its value.
crate::window::windowed!(select CompareRR, [a: u8], [OP: Opcode, LI: bool, RI: bool], |owner, state, base, tag| (lhs, rhs) {
    compare_exit::<OP, f64>(a, number::<LI>(lhs, tag), number::<RI>(rhs, tag))
});
crate::window::windowed!(select CompareKR, [a: u8, k: f64], [OP: Opcode, RI: bool], |owner, state, base, tag| (rhs) {
    compare_exit::<OP, f64>(a, k, number::<RI>(rhs, tag))
});
crate::window::windowed!(select CompareRK, [a: u8, k: f64], [OP: Opcode, LI: bool], |owner, state, base, tag| (lhs) {
    compare_exit::<OP, f64>(a, number::<LI>(lhs, tag), k)
});

// Twins of the compares of doubles, taking them unboxed. See Note [Unboxed
// doubles].
crate::window::windowed!(select CompareRRX, [a: u8], [OP: Opcode], |owner, state, base| (f64 lhs, f64 rhs) {
    compare_exit::<OP, f64>(a, lhs, rhs)
});
crate::window::windowed!(select CompareKRX, [a: u8, k: f64], [OP: Opcode], |owner, state, base| (f64 rhs) {
    compare_exit::<OP, f64>(a, k, rhs)
});
crate::window::windowed!(select CompareRKX, [a: u8, k: f64], [OP: Opcode], |owner, state, base| (f64 lhs) {
    compare_exit::<OP, f64>(a, lhs, k)
});
impl<const OP: Opcode> crate::window::Twin for CompareRR<OP, false, false> {
    fn twin(&self) -> Option<Rc<dyn Window>> {
        Some(Rc::new(CompareRRX::<OP>::new(self.a, Window::operands(self))))
    }
}
impl<const OP: Opcode> crate::window::Twin for CompareKR<OP, false> {
    fn twin(&self) -> Option<Rc<dyn Window>> {
        Some(Rc::new(CompareKRX::<OP>::new(self.a, self.k, Window::operands(self))))
    }
}
impl<const OP: Opcode> crate::window::Twin for CompareRK<OP, false> {
    fn twin(&self) -> Option<Rc<dyn Window>> {
        Some(Rc::new(CompareRKX::<OP>::new(self.a, self.k, Window::operands(self))))
    }
}

// EQ of a double against a number constant `k` (its bits in the double
// encoding) other than ±0 or NaN: in the double encoding, equal numbers have
// equal bits but for ±0 (unequal bits) and NaN (equal to nothing), so it
// compares the bits.
crate::window::windowed!(select EqualBits, [a: u8, k: u64], [], |owner, state, base| (value) {
    if ((value.bits() == k) as u8) != a { 0 } else { 1 }
});

/// A double compared with the constant `k` by `opcode`: `EqualBits` when it can
/// be, else `CompareKR` or `CompareRK` (`k_left` if the constant is the left
/// operand).
fn compare_k(opcode: Opcode, int: bool, a: u8, k: f64, k_left: bool, operand: usize) -> Rc<dyn Window> {
    if opcode == Opcode::EQ && !int && k != 0.0 && !k.is_nan() {
        return Rc::new(EqualBits::new(a, LBoxed::from_double(k).bits(), &[operand]));
    }
    if k_left { compare_kr(opcode, int, a, k, &[operand]) } else { compare_rk(opcode, int, a, k, &[operand]) }
}

/// `CompareRR` for `opcode`, reading integer registers as `li`/`ri` say.
fn compare_rr(opcode: Opcode, li: bool, ri: bool, a: u8, operands: &[usize]) -> Rc<dyn Window> {
    match (li, ri) {
        (false, false) => dispatch_compare_window!(opcode, CompareRR, [false, false], (a, operands)),
        (false, true) => dispatch_compare_window!(opcode, CompareRR, [false, true], (a, operands)),
        (true, false) => dispatch_compare_window!(opcode, CompareRR, [true, false], (a, operands)),
        (true, true) => dispatch_compare_window!(opcode, CompareRR, [true, true], (a, operands)),
    }
}

/// `CompareKR` for `opcode`, reading an integer register if `ri`.
fn compare_kr(opcode: Opcode, ri: bool, a: u8, k: f64, operands: &[usize]) -> Rc<dyn Window> {
    match ri {
        false => dispatch_compare_window!(opcode, CompareKR, [false], (a, k, operands)),
        true => dispatch_compare_window!(opcode, CompareKR, [true], (a, k, operands)),
    }
}

/// `CompareRK` for `opcode`, reading an integer register if `li`.
fn compare_rk(opcode: Opcode, li: bool, a: u8, k: f64, operands: &[usize]) -> Rc<dyn Window> {
    match li {
        false => dispatch_compare_window!(opcode, CompareRK, [false], (a, k, operands)),
        true => dispatch_compare_window!(opcode, CompareRK, [true], (a, k, operands)),
    }
}

/// Lua's raw equality of two values.
#[inline(always)]
fn raw_equal<'s, 'i>(l: LBoxed<'s, 'i>, r: LBoxed<'s, 'i>) -> bool {
    // A value other than a number is equal to one with the same bits; a NaN is
    // not, and equal numbers or strings can have different bits.
    (l.bits() == r.bits() && l.bits() & LBoxed::NUMBER_TAG == 0) || unboxed_equal(l, r)
}

/// `raw_equal`'s comparison of the values themselves. Out of line: its match is
/// a jump table, which a stencil can't hold.
#[inline(never)]
fn unboxed_equal<'s, 'i>(l: LBoxed<'s, 'i>, r: LBoxed<'s, 'i>) -> bool {
    l.unbox() == r.unbox()
}

pub fn emit_compare(opcode: Opcode, a: u8, b: usize, c: usize, pc: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        // Integers compare as integers, and each other register is decoded from
        // the encoding it is in. See Note [Integers].
        let integers = integer_operands!(b, c);
        let larg = yield YieldOp::GuardCType(b, CType::Number);
        let rarg = yield YieldOp::GuardCType(c, CType::Number);
        let numbers = matches!(larg, ResumeArg::Matched | ResumeArg::MatchedConst(_))
            && matches!(rarg, ResumeArg::Matched | ResumeArg::MatchedConst(_));
        let (lint, rint) = if numbers { (integer_encoded!(b), integer_encoded!(c)) } else { (false, false) };

        let lnil = yield YieldOp::GuardRk(b, LType::Nil);
        let rnil = yield YieldOp::GuardRk(c, LType::Nil);

        arg = yield YieldOp::GetBlock(pc);
        let ResumeArg::BlockId(fallthrough) = arg else { unreachable!() };
        arg = yield YieldOp::GetBlock((pc as isize + 1 as isize) as usize);
        let ResumeArg::BlockId(taken) = arg else { unreachable!() };

        // Compares of integers, a constant one its value `k`: known to be before, or
        // both registers found in the integer encoding by the guards above. See Note
        // [Integers].
        // Of integers, emitted ops: a `cmp` of the operands' registers, and a jump to exit 1 if
        // the condition is `a`. See Notes [Emitted ops] and [Window exits].
        use crate::emitted::{Assembler, Emitted};
        use dynasmrt::{dynasm, DynasmApi, DynasmLabelApi};
        // To `exit1` if `OP` of the operands the flags compared, the other way round if
        // `swapped`, is `a`.
        fn compare_jump(ops: &mut Assembler, op: Opcode, a: u8, swapped: bool, exit1: dynasmrt::DynamicLabel) {
            match (op, swapped, a != 0) {
                (Opcode::EQ, _, true) => dynasm!(ops ; .arch x64 ; je =>exit1),
                (Opcode::EQ, _, false) => dynasm!(ops ; .arch x64 ; jne =>exit1),
                (Opcode::LT, false, true) => dynasm!(ops ; .arch x64 ; jl =>exit1),
                (Opcode::LT, false, false) => dynasm!(ops ; .arch x64 ; jge =>exit1),
                (Opcode::LT, true, true) => dynasm!(ops ; .arch x64 ; jg =>exit1),
                (Opcode::LT, true, false) => dynasm!(ops ; .arch x64 ; jle =>exit1),
                (Opcode::LE, false, true) => dynasm!(ops ; .arch x64 ; jle =>exit1),
                (Opcode::LE, false, false) => dynasm!(ops ; .arch x64 ; jg =>exit1),
                (Opcode::LE, true, true) => dynasm!(ops ; .arch x64 ; jge =>exit1),
                (Opcode::LE, true, false) => dynasm!(ops ; .arch x64 ; jl =>exit1),
                _ => unreachable!("an integer compare of {op:?}"),
            }
        }
        crate::emitted::emitted!(select CompareIntRR, [a: u8], [OP: Opcode], |ops, exits| (lhs, rhs) {
            dynasm!(ops ; .arch x64 ; cmp Rd(lhs), Rd(rhs));
            compare_jump(ops, OP, a, false, exits.exit1);
        });
        crate::emitted::emitted!(select CompareIntKR, [a: u8, k: i32], [OP: Opcode], |ops, exits| (rhs) {
            dynasm!(ops ; .arch x64 ; cmp Rd(rhs), k);
            compare_jump(ops, OP, a, true, exits.exit1);
        });
        crate::emitted::emitted!(select CompareIntRK, [a: u8, k: i32], [OP: Opcode], |ops, exits| (lhs) {
            dynasm!(ops ; .arch x64 ; cmp Rd(lhs), k);
            compare_jump(ops, OP, a, false, exits.exit1);
        });
        macro_rules! dispatch_compare {
            ($name:ident, ($($arg:expr),*)) => {
                match opcode {
                    Opcode::EQ => Rc::new($name::<{Opcode::EQ}>::new($($arg),*)) as Rc<dyn Emitted>,
                    Opcode::LT => Rc::new($name::<{Opcode::LT}>::new($($arg),*)),
                    Opcode::LE => Rc::new($name::<{Opcode::LE}>::new($($arg),*)),
                    _ => unreachable!(),
                }
            };
        }
        match (larg, rarg) {
            (ResumeArg::Matched, ResumeArg::Matched) if integers || (lint && rint) => {
                arg = yield YieldOp::Emit(dispatch_compare!(CompareIntRR, (a, &[b, c])));
            },
            (ResumeArg::Matched, ResumeArg::Matched) => {
                arg = yield YieldOp::ExecWindow(compare_rr(opcode, lint, rint, a, &[b, c]));
            },
            (ResumeArg::MatchedConst(rb), ResumeArg::Matched) if integers => {
                let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(rb)) else { unreachable!() };
                arg = yield YieldOp::Emit(dispatch_compare!(CompareIntKR, (a, k, &[c])));
            },
            (ResumeArg::MatchedConst(rb), ResumeArg::Matched) => {
                let ResumeArg::Number(k) = (yield YieldOp::NumberK(rb)) else { unreachable!() };
                arg = yield YieldOp::ExecWindow(compare_k(opcode, rint, a, k, true, c));
            },
            (ResumeArg::Matched, ResumeArg::MatchedConst(rc)) if integers => {
                let ResumeArg::Integer(k) = (yield YieldOp::IntegerK(rc)) else { unreachable!() };
                arg = yield YieldOp::Emit(dispatch_compare!(CompareIntRK, (a, k, &[b])));
            },
            (ResumeArg::Matched, ResumeArg::MatchedConst(rc)) => {
                let ResumeArg::Number(k) = (yield YieldOp::NumberK(rc)) else { unreachable!() };
                arg = yield YieldOp::ExecWindow(compare_k(opcode, lint, a, k, false, b));
            },
            (ResumeArg::MatchedConst(rb), ResumeArg::MatchedConst(rc)) => {
                let ResumeArg::Number(l) = (yield YieldOp::NumberK(rb)) else { unreachable!() };
                let ResumeArg::Number(r) = (yield YieldOp::NumberK(rc)) else { unreachable!() };
                let cond = match opcode {
                    Opcode::EQ => l == r,
                    Opcode::LT => l < r,
                    Opcode::LE => l <= r,
                    _ => unreachable!(),
                };
                // Statically decided, as `select` would.
                yield YieldOp::Jump(if (cond as u8) != a { taken } else { fallthrough });
            },
            (larg, rarg) if opcode == Opcode::EQ && !matches!((&lnil, &rnil), (ResumeArg::Matched | ResumeArg::MatchedConst(_), _) | (_, ResumeArg::Matched | ResumeArg::MatchedConst(_))) => {
                // Raw equality of values of any types, a constant operand's boxed
                // value a hole.
                crate::window::windowed!(select EqualRR, [a: u8], [], |owner, state, base| (lhs, rhs) {
                    if (raw_equal(lhs, rhs) as u8) != a { 0 } else { 1 }
                });
                crate::window::windowed!(select EqualRK, [a: u8, k: u64], [], |owner, state, base| (lhs) {
                    if (raw_equal(lhs, LBoxed::from_bits(k)) as u8) != a { 0 } else { 1 }
                });
                const RK: usize = 256;
                let window: Rc<dyn Window> = match (b >= RK, c >= RK) {
                    (false, false) => Rc::new(EqualRR::new(a, &[b, c])),
                    (true, false) => {
                        let ResumeArg::Boxed(k) = (yield YieldOp::BoxedK(b - RK)) else { unreachable!() };
                        Rc::new(EqualRK::new(a, k, &[c]))
                    },
                    (false, true) => {
                        let ResumeArg::Boxed(k) = (yield YieldOp::BoxedK(c - RK)) else { unreachable!() };
                        Rc::new(EqualRK::new(a, k, &[b]))
                    },
                    (true, true) => unimplemented!("equality of two constants"),
                };
                arg = yield YieldOp::ExecWindow(window);
            },
            (larg, rarg) if opcode != Opcode::EQ => {
                const RK: usize = 256;
                let lstr = yield YieldOp::GuardRk(b, LType::String);
                let rstr = yield YieldOp::GuardRk(c, LType::String);
                /// The order of two strings, by their bytes, as the C locale's `strcoll`
                /// orders them. Out of line, as `unboxed_equal` is.
                #[inline(never)]
                fn string_order<'s, 'i>(l: LBoxed<'s, 'i>, r: LBoxed<'s, 'i>) -> std::cmp::Ordering {
                    fn bytes<'a>(v: &'a LValue<'_, '_>) -> &'a [u8] {
                        match v {
                            LValue::InternedString(s) => s.as_bytes(),
                            LValue::OwnedString(s) => s.as_slice(),
                            _ => unreachable!("a string"),
                        }
                    }
                    let (l, r) = (l.unbox(), r.unbox());
                    bytes(&l).cmp(bytes(&r))
                }

                // Orderings of strings: registers, and a constant, `k` its boxed value, on the
                // left if `KL`.
                crate::window::windowed!(select CompareStringRR, [a: u8], [OP: Opcode], |owner, state, base| (lhs, rhs) {
                    compare_exit::<OP, std::cmp::Ordering>(a, string_order(lhs, rhs), std::cmp::Ordering::Equal)
                });
                crate::window::windowed!(select CompareStringRK, [a: u8, k: u64], [OP: Opcode, KL: bool], |owner, state, base| (operand) {
                    let k = LBoxed::from_bits(k);
                    let order = if KL { string_order(k, operand) } else { string_order(operand, k) };
                    compare_exit::<OP, std::cmp::Ordering>(a, order, std::cmp::Ordering::Equal)
                });
                let window = match (lstr, rstr) {
                    (ResumeArg::Matched, ResumeArg::Matched) => dispatch_compare_window!(opcode, CompareStringRR, [], (a, &[b, c])),
                    (ResumeArg::MatchedConst(_), ResumeArg::Matched) => {
                        let ResumeArg::Boxed(k) = (yield YieldOp::BoxedK(b - RK)) else { unreachable!() };
                        dispatch_compare_window!(opcode, CompareStringRK, [true], (a, k, &[c]))
                    },
                    (ResumeArg::Matched, ResumeArg::MatchedConst(_)) => {
                        let ResumeArg::Boxed(k) = (yield YieldOp::BoxedK(c - RK)) else { unreachable!() };
                        dispatch_compare_window!(opcode, CompareStringRK, [false], (a, k, &[b]))
                    },
                    (ResumeArg::MatchedConst(_), ResumeArg::MatchedConst(_)) => unimplemented!("ordering two constants"),
                    _ => unimplemented!("ordering values that aren't both numbers or strings (an error, or a metamethod)"),
                };
                arg = yield YieldOp::ExecWindow(window);
            },
            (larg, rarg) => {
                let equal = match (&lnil, &rnil) {
                    (ResumeArg::Matched | ResumeArg::MatchedConst(_), ResumeArg::Matched | ResumeArg::MatchedConst(_)) => true,
                    (ResumeArg::Matched | ResumeArg::MatchedConst(_), _) | (_, ResumeArg::Matched | ResumeArg::MatchedConst(_)) => false,
                    _ => unimplemented!(),
                };
                // Statically decided: take the jump when the condition isn't `a`,
                // as `select` does.
                yield YieldOp::Jump(if (equal as u8) != a { taken } else { fallthrough });
            }
        }
        arg = yield YieldOp::Select(vec![("taken", taken), ("fallthrough", fallthrough)]);
        arg
    }
}

pub fn emit_test(a: usize, c: u16, pc: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        // TODO: __eq metatable?
        // The targets are found after the guards, so they're versioned for what
        // the guards found out.
        let (fallthrough, taken) = (pc, pc + 1);
        // A value known decides it.
        if let ResumeArg::Boxed(bits) = (yield YieldOp::ValueOf(a)) {
            let truthy = bits != LBoxed::VALUE_NIL && bits != LBoxed::VALUE_FALSE;
            let ResumeArg::BlockId(target) = (yield YieldOp::GetBlock(if truthy == (c != 0) { fallthrough } else { taken })) else { unreachable!() };
            return yield YieldOp::Jump(target);
        }
        arg = yield YieldOp::Guard(a, LType::Bool);
        if let ResumeArg::Matched = arg {
            // Exit 1, the fallthrough, when the guarded bool is `C`.
            windowed!(select TestBool, [], [C: bool], |owner, state, base| (value) {
                ((value.bits() == LBoxed::VALUE_TRUE) == C) as usize
            });
            arg = yield YieldOp::ExecWindow(if c != 0 {
                Rc::new(TestBool::<true>::new(&[a]))
            } else {
                Rc::new(TestBool::<false>::new(&[a]))
            });
            let ResumeArg::BlockId(fallthrough) = (yield YieldOp::GetBlock(fallthrough)) else { unreachable!() };
            let ResumeArg::BlockId(taken) = (yield YieldOp::GetBlock(taken)) else { unreachable!() };
            arg = yield YieldOp::Select(vec![("taken", taken), ("fallthrough", fallthrough)]);
            return arg
        }
        // The next instruction (a jump) runs when R(A)'s truthiness is C, else it
        // is skipped. Nil is false, and everything else true.
        arg = yield YieldOp::Guard(a, LType::Nil);
        let truthy = arg != ResumeArg::Matched;
        let ResumeArg::BlockId(target) = (yield YieldOp::GetBlock(if truthy == (c != 0) { fallthrough } else { taken })) else { unreachable!() };
        arg = yield YieldOp::Jump(target);
        arg
    }
}

pub fn emit_jmp(sbx: i32, pc: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::GetBlock(((pc as isize) + sbx as isize) as usize);
        let ResumeArg::BlockId(target) = arg else { unreachable!() };
        arg = yield YieldOp::Jump(target);
        arg
    }
}

pub fn emit_unm(a: usize, b: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::GuardCType(b, CType::Number);
        // A metamethod's, called on the operand twice, as Lua's is. See Note [Arithmetic
        // metamethods].
        let (ResumeArg::Matched | ResumeArg::MatchedConst(_)) = arg else {
            let mut metamethod = emit_metamethod(Metamethod::Arith(b"__unm"), a, b, Some(b));
            drain!(metamethod, arg);
            return ResumeArg::Start;
        };
        arg = yield YieldOp::Exec(ResidualExec::new("unm", Rc::new(move |owner, state| {
            let res = match state.vals[state.base + b as usize].unbox() {
                // TODO: metatables
                LValue::Integer(_) | LValue::Double(_) => LValue::Double(Number(-state.vals[state.base + b as usize].as_number().unwrap())),
                _ => unimplemented!(),
            };
            state.vals[state.base + a as usize] = LBoxed::box_lvalue(res);
        })));
        yield YieldOp::SetCTypes(vec![(a, CType::Number)]);
        arg
    }
}

pub fn emit_len(a: usize, b: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::Guard(b, LType::String);
        if ResumeArg::Matched == arg {
            arg = yield YieldOp::Exec(ResidualExec::new("len_str", Rc::new(move |owner, state| {
                let n = match state.vals[state.base + b].unbox() {
                    LValue::OwnedString(s) => s.as_slice().len(),
                    LValue::InternedString(s) => s.as_bytes().len(),
                    _ => unreachable!(),
                };
                state.vals[state.base + a] = LBoxed::from_int(n as i32);
            })));
            // A length, an integer. See Note [Integers].
            yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Integer))]);
            return arg;
        }
        arg = yield YieldOp::Guard(b, LType::Table);
        if ResumeArg::Matched == arg {
            arg = yield YieldOp::Exec(ResidualExec::new("len_tab", Rc::new(move |owner, state| {
                let LValue::Table(b) = state.vals[state.base + b].unbox() else { unreachable!() };
                let n = b.ro(owner).array.len();
                state.vals[state.base + a] = LBoxed::from_int(n as i32);
            })));
            // A length, an integer. See Note [Integers].
            yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Integer))]);
            return arg;
        }
        // Any other's is a metamethod's, called with nil after it, as Lua's is. See Note
        // [Arithmetic metamethods].
        let mut metamethod = emit_metamethod(Metamethod::Len, a, b, None);
        drain!(metamethod, arg);
        ResumeArg::Start
    }
}

pub fn emit_concat(a: usize, b: usize, c: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::Exec(ResidualExec::new("concat", Rc::new(move |owner, state| {
            // The result is sized before it's written, so it's one allocation, with each
            // operand copied into it once. Operands that aren't strings are converted first.
            let operands = &state.vals[state.base + b..=state.base + c];
            let mut converted: SmallVec<[Vec<u8>; 2]> = SmallVec::new();
            let mut len = 0;
            for operand in operands {
                len += match operand.unbox() {
                    LValue::OwnedString(g) => g.len(),
                    LValue::InternedString(is) => is.as_bytes().len(),
                    value => {
                        converted.push(value.string_bytes(owner));
                        converted.last().unwrap().len()
                    },
                };
            }
            let mut converted = converted.iter();
            let s = crate::gc::Gc::build(len, |w| {
                for operand in operands {
                    match operand.unbox() {
                        LValue::OwnedString(g) => w.push(g.as_slice()),
                        LValue::InternedString(is) => w.push(is.as_bytes()),
                        _ => w.push(converted.next().unwrap()),
                    }
                }
            });
            debug!("concat {:?}", String::from_utf8_lossy(s.as_slice()));
            state.vals[state.base + a as usize] = LBoxed::box_lvalue(LValue::OwnedString(s));
        })));
        arg = yield YieldOp::SetTypes(vec![(a, LType::String)]);
        // It allocates. See Note [Block safepoints].
        yield YieldOp::CollectGarbage;
        arg
    }
}

/// `R(A) := not R(B)`.
pub fn emit_not(a: usize, b: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        windowed!(Not, [], [], |owner, state, base| (value, tied out dest) {
            *dest = LBoxed::from_bool(value.bits() == LBoxed::VALUE_NIL || value.bits() == LBoxed::VALUE_FALSE);
        });
        yield YieldOp::ExecWindow(Rc::new(Not::new(&[b, a])));
        yield YieldOp::SetTypes(vec![(a, LType::Bool)]);
        arg
    }
}

/// `if R(B)'s truthiness is C then R(A) := R(B) else skip the next instruction`
/// (a jump). `pc` is the next instruction's.
pub fn emit_testset(a: usize, b: usize, c: u16, pc: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::Guard(b, LType::Bool);
        if let ResumeArg::Matched = arg {
            // Exit 1, the fallthrough, when the guarded bool is `C`, and then R(A)
            // is it.
            windowed!(select TestSetBool, [], [C: bool], |owner, state, base| (value, inout dest) {
                let set = (value.bits() == LBoxed::VALUE_TRUE) == C;
                if set {
                    *dest = value;
                }
                set as usize
            });
            yield YieldOp::ExecWindow(if c != 0 {
                Rc::new(TestSetBool::<true>::new(&[b, a]))
            } else {
                Rc::new(TestSetBool::<false>::new(&[b, a]))
            });
            // R(A) is a bool if it was one before, whichever path is taken.
            let ResumeArg::Type(before) = (yield YieldOp::Typeof(a)) else { unreachable!() };
            let after = if before.as_ltype() == Some(LType::Bool) { CType::Type(LType::Bool) } else { CType::Unknown };
            yield YieldOp::SetCTypes(vec![(a, after)]);
            arg = yield YieldOp::GetBlock(pc);
            let ResumeArg::BlockId(fallthrough) = arg else { unreachable!() };
            arg = yield YieldOp::GetBlock(pc + 1);
            let ResumeArg::BlockId(taken) = arg else { unreachable!() };
            arg = yield YieldOp::Select(vec![("taken", taken), ("fallthrough", fallthrough)]);
            return arg
        }
        // Nil is false, and everything else is true.
        arg = yield YieldOp::Guard(b, LType::Nil);
        let truthy = arg != ResumeArg::Matched;
        if truthy == (c != 0) {
            let ResumeArg::Type(t) = (yield YieldOp::Typeof(b)) else { unreachable!() };
            windowed!(copy TestSetMove, [], [], |owner, state, base| (from, out to) {
                *to = from;
            });
            yield YieldOp::ExecWindow(Rc::new(TestSetMove::new(&[b, a])));
            yield YieldOp::SetCTypes(vec![(a, t)]);
            arg = yield YieldOp::GetBlock(pc);
        } else {
            arg = yield YieldOp::GetBlock(pc + 1);
        }
        let ResumeArg::BlockId(target) = arg else { unreachable!() };
        arg = yield YieldOp::Jump(target);
        arg
    }
}

/// `R(A), ..., R(A+B-2) := the running vararg function's extra arguments`, or
/// with B = 0 all of them, the top just past them. `params` is how many fixed
/// parameters it has. See Note [Vararg frames].
pub fn emit_vararg(a: usize, b: usize, params: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::Exec(ResidualExec::framed("vararg", Rc::new(move |owner, state| {
            state.vararg(owner, a, b, params);
        })));
        if b == 0 {
            yield YieldOp::Clobber(a);
        } else {
            yield YieldOp::SetCTypes((a..a + b - 1).map(|slot| (slot, CType::Unknown)).collect());
        }
        arg
    }
}

/// Close every upvalue open into a slot from R(A) up.
pub fn emit_close(a: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::Exec(ResidualExec::new("close", Rc::new(move |owner, state| {
            let from = state.base + a;
            state.close_upvalues_from(owner, from);
        })).writing(&[]));
        yield YieldOp::Close(a);
        arg
    }
}

pub fn emit_move(dest: usize, src: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        // Into a slot holding its value already, nothing.
        if (yield YieldOp::HoldsValue(dest, src)) == ResumeArg::Matched {
            return ResumeArg::Start;
        }
        arg = yield YieldOp::Typeof(src);
        if let ResumeArg::Type(t) = arg.clone() {
            yield YieldOp::ExecWindow(Rc::new(Move::new(&[src, dest])));
            debug!("move {} = {} {:?}", dest, src, t);
            yield YieldOp::SetCTypes(vec![(dest, t)]);
            yield YieldOp::Copy(dest, src);
        } else {
            unreachable!();
        }
        return arg;
    }
}

/// No upvalue cell. See Note [Upvalue cells].
pub const NO_CELL: usize = usize::MAX;

// An upvalue's value, which JIT code also stores into its `cell`, if it has one.
windowed!(upvalues GetUpval, [index: usize, cell: usize], [], |owner, state, base| (out dest) {
    let _ = cell;
    let upval = state.upvalue(owner, index);
    debug!("upval {:?}", &upval);
    *dest = upval;
});
// An upvalue of `closure`, the closure an inlined call whose frame isn't made calls, known: the
// running closure is its caller's until it is. See Note [Inlined frames].
// An upvalue's value, which JIT code loads from its `cell`, holding it. See Note [Upvalue cells].
windowed!(upvalues UpvalCell, [index: usize, cell: usize], [], |owner, state, base| (out dest) {
    let _ = cell;
    *dest = state.upvalue(owner, index);
});
// A store into an upvalue, which JIT code also stores into its `cell`, if it has one. A closed
// upvalue is stored out of line.
windowed!(sets_upvalues SetUpval, [index: usize, cell: usize], [], |owner, state, base| (value) {
    let _ = cell;
    let upval = state.clos.ro(owner).upvalues[index].deref().ro(owner).clone();
    match upval {
        Upvalue::Open(o) => {
            debug_assert!(o < state.base, "open upvalue in the running frame");
            state.vals[o] = value;
            false
        },
        Upvalue::Closed(_) => true,
    }
} rejoin {
    let upval = state.clos.ro(owner).upvalues[index].deref().ro(owner).clone();
    let Upvalue::Closed(c) = upval else { unreachable!("an upvalue closed by its store") };
    set_closed(owner, c, value);
});

pub fn emit_getupval(a: usize, b: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        // An upvalue the context knows holds a native is that constant, not a
        // read. See Note [Fragile information].
        windowed!(reads NativeUpval, [bits: u64, index: usize], [], |owner, state, base| (out dest) {
            #[cfg(debug_assertions)]
            {
                // The code's closure, below its frame, which needn't be the running one: an
                // inlined call's frame isn't made until something observes it. See Note
                // [Inlined frames].
                let clos = match state.vals[state.base - 1].unbox() {
                    LValue::LClosure(clos) => clos,
                    _ => state.clos.clone(),
                };
                let held = match clos.ro(owner).upvalues[index].deref().ro(owner) {
                    Upvalue::Open(o) => state.vals[*o as usize],
                    Upvalue::Closed(c) => *c.ro(owner),
                };
                assert_eq!(held.bits(), bits, "fragile information: another native was assumed");
            }
            let _ = index;
            *dest = LBoxed::from_bits(bits);
        });
        // One a slot is known to still hold is a move from that slot, or
        // nothing if it is the destination.
        windowed!(reads HeldUpval, [index: usize], [], |owner, state, base| (from, out to) {
            #[cfg(debug_assertions)]
            {
                // The code's closure, below its frame, which needn't be the running one: an
                // inlined call's frame isn't made until something observes it. See Note
                // [Inlined frames].
                let clos = match state.vals[state.base - 1].unbox() {
                    LValue::LClosure(clos) => clos,
                    _ => state.clos.clone(),
                };
                let held = match clos.ro(owner).upvalues[index].deref().ro(owner) {
                    Upvalue::Open(o) => state.vals[*o as usize],
                    Upvalue::Closed(c) => *c.ro(owner),
                };
                assert_eq!(held.bits(), from.bits(), "fragile information: the slot was assumed to hold the upvalue");
            }
            let _ = index;
            *to = from;
        });
        // One of a closure a slot holds. See Note [Reaching values].
        windowed!(cells CalledUpval, [index: usize], [], |owner, state, base| (closure, out dest) {
            let LValue::LClosure(clos) = closure.unbox() else { unreachable!("an inlined call's closure") };
            *dest = state.upvalue_of(owner, &clos, index);
        });
        let ResumeArg::Reach(reach) = (yield YieldOp::Reach(crate::classes::Root::Upvalue(b as u8))) else { unreachable!("a reach") };
        // A load through the upvalue fills its cell. See Note [Upvalue cells].
        let fills = match reach {
            Reach::Upvalue { cell: Some(cell), .. } => Some(cell),
            _ => None,
        };
        match reach {
            Reach::Slot(slot) if slot == a as isize => {},
            Reach::Slot(slot) if slot >= 0 => {
                yield YieldOp::ExecWindow(Rc::new(HeldUpval::new(b, &[slot as usize, a])));
            },
            // A slot of a frame below. See Note [Inlined calls].
            Reach::Slot(slot) => {
                yield YieldOp::ExecWindow(Rc::new(Move::new(&[slot as usize, a])));
            },
            Reach::Native(bits) => {
                yield YieldOp::ExecWindow(Rc::new(NativeUpval::new(bits, b, &[a])));
            },
            Reach::Closure { slot, index } => {
                yield YieldOp::ExecWindow(Rc::new(CalledUpval::new(index, &[slot as usize, a])));
            },
            // See Note [Upvalue cells].
            Reach::Cell { cell, .. } => {
                yield YieldOp::ExecWindow(Rc::new(UpvalCell::new(b, cell, &[a])));
            },
            Reach::Upvalue { cell, .. } => {
                yield YieldOp::ExecWindow(Rc::new(GetUpval::new(b, cell.unwrap_or(NO_CELL), &[a])));
            },
            Reach::Unknown => unreachable!("an upvalue the code can't read"),
        }
        arg = yield YieldOp::LoadUpvalue(a, b);
        if let Some(cell) = fills {
            yield YieldOp::CellHolds(cell, a);
        }
        return arg;
    }
}

/// `R(A) := closure(KPROTO[Bx], R(A), ... ,R(A+n))`: a closure of the function's
/// prototype `bx`, its upvalues from the `upvalues` pseudo-instructions after it.
/// Continues at `next`, the instruction after them. See Note [Captured slots].
pub fn emit_closure(a: usize, bx: usize, upvalues: Vec<(Opcode, usize)>, next: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        let skip = !upvalues.is_empty();
        let captured = upvalues.clone();
        let upvalues = upvalues.clone();
        arg = yield YieldOp::Exec(ResidualExec::framed("closure", Rc::new(move |owner, state| {
            let proto = unsafe { &(&(*state.clos.ro(owner).prototype).prototypes.items)[bx] };
            let mut fresh = LClosure::new(proto as *const _);
            for &(from, b) in upvalues.iter() {
                let cell = if from == Opcode::MOVE {
                    let slot = state.base + b;
                    let open = state.upvals.binary_search_by_key(&slot, |(upval, _)| match upval {
                        Upvalue::Open(o) => *o,
                        Upvalue::Closed(_) => unreachable!("a closed upvalue in the open list"),
                    });
                    match open {
                        Ok(at) => state.upvals[at].1[0].clone(),
                        Err(at) => {
                            let cell = Tc::new(Upvalue::Open(slot));
                            state.upvals.insert(at, (Upvalue::Open(slot), vec![cell.clone()].into()));
                            cell
                        }
                    }
                } else {
                    state.clos.ro(owner).upvalues[b].clone()
                };
                fresh.upvalues.push(cell);
            }
            state.vals[state.base + a] = LBoxed::box_lvalue(LValue::LClosure(Tc::new(fresh)));
        })).writing(&[a]));
        yield YieldOp::SetTypes(vec![(a, LType::Closure)]);
        yield YieldOp::Captures(a, captured.clone());
        yield YieldOp::CollectGarbage;
        if skip {
            arg = yield YieldOp::GetBlockKeeping(next, a);
            let ResumeArg::BlockId(target) = arg else { unreachable!() };
            arg = yield YieldOp::Jump(target);
        }
        arg
    }
}

/// Store into a closed upvalue's cell. Out of line: its write barrier's marking
/// dispatches through a jump table, which a stencil can't hold.
#[inline(never)]
fn set_closed<'src, 'intern>(owner: &mut Owner, cell: Tc<LBoxed<'src, 'intern>>, value: LBoxed<'src, 'intern>) {
    cell.replace(owner, value);
}

/// `UpValue[B] := R(A)`. See Note [Captured slots].
pub fn emit_setupval(a: usize, b: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        let cell = match yield YieldOp::UpvalueCell(b) {
            ResumeArg::Cell(cell, _) => cell,
            _ => NO_CELL,
        };
        arg = yield YieldOp::ExecWindow(Rc::new(SetUpval::new(b, cell, &[a])));
        yield YieldOp::Effect(Effect::SetUpvalue(b));
        yield YieldOp::UpvalueHolds(b, a);
        if cell != NO_CELL {
            yield YieldOp::CellHolds(cell, a);
        }
        arg
    }
}

/// `R(A+1) := R(B); R(A) := R(B)[RK(C)]`: the move first, as the method's load
/// overwrites `R(B)` when `B` is `A`.
pub fn emit_self(a: usize, b: usize, c: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        let mut moveself = emit_move(a + 1, b);
        drain!(moveself, arg);
        let mut getmem = emit_gettable(a, b, c);
        drain!(getmem, arg);
        ResumeArg::Start
    }
}

// The narrowing of a double an i32 holds exactly to the integer encoding, in
// place, on its hot path; on its cold path the double stays. See Note
// [Narrowing].
windowed!(ToInteger, [], [], |owner, state, base, tag| (inout v) {
    let d = v.as_double();
    if crate::lboxed::is_integer(d) {
        *v = LBoxed::from_int_tagged(d as i32, tag);
        false
    } else {
        core::intrinsics::cold_path();
        true
    }
} cold {
    1
});

// A known constant stored again in the double encoding. See Note [Widening].
windowed!(WidenK, [value: i32], [], |owner, state, base| (out dest) {
    *dest = LBoxed::from_double(value as f64);
});

pub fn emit_forprep(a: usize, sbx: i32, pc: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        debug!("forprep {a} {sbx} {pc}");
        // An integer loop's index, limit and step are integers: find out which
        // are, and narrow a double an i32 holds exactly to one. See Note
        // [Narrowing].
        for slot in a..a + 3 {
            if (yield YieldOp::GuardCType(slot, CType::Type(LType::Integer))) != ResumeArg::Matched {
                yield YieldOp::Narrow(slot);
            }
        }
        let mut sub = emit_numeric(Opcode::SUB, a, a, a + 2);
        drain!(sub, arg);
        arg = yield YieldOp::GetBlock(((pc as isize) + sbx as isize) as usize);
        let ResumeArg::BlockId(target) = arg else { unreachable!() };
        yield YieldOp::Jump(target);
        return arg;
    }
}

// FORLOOP's test, reading its index, limit and step in the integer encoding as
// `II`, `LI` and `SI` say (see Note [Integers]), and comparing them as integers
// if all are. See Note [Loop variable].
crate::window::windowed!(select ForLoop, [], [II: bool, LI: bool, SI: bool], |owner, state, base, tag| (idx, limit, step) {
    let comp = if II && LI && SI {
        let (nidx, nlimit, nstep) = (idx.as_int(), limit.as_int(), step.as_int());
        if nstep < 0 { nlimit <= nidx } else { nidx <= nlimit }
    } else {
        let (nidx, nlimit, nstep) = (number::<II>(idx, tag), number::<LI>(limit, tag), number::<SI>(step, tag));
        if nstep < 0.0 { nlimit <= nidx } else { nidx <= nlimit }
    };
    if comp { 0 } else { 1 }
});

/// `ForLoop`, reading integers as `ii`, `li` and `si` say.
fn for_loop(ii: bool, li: bool, si: bool, operands: &[usize]) -> Rc<dyn Window> {
    match (ii, li, si) {
        (false, false, false) => Rc::new(ForLoop::<false, false, false>::new(operands)),
        (false, false, true) => Rc::new(ForLoop::<false, false, true>::new(operands)),
        (false, true, false) => Rc::new(ForLoop::<false, true, false>::new(operands)),
        (false, true, true) => Rc::new(ForLoop::<false, true, true>::new(operands)),
        (true, false, false) => Rc::new(ForLoop::<true, false, false>::new(operands)),
        (true, false, true) => Rc::new(ForLoop::<true, false, true>::new(operands)),
        (true, true, false) => Rc::new(ForLoop::<true, true, false>::new(operands)),
        (true, true, true) => Rc::new(ForLoop::<true, true, true>::new(operands)),
    }
}

// Note [Loop variable]
// ~~~~~~~~~~~~~~~~~~~~
// Lua sets a numeric for loop's variable to its index only when the loop
// continues, but the variable is local to the loop's body: after the loop exits
// nothing reads it before writing it, and a closure capturing it has it closed
// (`CLOSE`) at the end of each iteration, before FORLOOP runs. So FORLOOP sets it
// before its test, on both edges, as a move of the index: the variable and the
// index are one value, which the window keeps in one register.

pub fn emit_forloop(a: usize, sbx: i32, pc: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        debug!("forloop {a} {sbx} {pc}");
        debug!("{} {}", a, sbx);
        let mut add = emit_numeric(Opcode::ADD, a, a, a + 2);
        drain!(add, arg);

        // Each decoded from the encoding it is in. See Note [Integers].
        let idx_number = yield YieldOp::GuardCType(a, CType::Number);
        let limit_number = yield YieldOp::GuardCType(a + 1, CType::Number);
        let step_number = yield YieldOp::GuardCType(a + 2, CType::Number);

        match (idx_number, limit_number, step_number) {
            (ResumeArg::Matched, ResumeArg::Matched, ResumeArg::Matched) => {
                let (ii, li, si) = (integer_encoded!(a), integer_encoded!(a + 1), integer_encoded!(a + 2));
                let mut var = emit_move(a + 3, a);
                drain!(var, arg);
                use dynasmrt::{dynasm, DynasmApi, DynasmLabelApi};
                // All three integers, the step a known constant: the compare its sign picks. Exit 1
                // leaves the loop.
                crate::emitted::emitted!(select ForLoopInt, [], [UP: bool], |ops, exits| (idx, limit) {
                    dynasm!(ops ; .arch x64 ; cmp Rd(idx), Rd(limit));
                    if UP {
                        dynasm!(ops ; .arch x64 ; jg =>exits.exit1);
                    } else {
                        dynasm!(ops ; .arch x64 ; jl =>exits.exit1);
                    }
                });
                let step = if ii && li && si { yield YieldOp::KnownInteger(a + 2) } else { ResumeArg::Failed };
                if let ResumeArg::Integer(step) = step {
                    let operands = &[a, a + 1];
                    yield YieldOp::Emit(if step < 0 { Rc::new(ForLoopInt::<false>::new(operands)) } else { Rc::new(ForLoopInt::<true>::new(operands)) });
                } else {
                    yield YieldOp::ExecWindow(for_loop(ii, li, si, &[a, a + 1, a + 2]));
                }
            },
            _ => {
                yield YieldOp::Exec(ResidualExec::new("forloop_other", Rc::new(move |owner, state| {
                    panic!("forloop induction variable metamethod");
                })));
                yield YieldOp::SetCTypes(vec![(a + 3, CType::Unknown)]);
            },
        }
        // The targets are versioned for the context the op leaves, with the loop
        // variable's type set.
        // TODO: `comp` metamethods? which may invalidate the types that our resolved
        // blocks are compatible for? i think they're fine because they're on the stack whatever
        arg = yield YieldOp::GetBlock(pc);
        let ResumeArg::BlockId(fallthrough) = arg else { unreachable!() };
        arg = yield YieldOp::GetBlock((pc as isize + sbx as isize) as usize);
        let ResumeArg::BlockId(taken) = arg else { unreachable!() };
        // For debug tracing, statically document that we have two outgoing edges
        yield YieldOp::Select(vec![("forloop_start", taken), ("forloop_finish", fallthrough)]);
        arg
    }
}

pub fn emit_call(a: usize, b: usize, c: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        arg = yield YieldOp::Guard(a, LType::Closure);
        if arg != ResumeArg::Matched {
            arg = yield YieldOp::Exec(ResidualExec::new("call_meta", Rc::new(move |owner, state| {
                debug!("??? {arg:?}");
                panic!("call metamethod {} {:?} {:?}", a, &state.vals, &state.vals[state.base + a])
            })));
            return arg;
        }
        // A native's window op assumes its arguments' type: guard them to it, so an
        // argument of unknown type is discovered, and the call can run as the op if
        // it has it. See Note [Native windows].
        if let ResumeArg::WindowArgs(end, args) = (yield YieldOp::NativeWindowArgs(a, b, c)) {
            for slot in a + 1..end {
                yield YieldOp::GuardCType(slot, args.clone());
            }
        }
        // TODO: track concrete function targets at the type level, and emit a YieldOp::Dispatch
        // guard here for specializing the call + return continuation for each one.
        // The specializer ends the instruction at the call, and clears the hazards
        // itself: the generator isn't resumed after it.
        arg = yield YieldOp::Call(CallTarget::Dynamic(a, b, c));
        arg
    }
}

/// A generic `for`'s step: `R(A+3), ..., R(A+2+C) := R(A)(R(A+1), R(A+2))`; then
/// if R(A+3) isn't nil, `R(A+2) := R(A+3)`, else skip the next instruction (the
/// jump back to the loop's body). `pc` is the next instruction's.
pub fn emit_tforloop(a: usize, c: usize, pc: usize) -> impl Coroutine<ResumeArg, Yield = YieldOp, Return = ResumeArg> + Clone + Unpin {
    #[coroutine]
    move |mut arg: ResumeArg| {
        windowed!(copy ForInMove, [], [], |owner, state, base| (from, out to) {
            *to = from;
        });
        // The iterator, its state and the control variable, called.
        let f = a + 3;
        for i in 0..3 {
            let ResumeArg::Type(t) = (yield YieldOp::Typeof(a + i)) else { unreachable!() };
            yield YieldOp::ExecWindow(Rc::new(ForInMove::new(&[a + i, f + i])));
            yield YieldOp::SetCTypes(vec![(f + i, t)]);
            yield YieldOp::Copy(f + i, a + i);
        }
        arg = yield YieldOp::Guard(f, LType::Closure);
        if arg != ResumeArg::Matched {
            arg = yield YieldOp::Exec(ResidualExec::new("call_meta", Rc::new(move |owner, state| {
                panic!("call metamethod {} {:?}", f, &state.vals[state.base + f])
            })));
            return arg;
        }
        // As a call's. See Note [Native windows].
        if let ResumeArg::WindowArgs(end, args) = (yield YieldOp::NativeWindowArgs(f, 3, c + 1)) {
            for slot in f + 1..end {
                yield YieldOp::GuardCType(slot, args.clone());
            }
        }
        // A native iterator the context knows compiles its call itself. See Note [Native
        // generators].
        let native = match (yield YieldOp::Typeof(f)) {
            ResumeArg::Type(CType::NativeFunction(nf)) if !nf.is_protected_call() => nf.generator().map(|generator| generator(nf, f, 3, c + 1)),
            _ => None,
        };
        match native {
            Some(mut call) => { drain!(call, arg); }
            None => arg = yield YieldOp::CallResume(CallTarget::Dynamic(f, 3, c + 1)),
        }
        arg = yield YieldOp::Guard(f, LType::Nil);
        if arg == ResumeArg::Matched {
            arg = yield YieldOp::GetBlock(pc + 1);
            let ResumeArg::BlockId(done) = arg else { unreachable!() };
            arg = yield YieldOp::Jump(done);
            return arg;
        }
        // The loop's variables, as a numeric loop's, are narrowed where an integer
        // can be. See Note [Narrowing].
        for slot in f..f + c {
            yield YieldOp::Narrow(slot);
        }
        let ResumeArg::Type(t) = (yield YieldOp::Typeof(f)) else { unreachable!() };
        yield YieldOp::ExecWindow(Rc::new(ForInMove::new(&[f, a + 2])));
        yield YieldOp::SetCTypes(vec![(a + 2, t)]);
        yield YieldOp::Copy(a + 2, f);
        arg
    }
}

/// The array part slot of a `CType::Type(LType::Integer)` key. Keys below 1 wrap past any
/// array part.
#[inline(always)]
pub(crate) fn integer_slot(i: i32) -> usize {
    (i as i64 - 1) as usize
}
