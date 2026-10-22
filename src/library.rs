//! The parts of Lua's standard library (and LuaJIT's `bit`, `table.new` and
//! `table.clear` extensions) that lunacy has, as natives in the global table.
//! See Note [Library natives].

use std::cell::{Cell, RefCell};
use std::io::Write;

use indexmap::IndexMap;

use crate::gc::Gc;
use crate::lboxed::LBoxed;
use crate::vm::{FVec, IStr, InternString, InternedHasher, LType, LValue, NClosure, Table, Tc, Userdata};
use crate::vm::NativeOp;
use crate::patterns::{self, Capture};

// Note [Library natives]
// ~~~~~~~~~~~~~~~~~~~~~~
// A native gets its arguments and the slots for its results as two views of the
// stack, which overlap: the results start at the called function's slot, just
// below the arguments. So each native copies its arguments before writing any
// result, and fills every result slot the caller asked for, with nil past its
// own results, and returns how many results it has: a caller taking all of them
// (`C` = 0) reads up to the stack top, which is set from that count. There are
// only as many result slots as the call's function and arguments take, so a
// native can't return more results than that yet.
//
// A native given the owner mutable can write any object the program can see,
// in ways the specializer can't model, so a call to one is assumed to have done
// anything. A pure native is given the owner shared: it can read any object, and
// make new ones, but write none the program could already see, so a call to one
// has no effects the specializer tracks.
//
// A native can declare that its only result is one of its arguments
// (`setmetatable`'s table). A call to it then knows its result's type from the
// argument's, and a return of it in tail position knows what it returns (Note
// [Call continuations]).
//
// What a native can't be, as it keeps state between calls (`string.gmatch`'s
// iterator), calls a function (`string.gsub`'s replacement, `table.sort`'s
// order), or stores a string it was given as a key (`rawset`), is written in Lua
// (src/library.lua), which the VM runs before each program, in its global
// environment.
//
// Natives are plain functions, with no intern arena and no global table, so the
// strings they make are owned, not interned. `require` finds the built-in
// modules in `MODULES`, registered by `globals` from the values it installs,
// which the global table keeps alive.

thread_local! {
    /// The built-in modules `require` returns, by name, as installed by the
    /// latest `globals`. Their lifetimes are erased; the global table holding
    /// them outlives every call of `require` that can see them.
    static MODULES: RefCell<Vec<(&'static str, LBoxed<'static, 'static>)>> = const { RefCell::new(Vec::new()) };
}

// Note [Native windows]
// ~~~~~~~~~~~~~~~~~~~~~
// A native whose work fits a window op can offer one for a call's arity
// (`NClosure::windowed`), with the type its arguments must have and its
// result's type. A call the specializer knows is to it (a `NativeFunction`
// ctype, which `NativeGuard` checks) guards its arguments to that type (a
// guard the context answers statically, for an argument already known, or a
// discovery thunk, for one of unknown type), and with every argument of that
// type runs as that op, reading its arguments' slots and writing its
// result's slot, the function's, in the register window: no flush and no call.
// The op assumes the arguments' type, unchecked, and the result has its type.
// The native picks the op by which arguments the context knows are in the
// integer encoding (`CType::Type(LType::Integer)`, `ints`), which it may read as they are,
// as the bit library's do, whose results are integers too; it reads any other
// number in either encoding.
// Any other call to the native is an ordinary `NativeCall`. The bit library's
// natives offer one for one result from their fixed arities, of numbers,
// computing it as the native does (`bit1`, `bit2`). A call taking every result
// (C = 0) gets exactly the one, and a call taking its arguments up to the top
// (B = 0) has a fixed arity when the specializer knows the top. See Note [Known
// top].

/// An error with the message `message`. See Note [Errors].
fn error_value<'s, 'i>(message: String) -> LBoxed<'s, 'i> {
    string(message.into_bytes())
}

/// `type`'s name for a value's type.
pub(crate) fn type_name(v: LBoxed) -> &'static [u8] {
    match v.unbox() {
        LValue::Nil => b"nil",
        LValue::Bool(_) => b"boolean",
        LValue::Integer(_) | LValue::Double(_) => b"number",
        LValue::InternedString(_) | LValue::OwnedString(_) => b"string",
        LValue::Table(_) => b"table",
        LValue::LClosure(_) | LValue::NClosure(_) => b"function",
        LValue::Userdata(_) => b"userdata",
    }
}

/// A capture of a match in `src`: its bytes, or its position. See Note
/// [Patterns].
fn capture<'s, 'i>(src: &[u8], capture: Capture) -> LBoxed<'s, 'i> {
    match capture {
        Capture::Bytes(range) => string(src[range].to_vec()),
        Capture::Position(at) => LBoxed::from_int(at as i32),
    }
}

/// Where `string.find` and `string.match` start, from their `init`
/// argument: 1-based and negative from the end, clamped to the string.
fn init(len: usize, v: LBoxed) -> usize {
    let init = number_or(v, 1.0) as i64;
    let init = if init < 0 { init + len as i64 + 1 } else { init };
    (init - 1).clamp(0, len as i64) as usize
}

/// `string.gsub`'s replacement string for a match: `%0` to `%9` its captures,
/// `%` and anything else that byte.
fn substitute(src: &[u8], replacement: &[u8], found: &patterns::Found) -> Result<Vec<u8>, String> {
    let mut out = vec![];
    let mut bytes = replacement.iter();
    while let Some(&b) = bytes.next() {
        if b != b'%' {
            out.push(b);
            continue;
        }
        match bytes.next().copied().unwrap_or(0) {
            b'0' => out.extend_from_slice(&src[found.range.clone()]),
            d @ b'1'..=b'9' => match found.capture((d - b'1') as usize)? {
                Capture::Bytes(range) => out.extend_from_slice(&src[range]),
                Capture::Position(at) => out.extend_from_slice(at.to_string().as_bytes()),
            },
            other => out.push(other),
        }
    }
    Ok(out)
}

/// A native computing its results from its arguments. See Note [Library natives].
/// With `pure`, given the owner shared, so it writes no object the program can
/// see; with `window:`, also a window op for calls to it, which LBBV runs. See
/// Note [Native windows].
macro_rules! native {
    (pure window: $window:expr, |$owner:ident, $args:ident| $body:expr) => {
        LValue::NClosure(NClosure::pure_windowed(native!(@fn $owner, $args, $body), $window))
    };
    (pure generator: $generator:expr, |$owner:ident, $args:ident| $body:expr) => {
        LValue::NClosure(NClosure::pure_generated(native!(@fn $owner, $args, $body), $generator))
    };
    (pure |$owner:ident, $args:ident| $body:expr) => {
        LValue::NClosure(NClosure::pure(native!(@fn $owner, $args, $body)))
    };
    (returns: $arg:expr, |$owner:ident, $args:ident| $body:expr) => {
        LValue::NClosure(NClosure::returning(native!(@fn $owner, $args, $body), $arg))
    };
    (generator: $generator:expr, |$owner:ident, $args:ident| $body:expr) => {
        LValue::NClosure(NClosure::generated(native!(@fn $owner, $args, $body), $generator))
    };
    (|$owner:ident, $args:ident| $body:expr) => {
        LValue::NClosure(NClosure::new(native!(@fn $owner, $args, $body)))
    };
    (@fn $owner:ident, $args:ident, $body:expr) => {
        |mut seq, args, returns, $owner| {
            // The arguments in place on the stack, read before the results are written.
            let $args: &[LBoxed<'_, '_>] = args.ro(&seq);
            let mut results: Vec<LBoxed<'_, '_>> = $body;
            let _ = &$owner;
            let returns = returns.rw(&mut seq);
            let count = results.len().min(returns.len());
            for (slot, result) in returns.iter_mut().zip(results.drain(..)) {
                *slot = result;
            }
            Ok(count)
        }
    };
}

/// What a file userdata is: the bytes of a file opened for reading, how far it has been read, and
/// whether it's closed; or the process's standard output or error.
enum File {
    Read { bytes: Vec<u8>, at: Cell<usize>, closed: Cell<bool> },
    Stdout,
    Stderr,
}

/// A new file userdata of `file`, with the files' metatable.
fn file<'s, 'i>(file: File) -> LBoxed<'s, 'i> {
    let metatable = FILE_METATABLE.with(|m| m.get()).expect("the files' metatable, made with the globals");
    // SAFETY: only the lifetimes change; `io.stdout` keeps the metatable alive.
    let metatable = unsafe { std::mem::transmute::<LBoxed<'static, 'static>, LBoxed<'s, 'i>>(metatable) }.as_table();
    LBoxed::box_lvalue(LValue::Userdata(Tc::new(Userdata::with_data(metatable, file))))
}

/// Run `f` on the file `v` is, as the method `name`'s first argument, or its error.
fn with_file<'s, 'i, T>(owner: &crate::Owner, v: LBoxed<'s, 'i>, name: &str, f: impl FnOnce(&File) -> Result<T, LBoxed<'s, 'i>>) -> Result<T, LBoxed<'s, 'i>> {
    let LValue::Userdata(u) = v.unbox() else { return Err(error_value(format!("bad argument #1 to '{name}' (FILE* expected)"))) };
    match u.ro(owner).data::<File>() {
        Some(File::Read { closed, .. }) if closed.get() => Err(error_value("attempt to use a closed file".into())),
        Some(file) => f(file),
        None => Err(error_value(format!("bad argument #1 to '{name}' (FILE* expected)"))),
    }
}

/// Write `values` as `io.write` does, to `out`.
fn write_values(out: &mut dyn std::io::Write, values: &[LBoxed<'_, '_>]) {
    for &v in values {
        out.write_all(&bytes(&v)).expect("writing output");
    }
}

/// `pairs(t)` and `ipairs(t)`'s argument, which must be a table.
fn iterated<'s, 'i>(args: &[LBoxed<'s, 'i>], name: &str) -> Result<LBoxed<'s, 'i>, LBoxed<'s, 'i>> {
    let t = arg(args, 0);
    match t.unbox() {
        LValue::Table(_) => Ok(t),
        _ => Err(error_value(format!("bad argument #1 to '{name}' (table expected, got {})", String::from_utf8_lossy(type_name(t))))),
    }
}

/// The iterator `pairs` returns, `next`, or `ipairs`'s.
fn iterator(ipairs: bool) -> NClosure {
    let (next, ipairs_next) = ITERATORS.with(|iterators| iterators.get()).expect("the iterators, made with the globals");
    if ipairs { ipairs_next } else { next }
}

thread_local! {
    /// `next` and `ipairs`'s iterator, which `pairs` and `ipairs` return: made with the globals.
    static ITERATORS: Cell<Option<(NClosure, NClosure)>> = const { Cell::new(None) };

    /// The files' metatable, made with the globals, whose `__index` has their methods. Its
    /// lifetimes are erased; `io.stdout`, which has it, keeps it alive.
    static FILE_METATABLE: Cell<Option<LBoxed<'static, 'static>>> = const { Cell::new(None) };

    /// `math.random`'s state: xorshift64, which `math.randomseed` reseeds.
    static RANDOM: Cell<u64> = const { Cell::new(0x2545_f491_4f6c_dd1d) };
}

/// The next number `math.random` draws on, in [0, 1).
fn random() -> f64 {
    RANDOM.with(|state| {
        let mut x = state.get();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        state.set(x);
        (x >> 11) as f64 / (1u64 << 53) as f64
    })
}

/// One conversion of `string.format` through C's `snprintf`, as Lua's is:
/// `spec` its flags, width and precision, `conv` the conversion with any
/// length modifier.
fn c_format(spec: &[u8], conv: &str, value: CArg) -> Vec<u8> {
    let format = std::ffi::CString::new([b"%", spec, conv.as_bytes()].concat()).expect("a format without NUL");
    let mut buf = vec![0u8; 64];
    loop {
        // SAFETY: `format` has the one conversion `value` is the argument of.
        let n = unsafe {
            match value {
                CArg::Int(v) => libc::snprintf(buf.as_mut_ptr().cast(), buf.len(), format.as_ptr(), v as libc::c_longlong),
                CArg::Char(v) => libc::snprintf(buf.as_mut_ptr().cast(), buf.len(), format.as_ptr(), v as libc::c_int),
                CArg::Double(v) => libc::snprintf(buf.as_mut_ptr().cast(), buf.len(), format.as_ptr(), v as libc::c_double),
            }
        } as usize;
        if n < buf.len() {
            buf.truncate(n);
            return buf;
        }
        buf.resize(n + 1, 0);
    }
}

#[derive(Clone, Copy)]
enum CArg {
    Int(i64),
    Char(i32),
    Double(f64),
}

/// `string.format(fmt, ...)`.
fn format(fmt: &[u8], args: &[LBoxed]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut next = 0;
    let mut i = 0;
    while i < fmt.len() {
        if fmt[i] != b'%' {
            out.push(fmt[i]);
            i += 1;
            continue;
        }
        i += 1;
        if fmt.get(i) == Some(&b'%') {
            out.push(b'%');
            i += 1;
            continue;
        }
        let start = i;
        while i < fmt.len() && b"-+ #0".contains(&fmt[i]) {
            i += 1;
        }
        while i < fmt.len() && (fmt[i].is_ascii_digit() || fmt[i] == b'.') {
            i += 1;
        }
        let spec = &fmt[start..i];
        let conv = *fmt.get(i).unwrap_or_else(|| panic!("string.format: a format ending in its conversion's spec"));
        i += 1;
        let value = arg(args, next);
        next += 1;
        match conv {
            b'd' | b'i' => out.extend(c_format(spec, "lld", CArg::Int(number(value) as i64))),
            b'u' | b'o' | b'x' | b'X' => out.extend(c_format(spec, &format!("ll{}", conv as char), CArg::Int(number(value) as i64))),
            b'c' => out.extend(c_format(spec, "c", CArg::Char(number(value) as i32))),
            b'e' | b'E' | b'f' | b'g' | b'G' => out.extend(c_format(spec, &(conv as char).to_string(), CArg::Double(number(value)))),
            b's' => {
                let s = bytes(&value);
                let text = String::from_utf8_lossy(spec).into_owned();
                let (width, precision) = match text.split_once('.') {
                    Some((w, p)) => (w, p.parse::<usize>().ok()),
                    None => (text.as_str(), None),
                };
                let s = &s[..precision.map_or(s.len(), |p| p.min(s.len()))];
                let left = width.contains('-');
                let width: usize = width.trim_start_matches(|c: char| !c.is_ascii_digit()).parse().unwrap_or(0);
                let pad = width.saturating_sub(s.len());
                if !left {
                    out.extend(std::iter::repeat_n(b' ', pad));
                }
                out.extend_from_slice(s);
                if left {
                    out.extend(std::iter::repeat_n(b' ', pad));
                }
            }
            b'q' => {
                out.push(b'"');
                for &b in bytes(&value).iter() {
                    match b {
                        b'"' | b'\\' | b'\n' => out.extend([b'\\', b]),
                        b'\r' => out.extend(b"\\r"),
                        0 => out.extend(b"\\000"),
                        b => out.push(b),
                    }
                }
                out.push(b'"');
            }
            conv => panic!("string.format: no conversion '%{}'", conv as char),
        }
    }
    out
}

/// `math`'s natives beside those `Vm::global_env` defines.
pub fn math_natives<'s, 'i>() -> Vec<(&'static str, LValue<'s, 'i>)> {
    macro_rules! math1 {
        ($op:ident) => {
            native!(pure window: math1_window::<$op>, |owner, args| vec![math1_boxed::<$op>(number(arg(&args, 0)))])
        };
    }
    vec![
        ("floor", native!(pure generator: whole_generator::<FLOOR>, |owner, args| vec![math1_boxed::<FLOOR>(number(arg(&args, 0)))])),
        ("ceil", native!(pure generator: whole_generator::<CEIL>, |owner, args| vec![math1_boxed::<CEIL>(number(arg(&args, 0)))])),
        ("sqrt", math1!(SQRT)),
        ("abs", native!(pure generator: abs_generator, |owner, args| vec![abs_boxed(arg(&args, 0))])),
        ("sin", math1!(SIN)),
        ("cos", math1!(COS)),
        ("tan", math1!(TAN)),
        ("random", native!(pure |owner, args| {
            let r = random();
            // A whole number from a range, in the integer encoding where an i32
            // holds it: the code using it computes on an integer. See Note
            // [Narrowing].
            vec![match args.len() {
                0 => LBoxed::from_double(r),
                1 => LBoxed::from_number((r * number(args[0]).floor()).floor() + 1.0),
                _ => {
                    let (m, n) = (number(args[0]).floor(), number(args[1]).floor());
                    LBoxed::from_number(m + (r * (n - m + 1.0)).floor())
                }
            }]
        })),
        ("randomseed", native!(pure |owner, args| {
            // Never zero, which xorshift stays at.
            RANDOM.with(|state| state.set(number(arg(&args, 0)).to_bits() ^ 0x9e37_79b9_7f4a_7c15 | 1));
            vec![]
        })),
        ("max", native!(pure |owner, args| vec![LBoxed::from_double(args.iter().map(|&v| number(v)).fold(f64::NEG_INFINITY, f64::max))])),
        ("min", native!(pure |owner, args| vec![LBoxed::from_double(args.iter().map(|&v| number(v)).fold(f64::INFINITY, f64::min))])),
    ]
}

fn arg<'s, 'i>(args: &[LBoxed<'s, 'i>], i: usize) -> LBoxed<'s, 'i> {
    args.get(i).copied().unwrap_or(LBoxed::NIL)
}

fn number(v: LBoxed) -> f64 {
    v.as_number().unwrap_or_else(|| not_a_number(v))
}

/// Out of line: formatting the argument unboxes it, which callers needn't inline.
#[cold]
#[inline(never)]
fn not_a_number(v: LBoxed) -> ! {
    unimplemented!("a number argument, not {:?}", v.unbox())
}

/// An optional number argument.
fn number_or(v: LBoxed, default: f64) -> f64 {
    if v.is_nil() { default } else { number(v) }
}

/// A string or number argument's bytes, as `..` would convert it.
/// A string's are borrowed for as long as `v` is, a number's made.
fn bytes<'a>(v: &'a LBoxed<'_, '_>) -> std::borrow::Cow<'a, [u8]> {
    match v.unbox() {
        LValue::InternedString(s) => std::borrow::Cow::Borrowed(s.into_ref().as_bytes()),
        // The cell is `v`'s, so it lives as long as `v` is borrowed, and its bytes never change.
        LValue::OwnedString(s) => std::borrow::Cow::Borrowed(unsafe { core::slice::from_raw_parts(s.as_slice().as_ptr(), s.as_slice().len()) }),
        LValue::Integer(i) => std::borrow::Cow::Owned(format!("{}", i).into_bytes()),
        LValue::Double(n) => std::borrow::Cow::Owned(format!("{}", n.0).into_bytes()),
        other => unimplemented!("a string argument, not {other:?}"),
    }
}

/// Argument `i`'s bytes, as `bytes`, borrowed from the arguments.
fn arg_bytes<'a>(args: &'a [LBoxed<'_, '_>], i: usize) -> std::borrow::Cow<'a, [u8]> {
    match args.get(i) {
        Some(v) => bytes(v),
        None => unimplemented!("a string argument, not Nil"),
    }
}

fn string<'s, 'i>(bytes: Vec<u8>) -> LBoxed<'s, 'i> {
    LBoxed::box_lvalue(LValue::OwnedString(Gc::string(&bytes)))
}

/// A table argument.
fn table<'s, 'i>(v: LBoxed<'s, 'i>) -> Tc<Table<'s, 'i>> {
    v.as_table().unwrap_or_else(|| unimplemented!("a table argument, not {:?}", v.unbox()))
}

/// Lua's string positions, 1-based and negative from the end, clamped to a
/// string of `len` bytes: the half-open byte range for `i..=j`.
fn span(len: usize, i: f64, j: f64) -> std::ops::Range<usize> {
    let at = |p: f64| if p < 0.0 { len as f64 + p + 1.0 } else { p };
    let (i, j) = (at(i).max(1.0), at(j).min(len as f64));
    if i > j { 0..0 } else { i as usize - 1..j as usize }
}

/// LuaJIT's `bit.tobit`: a number as a 32-bit integer, rounded to nearest (ties
/// to even) and wrapping, as LuaJIT computes it: the low bits of the number
/// plus 2^52 + 2^51.
#[inline(always)]
fn tobit(v: LBoxed) -> i32 {
    to_bit(number(v))
}

#[inline(always)]
fn to_bit(n: f64) -> i32 {
    (n + 6755399441055744.0).to_bits() as u32 as i32
}

const FLOOR: u8 = 0;
const CEIL: u8 = 1;
const SQRT: u8 = 2;
const ABS: u8 = 3;
const SIN: u8 = 4;
const COS: u8 = 5;
const TAN: u8 = 6;

/// A one-number function of the math library.
#[inline(always)]
fn math1<const OP: u8>(x: f64) -> f64 {
    match OP {
        FLOOR => x.floor(),
        CEIL => x.ceil(),
        SQRT => x.sqrt(),
        ABS => x.abs(),
        SIN => x.sin(),
        COS => x.cos(),
        TAN => x.tan(),
        _ => unreachable!(),
    }
}

/// `math1::<OP>`'s result, a double like every number a native computes, but
/// floor's and ceil's: a whole number, in the integer encoding where an i32
/// holds it, so the code using it computes on an integer. See Note [Narrowing].
#[inline(always)]
fn math1_boxed<'s, 'i, const OP: u8>(x: f64) -> LBoxed<'s, 'i> {
    match OP {
        FLOOR | CEIL => LBoxed::from_number(math1::<OP>(x)),
        _ => LBoxed::from_double(math1::<OP>(x)),
    }
}

crate::window::windowed!(MathUnary, [], [OP: u8, X: bool], |owner, state, base| (x, out r) {
    let x = if X { (unsafe { x.as_int() }) as f64 } else { unsafe { checked_number(x) } };
    *r = math1_boxed::<OP>(x);
});

/// `math1::<OP>` as a window op, for a call with one number and one result: its
/// argument in the encoding it has (`ints`).
fn math1_window<const OP: u8>(a: usize, b: u16, c: u16, ints: &[bool]) -> Option<NativeOp> {
    if !(b == 2 && c == 2) {
        return None;
    }
    let operands = [a + 1, a];
    let window: std::rc::Rc<dyn crate::window::Window> = if ints[0] {
        std::rc::Rc::new(MathUnary::<OP, true>::new(&operands))
    } else {
        std::rc::Rc::new(MathUnary::<OP, false>::new(&operands))
    };
    Some(NativeOp { window, args: crate::specialize::CType::Number, result: crate::specialize::CType::Type(LType::Double) })
}

/// A number argument of a window op, which the specializer checked. See Note
/// [Native windows].
#[inline(always)]
unsafe fn checked_number(v: LBoxed) -> f64 {
    let Some(n) = v.as_number() else { unsafe { core::hint::unreachable_unchecked() } };
    n
}

fn bit_result<'s, 'i>(x: i32) -> Vec<LBoxed<'s, 'i>> {
    vec![LBoxed::from_int(x)]
}

// The bit operations, by the `OP` of their window ops.
const TOBIT: u8 = 0;
const BNOT: u8 = 1;
const BSWAP: u8 = 2;
const BAND: u8 = 0;
const BOR: u8 = 1;
const BXOR: u8 = 2;
const LSHIFT: u8 = 3;
const RSHIFT: u8 = 4;
const ARSHIFT: u8 = 5;
const ROL: u8 = 6;
const ROR: u8 = 7;

/// A one-operand bit operation.
#[inline(always)]
fn bit1<const OP: u8>(x: i32) -> i32 {
    match OP {
        TOBIT => x,
        BNOT => !x,
        BSWAP => x.swap_bytes(),
        _ => unreachable!(),
    }
}

/// A two-operand bit operation.
#[inline(always)]
fn bit2<const OP: u8>(x: i32, y: i32) -> i32 {
    let n = y as u32 & 31;
    match OP {
        BAND => x & y,
        BOR => x | y,
        BXOR => x ^ y,
        LSHIFT => x.wrapping_shl(n),
        RSHIFT => ((x as u32) >> n) as i32,
        ARSHIFT => x >> n,
        ROL => (x as u32).rotate_left(n) as i32,
        ROR => (x as u32).rotate_right(n) as i32,
        _ => unreachable!(),
    }
}

/// A bit op's window op's argument: in the integer encoding (`INT`), read as it
/// is, or a number of either encoding the specializer checked, decoded with the
/// pinned tag. See Note [Integers] and Note [Pinned tag].
#[inline(always)]
unsafe fn bit_arg<const INT: bool>(v: LBoxed, tag: u64) -> i32 {
    if INT { unsafe { v.as_int() } } else { to_bit(unsafe { v.as_number_tagged(tag) }) }
}

// A bit op's result is an i32, so it is in the integer encoding. See Note
// [Integers].
crate::window::windowed!(BitUnary, [], [OP: u8, X: bool], |owner, state, base, tag| (x, out r) {
    *r = LBoxed::from_int_tagged(bit1::<OP>(bit_arg::<X>(x, tag)), tag);
});
crate::window::windowed!(BitBinary, [], [OP: u8, X: bool, Y: bool], |owner, state, base, tag| (x, y, out r) {
    *r = LBoxed::from_int_tagged(bit2::<OP>(bit_arg::<X>(x, tag), bit_arg::<Y>(y, tag)), tag);
});
// `BitBinary` of a number and a constant, `y`: a `BitBinary` of a loaded constant fuses into it.
crate::window::windowed!(BitBinaryK, [y: i32], [OP: u8, X: bool], |owner, state, base, tag| (x, out r) {
    *r = LBoxed::from_int_tagged(bit2::<OP>(bit_arg::<X>(x, tag), y), tag);
});

impl<const OP: u8, const X: bool, const Y: bool> crate::window::Fuse for BitBinary<OP, X, Y> {
    fn fuse(&self, operand: usize, producer: &dyn crate::window::Window) -> Option<crate::window::Fused> {
        use crate::window::Operand::Own;
        if operand != 1 {
            return None;
        }
        let load = producer.as_any().downcast_ref::<crate::generators::LoadK>()?;
        // SAFETY: a `LoadK`'s bits are a constant's boxed value, which lives as long as its
        // prototype.
        let k = unsafe { LBoxed::from_bits(load.bits) };
        // The constant as the op reads its second argument: in the integer encoding if `Y`.
        let y = match (Y, k.unbox()) {
            (true, LValue::Integer(i)) => i,
            (false, LValue::Integer(i)) => to_bit(i as f64),
            (false, LValue::Double(n)) => to_bit(n.0),
            _ => return None,
        };
        let [x, _, r] = self.operands[..] else { unreachable!("BitBinary's operands") };
        Some(crate::window::Fused { op: std::rc::Rc::new(BitBinaryK::<OP, X>::new(y, &[x, r])), operands: smallvec::smallvec![Own(0), Own(2)] })
    }
}

// A folding bit op of three and of four numbers, all in the integer encoding if `INTS`.
crate::window::windowed!(BitTernary, [], [OP: u8, INTS: bool], |owner, state, base, tag| (x, y, z, out r) {
    *r = LBoxed::from_int_tagged(bit2::<OP>(bit2::<OP>(bit_arg::<INTS>(x, tag), bit_arg::<INTS>(y, tag)), bit_arg::<INTS>(z, tag)), tag);
});
crate::window::windowed!(BitQuaternary, [], [OP: u8, INTS: bool], |owner, state, base, tag| (x, y, z, w, out r) {
    let xy = bit2::<OP>(bit_arg::<INTS>(x, tag), bit_arg::<INTS>(y, tag));
    *r = LBoxed::from_int_tagged(bit2::<OP>(bit2::<OP>(xy, bit_arg::<INTS>(z, tag)), bit_arg::<INTS>(w, tag)), tag);
});

/// `bit1::<OP>` as a window op, for a call with one number and one result: its
/// argument in the encoding it has (`ints`).
fn bit1_window<const OP: u8>(a: usize, b: u16, c: u16, ints: &[bool]) -> Option<NativeOp> {
    if !(b == 2 && c == 2) {
        return None;
    }
    let operands = [a + 1, a];
    let window: std::rc::Rc<dyn crate::window::Window> = if ints[0] {
        std::rc::Rc::new(BitUnary::<OP, true>::new(&operands))
    } else {
        std::rc::Rc::new(BitUnary::<OP, false>::new(&operands))
    };
    Some(NativeOp { window, args: crate::specialize::CType::Number, result: crate::specialize::CType::Type(LType::Integer) })
}

/// `bit2::<OP>` as a window op, for a call with two numbers and one result: its
/// arguments in the encodings they have (`ints`).
fn bit2_window<const OP: u8>(a: usize, b: u16, c: u16, ints: &[bool]) -> Option<NativeOp> {
    if !(b == 3 && c == 2) {
        return None;
    }
    let operands = [a + 1, a + 2, a];
    let window: std::rc::Rc<dyn crate::window::Window> = match (ints[0], ints[1]) {
        (false, false) => std::rc::Rc::new(BitBinary::<OP, false, false>::new(&operands)),
        (false, true) => std::rc::Rc::new(BitBinary::<OP, false, true>::new(&operands)),
        (true, false) => std::rc::Rc::new(BitBinary::<OP, true, false>::new(&operands)),
        (true, true) => std::rc::Rc::new(BitBinary::<OP, true, true>::new(&operands)),
    };
    Some(NativeOp { window, args: crate::specialize::CType::Number, result: crate::specialize::CType::Type(LType::Integer) })
}

/// A folding bit op (`band`, `bor`, `bxor`) as a window op, for a call with two to four numbers
/// and one result: as `bit2_window` for two, and past that specialized only to whether they are
/// all in the integer encoding.
fn bitn_window<const OP: u8>(a: usize, b: u16, c: u16, ints: &[bool]) -> Option<NativeOp> {
    let all = ints.iter().all(|&int| int);
    let window: std::rc::Rc<dyn crate::window::Window> = match (b, c) {
        (3, 2) => return bit2_window::<OP>(a, b, c, ints),
        (4, 2) if all => std::rc::Rc::new(BitTernary::<OP, true>::new(&[a + 1, a + 2, a + 3, a])),
        (4, 2) => std::rc::Rc::new(BitTernary::<OP, false>::new(&[a + 1, a + 2, a + 3, a])),
        (5, 2) if all => std::rc::Rc::new(BitQuaternary::<OP, true>::new(&[a + 1, a + 2, a + 3, a + 4, a])),
        (5, 2) => std::rc::Rc::new(BitQuaternary::<OP, false>::new(&[a + 1, a + 2, a + 3, a + 4, a])),
        _ => return None,
    };
    Some(NativeOp { window, args: crate::specialize::CType::Number, result: crate::specialize::CType::Type(LType::Integer) })
}

// Note [Native generators]
// ~~~~~~~~~~~~~~~~~~~~~~~~
// A native can have a generator for its call, of an opcode's generator's type: past the guard of
// the native's identity, the call is compiled by a generator it makes for the call's A, B and C,
// at the call's pc, as an opcode is by its own, and the code after the call is compiled from the
// context it ends in. So a native's call can guard its arguments, lay out ops whose results' types
// hold past a dynamic guard, and fall back to a call of the native itself (`YieldOp::NativeCall`)
// where none of that applies, all as an opcode's code does. That call has the effects any call of
// the native has (Note [Call effects]).
//
// A call inside an instruction, a generic for's of its iterator, of a native the context knows is
// compiled by the native's generator too, which the instruction drains before going on, as one
// generator drains another. So `pairs` and `ipairs`, which return an iterator the context then
// knows, make each step of their loop the iterator's ops rather than a call.

/// A string argument's bytes, which the code running the op has guarded it is.
#[inline(always)]
unsafe fn string_bytes<'a>(s: &'a LBoxed<'_, '_>) -> &'a [u8] {
    match s.unbox() {
        LValue::InternedString(s) => s.into_ref().as_bytes(),
        // The cell is `s`'s, so it lives as long as `s` is borrowed.
        LValue::OwnedString(s) => unsafe { core::slice::from_raw_parts(s.as_slice().as_ptr(), s.as_slice().len()) },
        _ => unsafe { core::hint::unreachable_unchecked() },
    }
}

// Whether `string.byte(s, i, j)`'s first `N` results are bytes of `s`: `s` a string, and `i` and
// `j` integers, with `1 <= i` and `i + N - 1 <= min(j, #s)`.
crate::window::windowed!(guard ByteInRange, [], [N: usize], |owner, state, base| (s, i, j) {
    let (i, j) = unsafe { (i.as_int(), j.as_int()) };
    let len = unsafe { string_bytes(&s) }.len().min(i32::MAX as usize) as i32;
    1 <= i && i.saturating_add(N as i32 - 1) <= j.min(len)
});
// `string.byte(s, i, j)`'s results to R(A) on, where `ByteInRange::<N>` passed: its first `N`
// bytes from `i`, and nil past them, up to R(A+3), which a call of three arguments always has.
crate::window::windowed!(ByteRange, [], [N: usize], |owner, state, base, tag| (s, i, out r0, out r1, out r2, out r3) {
    let bytes = unsafe { string_bytes(&s) };
    let at = unsafe { i.as_int() } as usize - 1;
    // SAFETY: `ByteInRange::<N>` passed, so `at + k` is in `bytes` for every `k < N`.
    let byte = |k: usize| if k < N { LBoxed::from_int_tagged(unsafe { *bytes.get_unchecked(at + k) } as i32, tag) } else { LBoxed::NIL };
    (*r0, *r1, *r2, *r3) = (byte(0), byte(1), byte(2), byte(3));
});

// `math.floor` or `math.ceil` (`OP`) of a whole number in the integer encoding: the number itself.
crate::window::windowed!(WholeOfInt, [], [], |owner, state, base| (x, out r) {
    *r = x;
});
// `math.floor` of an integer's quotient by a positive constant `by`, from the integer: the floored
// division, a shift for a power of two. See Note [Quotients].
crate::window::windowed!(FloorDivK, [by: i32], [], |owner, state, base, tag| (x, out r) {
    *r = LBoxed::from_int_tagged(x.as_int().div_euclid(by), tag);
});
crate::window::windowed!(FloorShiftK, [shift: u32], [], |owner, state, base, tag| (x, out r) {
    *r = LBoxed::from_int_tagged(x.as_int() >> shift, tag);
});
// `OP` of a double, in the integer encoding where an i32 holds the result: a cold path for one it
// doesn't, which is a double. As an integer op whose result doesn't fit. See Note [Optimistic ops].
crate::window::windowed!(WholeOptimistic, [], [OP: u8], |owner, state, base, tag| (x, out r) {
    let whole = math1::<OP>(unsafe { x.as_number_tagged(tag) });
    if crate::lboxed::is_integer(whole) {
        *r = LBoxed::from_int_tagged(whole as i32, tag);
        false
    } else {
        core::intrinsics::cold_path();
        true
    }
} cold {
    *r = LBoxed::from_double(math1::<OP>(unsafe { checked_number(x) }));
    1
});
// `OP` of a double, in the double encoding.
crate::window::windowed!(WholeDouble, [], [OP: u8], |owner, state, base| (x, out r) {
    *r = LBoxed::from_double(math1::<OP>(unsafe { checked_number(x) }));
});

/// `math.abs` of `x`: of an integer, an integer where an i32 holds it, as an integer op's
/// result; of any other number, a double.
fn abs_boxed<'s, 'i>(x: LBoxed<'s, 'i>) -> LBoxed<'s, 'i> {
    match x.is_int().then(|| unsafe { x.as_int() }.checked_abs()).flatten() {
        Some(n) => LBoxed::from_int(n),
        None => LBoxed::from_double(number(x).abs()),
    }
}

// `math.abs` of an integer, an integer: a cold path for the one whose absolute value an i32
// doesn't hold, which is a double. As an integer op whose result doesn't fit. See Note
// [Optimistic ops].
crate::window::windowed!(AbsOptimistic, [], [], |owner, state, base, tag| (x, out r) {
    match unsafe { x.as_int() }.checked_abs() {
        Some(n) => { *r = LBoxed::from_int_tagged(n, tag); false },
        None => { core::intrinsics::cold_path(); true },
    }
} cold {
    *r = LBoxed::from_double((unsafe { x.as_int() } as f64).abs());
    1
});
// `math.abs` of an integer, in the double encoding.
crate::window::windowed!(AbsIntDouble, [], [], |owner, state, base| (x, out r) {
    *r = LBoxed::from_double((unsafe { x.as_int() } as f64).abs());
});

/// `math.abs`'s generator: for a call of one number keeping one result, of an integer its result
/// in the encoding an integer op's is, decided the first time it runs, and rebuilt to compute in
/// doubles once one doesn't fit; of a double, a double; any other call is the native's. See Notes
/// [Native generators] and [Optimistic ops].
fn abs_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, Fits, ResumeArg, YieldOp};
    Box::new(#[coroutine] move |_: ResumeArg| {
        if b == 2 && c == 2 {
            if (yield YieldOp::Guard(a + 1, LType::Integer)) == ResumeArg::Matched {
                let fits = Fits(std::rc::Rc::new(move |state: &crate::vm::RunState| {
                    unsafe { state.vals[state.base + a + 1].as_int() }.checked_abs().is_some()
                }));
                if (yield YieldOp::Encoding(fits)) != ResumeArg::Type(CType::Type(LType::Double)) {
                    let fit = yield YieldOp::OptimisticExec(std::rc::Rc::new(AbsOptimistic::new(&[a + 1, a])));
                    let ty = if fit == ResumeArg::Matched { LType::Integer } else { LType::Double };
                    yield YieldOp::SetCTypes(vec![(a, CType::Type(ty))]);
                    return ResumeArg::Start;
                }
                yield YieldOp::Decided(false);
                yield YieldOp::ExecWindow(std::rc::Rc::new(AbsIntDouble::new(&[a + 1, a])));
                yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Double))]);
                return ResumeArg::Start;
            }
            if (yield YieldOp::Guard(a + 1, LType::Double)) == ResumeArg::Matched {
                yield YieldOp::ExecWindow(std::rc::Rc::new(WholeDouble::<ABS>::new(&[a + 1, a])));
                yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Double))]);
                return ResumeArg::Start;
            }
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

// `assert`'s condition: exit 0 if it holds, 1 if not. See Note [Optimistic ops].
crate::window::windowed!(select AssertHolds, [], [], |owner, state, base| (condition) {
    if condition.truthy() { 0 } else { 1 }
});

/// `assert`'s generator: for a call keeping no results, its condition tested, the native called
/// only where it fails, to raise; any other call is the native's. See Note [Native generators].
pub(crate) fn assert_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{ResumeArg, YieldOp};
    Box::new(#[coroutine] move |_: ResumeArg| {
        if b >= 2 && c == 1 && (yield YieldOp::OptimisticExec(std::rc::Rc::new(AssertHolds::new(&[a + 1])))) == ResumeArg::Matched {
            return ResumeArg::Start;
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

/// `math.floor`'s and `math.ceil`'s generator (`OP`): for a call of one number keeping one
/// result, its result in the encoding an integer op's is, decided the first time it runs, and
/// rebuilt to compute in doubles once one doesn't fit; any other call is the native's. See Notes
/// [Native generators] and [Optimistic ops].
fn whole_generator<const OP: u8>(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, Fits, ResumeArg, YieldOp};
    Box::new(#[coroutine] move |_: ResumeArg| {
        if b == 2 && c == 2 {
            if (yield YieldOp::Guard(a + 1, LType::Integer)) == ResumeArg::Matched {
                yield YieldOp::ExecWindow(std::rc::Rc::new(WholeOfInt::new(&[a + 1, a])));
                yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Integer))]);
                return ResumeArg::Start;
            }
            if (yield YieldOp::Guard(a + 1, LType::Double)) == ResumeArg::Matched {
                // An integer's quotient by a positive constant, floored from the integer. See
                // Note [Quotients].
                if OP == FLOOR && let ResumeArg::Quotient(of, by) = (yield YieldOp::QuotientOf(a + 1)) {
                    let op: std::rc::Rc<dyn crate::window::Window> = if by & (by - 1) == 0 {
                        std::rc::Rc::new(FloorShiftK::new(by.trailing_zeros(), &[of, a]))
                    } else {
                        std::rc::Rc::new(FloorDivK::new(by, &[of, a]))
                    };
                    yield YieldOp::ExecWindow(op);
                    yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Integer))]);
                    // The call's frame above its result is dead.
                    yield YieldOp::Clobber(a + 1);
                    return ResumeArg::Start;
                }
                let fits = Fits(std::rc::Rc::new(move |state: &crate::vm::RunState| {
                    crate::lboxed::is_integer(math1::<OP>(unsafe { checked_number(state.vals[state.base + a + 1]) }))
                }));
                if (yield YieldOp::Encoding(fits)) != ResumeArg::Type(CType::Type(LType::Double)) {
                    let fit = yield YieldOp::OptimisticExec(std::rc::Rc::new(WholeOptimistic::<OP>::new(&[a + 1, a])));
                    let ty = if fit == ResumeArg::Matched { LType::Integer } else { LType::Double };
                    yield YieldOp::SetCTypes(vec![(a, CType::Type(ty))]);
                    // The call's frame above its result is dead.
                    yield YieldOp::Clobber(a + 1);
                    return ResumeArg::Start;
                }
                yield YieldOp::Decided(false);
                yield YieldOp::ExecWindow(std::rc::Rc::new(WholeDouble::<OP>::new(&[a + 1, a])));
                yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Double))]);
                return ResumeArg::Start;
            }
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

/// `jit.learn`'s generator: for `learn(t)` of a table, keeping a result or none, what the context
/// can know of `t`'s fields is learned once, when the code first runs, before any code needs it:
/// a hash key for each string key it then has, with its field's type, and each field holding a
/// table, its array part's kind, each guarded as a load of it would guard it, the call's own slot
/// the field loaded into, as it is dead until the result is moved there. Returns `t`; any other
/// call is the native's, which does too.
#[cfg(feature = "magic")]
fn learn_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, ResumeArg, YieldOp};
    Box::new(#[coroutine] move |_: ResumeArg| {
        if b == 2 && c <= 2 && (yield YieldOp::Guard(a + 1, LType::Table)) == ResumeArg::Matched {
            if let ResumeArg::Keys(keys) = (yield YieldOp::Learn(a + 1)) {
                for i in 0..keys.len() {
                    if let ResumeArg::HashRef(href, kind) = (yield YieldOp::HashKeyNamed(a + 1, keys[i].clone(), true)) {
                        yield YieldOp::ExecWindow(std::rc::Rc::new(crate::generators::GetTableHref::new(href.0, &[a])));
                        yield YieldOp::FieldType(a, href);
                        if kind == CType::Type(LType::Table) {
                            yield YieldOp::LearnKind(a);
                        }
                    }
                }
            }
            if c == 2 {
                let ResumeArg::Type(ctype) = (yield YieldOp::Typeof(a + 1)) else { unreachable!() };
                yield YieldOp::ExecWindow(std::rc::Rc::new(crate::generators::Move::new(&[a + 1, a])));
                yield YieldOp::SetCTypes(vec![(a, ctype)]);
                yield YieldOp::Copy(a, a + 1);
            }
            return ResumeArg::Start;
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

/// `jit.frozen`'s generator: for `frozen(t)` of a table keeping one result, a watch site, which
/// freezes it first: code past it knows which table it is while it stays frozen. Any other call is
/// the native's. See Note [Frozen tables].
#[cfg(feature = "magic")]
fn frozen_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, ResumeArg, YieldOp};
    Box::new(#[coroutine] move |_: ResumeArg| {
        if b == 2 && c == 2 && (yield YieldOp::Guard(a + 1, LType::Table)) == ResumeArg::Matched
            && (yield YieldOp::Watching(a + 1, true)) == ResumeArg::Matched
        {
            yield YieldOp::ExecWindow(std::rc::Rc::new(crate::generators::Move::new(&[a + 1, a])));
            yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Table))]);
            yield YieldOp::Copy(a, a + 1);
            return ResumeArg::Start;
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

/// `jit.tripped`'s generator: for `tripped(t)` of a table keeping one result, a watch site: code
/// past it knows `t` is still watched, as it was when the code was first run, its result `false`
/// with no test, until a store into `t` trips its watchpoint; any other call is the native's. See
/// Note [Watched tables].
#[cfg(feature = "magic")]
fn tripped_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, ResumeArg, YieldOp};
    crate::window::windowed!(Untripped, [], [], |owner, state, base| (out r) {
        *r = LBoxed::from_bool(false);
    });
    Box::new(#[coroutine] move |_: ResumeArg| {
        if b == 2 && c == 2 && (yield YieldOp::Guard(a + 1, LType::Table)) == ResumeArg::Matched
            && (yield YieldOp::Watching(a + 1, false)) == ResumeArg::Matched
        {
            yield YieldOp::ExecWindow(std::rc::Rc::new(Untripped::new(&[a])));
            yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Bool))]);
            yield YieldOp::Clobber(a + 1);
            return ResumeArg::Start;
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

/// `string.byte`'s generator: for `byte(s, i, j)` keeping one to four results, of a string and
/// integer positions, its results read where they are in range, as integers; any other call is
/// the native's. See Note [Native generators].
/// `jit.versions`'s generator: for `versions()` keeping one result, how many versions the code
/// it is in has, found out the first time it runs: the most the running function has at the
/// point of a version reaching the call, apart from those already found unreachable or queued to
/// be contracted. A test asserts with it that the code it is in isn't duplicated. Any other
/// call, as one the interpreter runs, is the native's, which returns 0.
#[cfg(feature = "magic")]
fn versions_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, ResumeArg, YieldOp};
    Box::new(#[coroutine] move |_: ResumeArg| {
        if b == 1 && c == 2 {
            let ResumeArg::Integer(n) = (yield YieldOp::Versions) else { unreachable!() };
            yield YieldOp::ExecWindow(std::rc::Rc::new(VersionsK::new(n, &[a])));
            yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Integer))]);
            return ResumeArg::Start;
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

// `jit.versions()`'s result, as its call was specialized.
#[cfg(feature = "magic")]
crate::window::windowed!(VersionsK, [n: i32], [], |owner, state, base| (out r) {
    *r = LBoxed::from_int(n);
});

/// `jit.promote`'s generator: for `promote(v)` keeping one result, of an integer (a whole double
/// narrowed), `v` promoted, its value moved into the result's slot; any other call is the
/// native's, which returns its argument. See Note [Promoted values].
#[cfg(feature = "magic")]
fn promote_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, ResumeArg, YieldOp, PROMOTE_VALUES};
    Box::new(#[coroutine] move |_: ResumeArg| {
        if b == 2 && c == 2 {
            yield YieldOp::Narrow(a + 1);
            if (yield YieldOp::Guard(a + 1, LType::Integer)) == ResumeArg::Matched {
                for _ in 0..PROMOTE_VALUES {
                    if let ResumeArg::Integer(_) = (yield YieldOp::Promote(a + 1)) {
                        yield YieldOp::ExecWindow(std::rc::Rc::new(crate::generators::Move::new(&[a + 1, a])));
                        yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Integer))]);
                        yield YieldOp::Copy(a, a + 1);
                        return ResumeArg::Start;
                    }
                }
            }
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

fn byte_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, ResumeArg, YieldOp};
    use crate::window::Window;
    Box::new(#[coroutine] move |_: ResumeArg| {
        let n = c.wrapping_sub(1);
        if b == 4 && (1..=4).contains(&n)
            && (yield YieldOp::Guard(a + 1, LType::String)) == ResumeArg::Matched
            && (yield YieldOp::Guard(a + 2, LType::Integer)) == ResumeArg::Matched
            && (yield YieldOp::Guard(a + 3, LType::Integer)) == ResumeArg::Matched
        {
            let (test, op): (std::rc::Rc<dyn Window>, std::rc::Rc<dyn Window>) = match n {
                1 => (std::rc::Rc::new(ByteInRange::<1>::new(&[a + 1, a + 2, a + 3])), std::rc::Rc::new(ByteRange::<1>::new(&[a + 1, a + 2, a, a + 1, a + 2, a + 3]))),
                2 => (std::rc::Rc::new(ByteInRange::<2>::new(&[a + 1, a + 2, a + 3])), std::rc::Rc::new(ByteRange::<2>::new(&[a + 1, a + 2, a, a + 1, a + 2, a + 3]))),
                3 => (std::rc::Rc::new(ByteInRange::<3>::new(&[a + 1, a + 2, a + 3])), std::rc::Rc::new(ByteRange::<3>::new(&[a + 1, a + 2, a, a + 1, a + 2, a + 3]))),
                _ => (std::rc::Rc::new(ByteInRange::<4>::new(&[a + 1, a + 2, a + 3])), std::rc::Rc::new(ByteRange::<4>::new(&[a + 1, a + 2, a, a + 1, a + 2, a + 3]))),
            };
            if (yield YieldOp::GuardDynamic(test)) == ResumeArg::Matched {
                yield YieldOp::ExecWindow(op);
                yield YieldOp::SetCTypes((0..4).map(|k| (a + k, CType::Type(if k < n { LType::Integer } else { LType::Nil }))).collect());
                return ResumeArg::Start;
            }
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

/// `pairs`'s generator, or with `IPAIRS` `ipairs`'s: for a call of a table keeping up to three
/// results, the iterator, a constant the code after it knows, the table, and the first control
/// value. A generic for calling the iterator then compiles its call as the iterator's own (Note
/// [Native generators]). Any other call is the native's.
fn pairs_generator<const IPAIRS: bool>(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, ResumeArg, YieldOp};
    Box::new(#[coroutine] move |_: ResumeArg| {
        let n = c.wrapping_sub(1);
        if b == 2 && (1..=3).contains(&n) && (yield YieldOp::Guard(a + 1, LType::Table)) == ResumeArg::Matched {
            let iterator = iterator(IPAIRS);
            let bits = LBoxed::box_lvalue(LValue::NClosure(iterator)).bits();
            yield YieldOp::ExecWindow(std::rc::Rc::new(crate::generators::LoadK::new(bits, &[a])));
            yield YieldOp::SetCTypes(vec![(a, CType::NativeFunction(iterator))]);
            if n == 3 {
                if IPAIRS {
                    yield YieldOp::ExecWindow(std::rc::Rc::new(crate::generators::LoadK::new(LBoxed::from_int(0).bits(), &[a + 2])));
                    yield YieldOp::SetCTypes(vec![(a + 2, CType::Type(LType::Integer))]);
                } else {
                    yield YieldOp::ExecWindow(std::rc::Rc::new(crate::generators::LoadNil::new(&[a + 2])));
                    yield YieldOp::SetCTypes(vec![(a + 2, CType::Type(LType::Nil))]);
                }
            }
            return ResumeArg::Start;
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

// `next(t, k)`'s results to R(A) and R(A+1): the key and value of the entry after `k` in `t`, or
// nil past the last. Exit 1 for a key `t` lacks, whose error the native's call raises, with R(A+1)
// `t` again, as that call needs its arguments. `hint`, a cell's address, holds where in the hash
// part the entry the site last gave back is, which a loop's next step looks for `k` at first.
crate::window::windowed!(reads select NextEntry, [hint: usize], [], |owner, state, base| (t, k, out key, out value) {
    let LValue::Table(tab) = t.unbox() else { unsafe { core::hint::unreachable_unchecked() } };
    let hint = unsafe { &*(hint as *const Cell<usize>) };
    match tab.ro(owner).next_from(k, hint.get()) {
        Ok(Some((found, held, at))) => { hint.set(at); (*key, *value) = (found, held); 0 },
        Ok(None) => { (*key, *value) = (LBoxed::NIL, LBoxed::NIL); 0 },
        Err(()) => { (*key, *value) = (k, t); 1 },
    }
});

/// `next`'s generator: for `next(t, k)` of a table keeping one or two results, `NextEntry` with a
/// hint of its own, the native called for a key the table lacks. Any other call is the native's.
fn next_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, ResumeArg, YieldOp};
    Box::new(#[coroutine] move |_: ResumeArg| {
        let n = c.wrapping_sub(1);
        if b == 3 && (1..=2).contains(&n) && (yield YieldOp::Guard(a + 1, LType::Table)) == ResumeArg::Matched {
            let ResumeArg::Hint(hint) = (yield YieldOp::Hint) else { unreachable!() };
            // See Note [Optimistic ops].
            if (yield YieldOp::OptimisticExec(std::rc::Rc::new(NextEntry::new(hint as usize, &[a + 1, a + 2, a, a + 1])))) == ResumeArg::Matched {
                yield YieldOp::SetCTypes(vec![(a, CType::Unknown), (a + 1, CType::Unknown)]);
                return ResumeArg::Start;
            }
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

// `ipairs`'s iterator's results to R(A) and R(A+1) for `t` and the integer `i`: `i + 1` and
// `t[i + 1]`, raw. Exit 1, with nil in both, where that's nil, past the last. An `i + 1` an i32
// doesn't hold is past the last too, as no array is that long.
crate::window::windowed!(reads select IpairsEntry, [], [], |owner, state, base, tag| (t, i, out key, out value) {
    let LValue::Table(tab) = t.unbox() else { unsafe { core::hint::unreachable_unchecked() } };
    let found = unsafe { i.as_int() }.checked_add(1).and_then(|at| {
        let v = tab.ro(owner).array.get(at as usize - 1).copied().filter(|v| !v.is_nil())?;
        Some((at, v))
    });
    match found {
        Some((at, v)) => { (*key, *value) = (LBoxed::from_int_tagged(at, tag), v); 0 },
        None => { (*key, *value) = (LBoxed::NIL, LBoxed::NIL); 1 },
    }
});

/// `ipairs`'s iterator's generator: for a call of a table and an integer keeping one or two
/// results, `IpairsEntry`, the key's type known on each of its ways, so a generic for's test of it
/// is too, and the value an element of the table's array part. Any other call is the native's.
fn ipairs_next_generator(nf: NClosure, a: usize, b: usize, c: usize) -> Box<dyn crate::specialize::NativeGen> {
    use crate::specialize::{CType, ResumeArg, YieldOp};
    Box::new(#[coroutine] move |_: ResumeArg| {
        let n = c.wrapping_sub(1);
        if b == 3 && (1..=2).contains(&n) {
            yield YieldOp::Narrow(a + 2);
            if (yield YieldOp::Guard(a + 1, LType::Table)) == ResumeArg::Matched && (yield YieldOp::Guard(a + 2, LType::Integer)) == ResumeArg::Matched {
                // Where the table is, asked before its value overwrites its slot.
                let ResumeArg::Subject(table) = (yield YieldOp::Subject(a + 1)) else { unreachable!() };
                // See Note [Optimistic ops].
                if (yield YieldOp::OptimisticExec(std::rc::Rc::new(IpairsEntry::new(&[a + 1, a + 2, a, a + 1])))) == ResumeArg::Matched {
                    yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Integer))]);
                    // An element of the table's array part, its type the array's kind. See Note
                    // [Array kinds].
                    yield YieldOp::ArrayType(a + 1, table);
                } else {
                    yield YieldOp::SetCTypes(vec![(a, CType::Type(LType::Nil)), (a + 1, CType::Type(LType::Nil))]);
                }
                return ResumeArg::Start;
            }
        }
        yield YieldOp::NativeCall { nf, a, b, c };
        ResumeArg::Start
    })
}

/// A table of `entries`, keyed by interned names.
fn module<'s, 'i>(intern: &'i internment::Arena<IStr<'s>>, entries: Vec<(&str, LValue<'s, 'i>)>) -> LValue<'s, 'i> {
    module_table(intern, entries, false)
}

/// A library's table, `cached` if caches hold its entries' addresses. See Note
/// [Global caches].
fn module_table<'s, 'i>(intern: &'i internment::Arena<IStr<'s>>, entries: Vec<(&str, LValue<'s, 'i>)>, cached: bool) -> LValue<'s, 'i> {
    let mut t = Table::new(0, entries.len());
    t.cached = cached;
    for (name, value) in entries {
        t.insert_lvalue(InternString::intern(intern, name), value);
    }
    LValue::Table(Tc::new(t))
}

/// The library's globals, by name, to install in the global table.
pub fn globals<'s, 'i>(intern: &'i internment::Arena<IStr<'s>>) -> Vec<(LValue<'s, 'i>, LValue<'s, 'i>)> {
    let type_ = native!(pure |owner, args| vec![string(type_name(arg(&args, 0)).to_vec())]);
    let tostring = native!(pure |owner, args| {
        let s = arg(&args, 0).unbox().as_string(owner).expect("a string form");
        vec![LBoxed::box_lvalue(LValue::OwnedString(s))]
    });
    let tonumber = native!(pure |owner, args| {
        let v = arg(&args, 0);
        let base = number_or(arg(&args, 1), 10.0) as u32;
        let parsed = match v.unbox() {
            LValue::Integer(_) | LValue::Double(_) if base == 10 => v.as_number(),
            LValue::InternedString(_) | LValue::OwnedString(_) => {
                let text = String::from_utf8_lossy(&bytes(&v)).trim().to_lowercase();
                match text.strip_prefix("0x") {
                    Some(hex) if base == 10 || base == 16 => i64::from_str_radix(hex, 16).ok().map(|n| n as f64),
                    _ if base == 10 => text.parse::<f64>().ok().filter(|n| n.is_finite() || text.contains("inf")),
                    _ => i64::from_str_radix(&text, base).ok().map(|n| n as f64),
                }
            }
            _ => None,
        };
        vec![parsed.map_or(LBoxed::NIL, LBoxed::from_double)]
    });

    // Indexing a string reads it, through caches. See Note [String methods].
    let string_lib = module_table(intern, vec![
        ("lower", native!(pure |owner, args| vec![string(arg_bytes(&args, 0).to_ascii_lowercase())])),
        ("upper", native!(pure |owner, args| vec![string(arg_bytes(&args, 0).to_ascii_uppercase())])),
        ("len", native!(pure |owner, args| vec![LBoxed::from_int(arg_bytes(&args, 0).len() as i32)])),
        ("sub", native!(pure |owner, args| {
            let s = arg_bytes(&args, 0);
            let range = span(s.len(), number_or(arg(&args, 1), 1.0), number_or(arg(&args, 2), -1.0));
            vec![string(s[range].to_vec())]
        })),
        ("byte", native!(pure generator: byte_generator, |owner, args| {
            let s = arg_bytes(&args, 0);
            let i = number_or(arg(&args, 1), 1.0);
            let range = span(s.len(), i, number_or(arg(&args, 2), i));
            s[range].iter().map(|&b| LBoxed::from_int(b as i32)).collect()
        })),
        ("char", native!(pure |owner, args| vec![string(args.iter().map(|&b| number(b) as u8).collect())])),
        ("rep", native!(pure |owner, args| {
            let s = arg_bytes(&args, 0);
            let n = number(arg(&args, 1)).max(0.0) as usize;
            let out = s.repeat(n);
            vec![string(out)]
        })),
        ("format", native!(pure |owner, args| vec![string(format(&arg_bytes(&args, 0), args.get(1..).unwrap_or(&[])))])),
        // See Note [Patterns].
        ("find", native!(pure |owner, args| {
            let (s, p) = (arg_bytes(&args, 0), arg_bytes(&args, 1));
            let init = init(s.len(), arg(&args, 2));
            if arg(&args, 3).truthy() || !patterns::has_specials(&p) {
                match patterns::find_plain(&s[init..], &p) {
                    Some(at) => vec![LBoxed::from_int((init + at + 1) as i32), LBoxed::from_int((init + at + p.len()) as i32)],
                    None => vec![LBoxed::NIL],
                }
            } else {
                let found = patterns::find(&s, &p, init, |found| {
                    let mut results: Vec<LBoxed<'_, '_>> = vec![LBoxed::from_int(found.range.start as i32 + 1), LBoxed::from_int(found.range.end as i32)];
                    results.extend(found.explicit()?.into_iter().map(|c| capture(&s, c)));
                    Ok(results)
                });
                found.map_err(error_value)?.unwrap_or_else(|| vec![LBoxed::NIL])
            }
        })),
        ("match", native!(pure |owner, args| {
            let (s, p) = (arg_bytes(&args, 0), arg_bytes(&args, 1));
            let found = patterns::find(&s, &p, init(s.len(), arg(&args, 2)), |found| {
                Ok(found.captures()?.into_iter().map(|c| capture(&s, c)).collect())
            });
            found.map_err(error_value)?.unwrap_or_else(|| vec![LBoxed::NIL])
        })),
        ("gsub", native!(pure |owner, args| {
            let (s, p, replacement) = (arg_bytes(&args, 0), arg_bytes(&args, 1), arg(&args, 2));
            let max = if arg(&args, 3).is_nil() { s.len() as i64 + 1 } else { number(arg(&args, 3)) as i64 };
            let replaced = match replacement.unbox() {
                LValue::Integer(_) | LValue::Double(_) | LValue::InternedString(_) | LValue::OwnedString(_) => {
                    let replacement = bytes(&replacement);
                    patterns::gsub(&s, &p, max, |found| substitute(&s, &replacement, found).map(Some))
                },
                // The value at the first capture, raw, if it's a string or a number;
                // a false one keeps the match.
                LValue::Table(t) => patterns::gsub(&s, &p, max, |found| {
                    let value = match found.capture(0)? {
                        Capture::Bytes(range) => t.get_string(owner, &s[range]),
                        Capture::Position(at) => t.get_number(owner, at as f64),
                    };
                    match value.unbox() {
                        LValue::Nil | LValue::Bool(false) => Ok(None),
                        LValue::Integer(_) | LValue::Double(_) | LValue::InternedString(_) | LValue::OwnedString(_) => Ok(Some(bytes(&value).into_owned())),
                        _ => Err(format!("invalid replacement value (a {})", String::from_utf8_lossy(type_name(value)))),
                    }
                }),
                LValue::LClosure(_) | LValue::NClosure(_) => unimplemented!("string.gsub with a function replacement: a native can't call a function"),
                _ => return Err(error_value("bad argument #3 to 'gsub' (string/function/table expected)".into())),
            };
            let (out, n) = replaced.map_err(error_value)?;
            vec![string(out), LBoxed::from_int(n as i32)]
        })),
    ], true);

    let table_new = native!(pure |owner, args| {
        let t = Table {
            array: FVec::from(Vec::with_capacity(number_or(arg(&args, 0), 0.0) as usize)),
            hash: IndexMap::with_capacity_and_hasher(number_or(arg(&args, 1), 0.0) as usize, InternedHasher::default()),
            epoch: 0,
            cached: false,
            kind: 0,
            metatable: None,
            watched: false,
        };
        vec![LBoxed::box_lvalue(LValue::Table(Tc::new(t)))]
    });
    let table_clear = native!(|owner, args| {
        let t = table(arg(&args, 0));
        t.trip(owner);
        let t = t.rw(owner);
        t.array.clear();
        t.kind = 0;
        t.clear_hash();
        t.epoch += 1;
        vec![]
    });
    let table_lib = module(intern, vec![
        ("new", table_new.clone()),
        ("clear", table_clear.clone()),
        // Lua 5.1's `tinsert`: the value goes at the position, or at the end
        // (`#t + 1`) without one. A position from 1 to the end moves the
        // elements from it up one; one past the end moves nothing; one below 1
        // moves every element up one, down to the position.
        ("insert", native!(|owner, args| {
            let mut t = table(arg(&args, 0));
            t.trip(owner);
            let value = arg(&args, args.len() - 1);
            let end = t.ro(owner).array.len() as i64 + 1;
            let pos = if args.len() == 2 { end } else { number(arg(&args, 1)) as i64 };
            if (1..=end).contains(&pos) {
                t.barrier_back();
                let tab = t.rw(owner);
                tab.array.insert(pos as usize - 1, value);
                tab.widen_kind(value.representation());
                // See Note [Array length].
                tab.trim();
            } else {
                for i in (pos + 1..=end.max(pos)).rev() {
                    let moved = t.get_number(owner, (i - 1) as f64);
                    t.set_number(owner, i as f64, moved);
                }
                t.set_number(owner, pos as f64, value);
            }
            vec![]
        })),
        ("remove", native!(|owner, args| {
            let t = table(arg(&args, 0));
            t.trip(owner);
            let tab = t.rw(owner);
            let at = if args.len() > 1 { number(arg(&args, 1)) as usize } else { tab.array.len() };
            if (1..=tab.array.len()).contains(&at) {
                let removed = tab.array.remove(at - 1);
                // See Note [Array length].
                tab.trim();
                vec![removed]
            } else {
                vec![]
            }
        })),
        ("concat", native!(pure |owner, args| {
            let t = table(arg(&args, 0));
            let sep = if args.len() > 1 { arg_bytes(&args, 1) } else { std::borrow::Cow::Borrowed(&[][..]) };
            let items: Vec<LBoxed> = t.ro(owner).array.iter().copied().collect();
            let range = span(items.len(), number_or(arg(&args, 2), 1.0), number_or(arg(&args, 3), items.len() as f64));
            let mut out = Vec::new();
            for (n, &item) in items[range].iter().enumerate() {
                if n > 0 {
                    out.extend_from_slice(&sep);
                }
                out.extend_from_slice(&bytes(&item));
            }
            vec![string(out)]
        })),
    ]);

    // A file's methods, which read and close change it, so they aren't pure. `lines` is the
    // prelude's.
    let file_methods = module(intern, vec![
        // `f:read(formats...)`: for each, "*a" the rest, "*l" the next line without its newline, or
        // a count that many bytes at most; nil past the end, after which no format reads.
        ("read", native!(|owner, args| {
            with_file(owner, arg(&args, 0), "read", |file| {
                let File::Read { bytes, at, .. } = file else { return Err(error_value("file not opened for reading".into())) };
                let formats = if args.len() > 1 { args[1..].to_vec() } else { vec![string(b"*l".to_vec())] };
                let mut results = vec![];
                for format in formats {
                    let rest = &bytes[at.get()..];
                    let spec = String::from_utf8_lossy(&self::bytes(&format)).trim_start_matches('*').chars().next();
                    let read = match format.as_number() {
                        Some(n) => (n as usize > 0 || !rest.is_empty()).then(|| rest[..(n as usize).min(rest.len())].to_vec()).filter(|read| !read.is_empty() || n as usize == 0),
                        None => match spec {
                            Some('a') => Some(rest.to_vec()),
                            Some('l') => (!rest.is_empty()).then(|| {
                                let line = rest.iter().position(|&b| b == b'\n').map_or(rest, |end| &rest[..end]);
                                line.to_vec()
                            }),
                            _ => return Err(error_value("bad argument #1 to 'read' (invalid format)".into())),
                        },
                    };
                    let Some(read) = read else {
                        results.push(LBoxed::NIL);
                        break;
                    };
                    // A line's newline is read with it.
                    let newline = spec == Some('l') && format.as_number().is_none() && at.get() + read.len() < bytes.len();
                    at.set(at.get() + read.len() + usize::from(newline));
                    results.push(string(read));
                }
                Ok(results)
            })?
        })),
        ("close", native!(|owner, args| {
            with_file(owner, arg(&args, 0), "close", |file| match file {
                File::Read { closed, .. } => { closed.set(true); Ok(vec![LBoxed::from_bool(true)]) },
                File::Stdout | File::Stderr => Ok(vec![LBoxed::NIL, string(b"cannot close standard file".to_vec())]),
            })?
        })),
        // `f:write(values...)`: true, as Lua 5.1's, once written.
        ("write", native!(|owner, args| {
            with_file(owner, arg(&args, 0), "write", |file| match file {
                File::Stdout => { write_values(&mut std::io::stdout().lock(), &args[1..]); Ok(vec![LBoxed::from_bool(true)]) },
                File::Stderr => { write_values(&mut std::io::stderr().lock(), &args[1..]); Ok(vec![LBoxed::from_bool(true)]) },
                File::Read { .. } => Ok(vec![LBoxed::NIL, string(b"file not opened for writing".to_vec())]),
            })?
        })),
    ]);
    let file_metatable = module(intern, vec![("__index", file_methods)]);
    // SAFETY: only the lifetimes change; see `FILE_METATABLE`.
    FILE_METATABLE.with(|m| m.set(Some(unsafe { std::mem::transmute::<LBoxed<'s, 'i>, LBoxed<'static, 'static>>(LBoxed::box_lvalue(file_metatable.clone())) })));
    let io_lib = module(intern, vec![
        ("write", native!(pure |owner, args| {
            write_values(&mut std::io::stdout().lock(), args);
            vec![]
        })),
        // Lua's `io.open(path, mode)`: a file opened for reading, read whole as it opens. Writing
        // isn't supported: any other mode, like a file that can't be read, is nil and why.
        ("open", native!(pure |owner, args| {
            let path = String::from_utf8_lossy(&arg_bytes(&args, 0)).into_owned();
            let mode = if args.len() > 1 && !arg(&args, 1).is_nil() { arg_bytes(&args, 1).into_owned() } else { b"r".to_vec() };
            if mode.iter().any(|&c| matches!(c, b'w' | b'a' | b'+')) {
                vec![LBoxed::NIL, string(format!("{path}: writing files is not supported").into_bytes())]
            } else {
                match std::fs::read(&path) {
                    Ok(bytes) => vec![file(File::Read { bytes, at: Cell::new(0), closed: Cell::new(false) })],
                    Err(e) => {
                        let code = e.raw_os_error().unwrap_or(0);
                        let why = unsafe { std::ffi::CStr::from_ptr(libc::strerror(code)) }.to_string_lossy().into_owned();
                        vec![LBoxed::NIL, string(format!("{path}: {why}").into_bytes()), LBoxed::from_int(code)]
                    }
                }
            }
        })),
        ("stdout", file(File::Stdout).unbox()),
        ("stderr", file(File::Stderr).unbox()),
        // The benchmarks' `io.write` that discards its output.
        ("write_devnull", native!(pure |owner, args| vec![])),
    ]);

    let bit_lib = module(intern, vec![
        ("tobit", native!(pure window: bit1_window::<TOBIT>, |owner, args| bit_result(bit1::<TOBIT>(tobit(arg(&args, 0)))))),
        ("bnot", native!(pure window: bit1_window::<BNOT>, |owner, args| bit_result(bit1::<BNOT>(tobit(arg(&args, 0)))))),
        ("band", native!(pure window: bitn_window::<BAND>, |owner, args| bit_result(args.iter().fold(-1, |x, &v| bit2::<BAND>(x, tobit(v)))))),
        ("bor", native!(pure window: bitn_window::<BOR>, |owner, args| bit_result(args.iter().fold(0, |x, &v| bit2::<BOR>(x, tobit(v)))))),
        ("bxor", native!(pure window: bitn_window::<BXOR>, |owner, args| bit_result(args.iter().fold(0, |x, &v| bit2::<BXOR>(x, tobit(v)))))),
        ("lshift", native!(pure window: bit2_window::<LSHIFT>, |owner, args| bit_result(bit2::<LSHIFT>(tobit(arg(&args, 0)), tobit(arg(&args, 1)))))),
        ("rshift", native!(pure window: bit2_window::<RSHIFT>, |owner, args| bit_result(bit2::<RSHIFT>(tobit(arg(&args, 0)), tobit(arg(&args, 1)))))),
        ("arshift", native!(pure window: bit2_window::<ARSHIFT>, |owner, args| bit_result(bit2::<ARSHIFT>(tobit(arg(&args, 0)), tobit(arg(&args, 1)))))),
        ("rol", native!(pure window: bit2_window::<ROL>, |owner, args| bit_result(bit2::<ROL>(tobit(arg(&args, 0)), tobit(arg(&args, 1)))))),
        ("ror", native!(pure window: bit2_window::<ROR>, |owner, args| bit_result(bit2::<ROR>(tobit(arg(&args, 0)), tobit(arg(&args, 1)))))),
        ("bswap", native!(pure window: bit1_window::<BSWAP>, |owner, args| bit_result(bit1::<BSWAP>(tobit(arg(&args, 0)))))),
    ]);

    // Every value of `t` from `i` to `j`, by default all of its array part.
    let unpack = native!(pure |owner, args| {
        let t = table(arg(&args, 0));
        let array = &t.ro(owner).array;
        let i = number_or(arg(&args, 1), 1.0) as i64;
        let j = number_or(arg(&args, 2), array.len() as f64) as i64;
        (i..=j).map(|k| if k >= 1 { array.get(k as usize - 1).copied().unwrap_or(LBoxed::NIL) } else { LBoxed::NIL }).collect()
    });
    // Lua's `next(t, k)`: the entry after key `k`'s, or the first, for nil; nil past the last.
    let next = native!(pure generator: next_generator, |owner, args| {
        match table(arg(&args, 0)).ro(owner).next(arg(&args, 1)) {
            Ok(Some((key, value))) => vec![key, value],
            Ok(None) => vec![LBoxed::NIL],
            Err(()) => return Err(error_value("invalid key to 'next'".into())),
        }
    });
    // `ipairs`'s iterator: `i + 1` and `t[i + 1]`, raw, or nothing past the last.
    let ipairs_next = native!(pure generator: ipairs_next_generator, |owner, args| {
        let i = number(arg(&args, 1)) + 1.0;
        match table(arg(&args, 0)).get_number(owner, i) {
            v if v.is_nil() => vec![],
            v => vec![LBoxed::from_number(i), v],
        }
    });
    let (LValue::NClosure(next_nf), LValue::NClosure(ipairs_nf)) = (&next, &ipairs_next) else { unreachable!("natives") };
    ITERATORS.with(|iterators| iterators.set(Some((*next_nf, *ipairs_nf))));
    // Lua's `rawget(t, k)`: `t[k]`, not looked for in its metatable. `rawset` is the prelude's.
    let rawget = native!(pure |owner, args| {
        let LValue::Table(t) = arg(&args, 0).unbox() else {
            return Err(error_value(format!("bad argument #1 to 'rawget' (table expected, got {})", String::from_utf8_lossy(type_name(arg(&args, 0))))));
        };
        vec![t.get_raw(owner, arg(&args, 1))]
    });
    // Lua's `pairs(t)` and `ipairs(t)`: an iterator, `t`, and its first control value.
    let pairs = native!(pure generator: pairs_generator::<false>, |owner, args| {
        let t = iterated(&args, "pairs")?;
        vec![LBoxed::box_lvalue(LValue::NClosure(iterator(false))), t, LBoxed::NIL]
    });
    let ipairs = native!(pure generator: pairs_generator::<true>, |owner, args| {
        let t = iterated(&args, "ipairs")?;
        vec![LBoxed::box_lvalue(LValue::NClosure(iterator(true))), t, LBoxed::from_int(0)]
    });
    // Lua's `select(n, ...)`: its arguments from the `n`th, or with "#" how many.
    let select = native!(pure |owner, args| {
        let rest = &args[1.min(args.len())..];
        match arg(&args, 0).unbox() {
            LValue::OwnedString(_) | LValue::InternedString(_) if &*arg_bytes(&args, 0) == b"#" => vec![LBoxed::from_int(rest.len() as i32)],
            _ => {
                let n = number(arg(&args, 0)) as i64;
                let from = if n < 0 { rest.len() as i64 + n } else { n - 1 };
                if from < 0 {
                    return Err(error_value("bad argument #1 to 'select' (index out of range)".into()));
                }
                rest.get(from as usize..).unwrap_or(&[]).to_vec()
            }
        }
    });
    // Lua 5.1's `newproxy`: a new userdata with no metatable, with a new empty
    // one (`true`), or sharing a userdata's, which it must have.
    let newproxy = native!(pure |owner, args| {
        let metatable = match arg(&args, 0).unbox() {
            LValue::Nil | LValue::Bool(false) => Ok(None),
            LValue::Bool(true) => Ok(Some(Tc::new(Table::new(0, 0)))),
            LValue::Userdata(proxy) => proxy.ro(owner).metatable().cloned().map(Some).ok_or(()),
            _ => Err(()),
        };
        match metatable {
            Ok(metatable) => vec![LBoxed::box_lvalue(LValue::Userdata(Tc::new(Userdata::new(metatable))))],
            Err(()) => return Err(error_value("bad argument #1 to 'newproxy' (boolean or proxy expected)".into())),
        }
    });
    // Lua's `setmetatable(t, mt)` on a table: its metatable changes, which moves it
    // to a new epoch. See Note [Table metatables].
    let setmetatable = native!(returns: 0, |owner, args| {
        let Some(t) = arg(&args, 0).as_table() else {
            return Err(error_value(format!("bad argument #1 to 'setmetatable' (table expected, got {})", String::from_utf8_lossy(type_name(arg(&args, 0))))));
        };
        t.trip(owner);
        let metatable = match arg(&args, 1).unbox() {
            LValue::Nil => None,
            LValue::Table(mt) => Some(mt),
            _ => return Err(error_value("bad argument #2 to 'setmetatable' (nil or table expected)".into())),
        };
        if let Some(old) = &t.ro(owner).metatable && old.get_string(owner, b"__metatable").bits() != LBoxed::NIL.bits() {
            return Err(error_value("cannot change a protected metatable".into()));
        }
        if metatable.as_ref().is_some_and(|mt| mt.get_string(owner, b"__newindex").bits() != LBoxed::NIL.bits()) {
            unimplemented!("__newindex");
        }
        t.barrier_back();
        t.rw(owner).metatable = metatable;
        t.rw(owner).epoch += 1;
        vec![arg(&args, 0)]
    });
    // Lua's `getmetatable`: a table's or a userdata's metatable, or its
    // `__metatable` field if it has one. A string has none here: its fields are the
    // string library's directly. See Note [String methods].
    let getmetatable = native!(pure |owner, args| {
        let metatable = match arg(&args, 0).unbox() {
            LValue::Table(t) => t.ro(owner).metatable.clone(),
            LValue::Userdata(u) => u.ro(owner).metatable().cloned(),
            _ => None,
        };
        vec![match metatable {
            Some(mt) => match mt.get_string(owner, b"__metatable") {
                protected if protected.bits() != LBoxed::NIL.bits() => protected,
                _ => LBoxed::box_lvalue(LValue::Table(mt)),
            },
            None => LBoxed::NIL,
        }]
    });
    // A call of `pcall` is a protected call of its first argument, which the specializer
    // lays out at the call site; this runs only for a call site that doesn't
    // specialize. See Note [Errors].
    let pcall = LValue::NClosure(NClosure::protected_call(native!(@fn owner, args, {
        let _ = &args;
        return Err(error_value("not implemented: pcall from a call site that isn't specialized".into()))
    })));
    // Its argument, whatever it is, is the error. See Note [Errors].
    let error = native!(pure |owner, args| return Err(arg(&args, 0)));

    let require = native!(pure |owner, args| {
        let name = arg_bytes(&args, 0);
        let found = MODULES.with_borrow(|modules| modules.iter().find(|(m, _)| m.as_bytes() == name).map(|(_, v)| *v));
        let Some(module) = found else { return Err(error_value(format!("module '{}' not found", String::from_utf8_lossy(&name)))) };
        // SAFETY: the value is alive, held by the global table; see `MODULES`.
        vec![unsafe { std::mem::transmute::<LBoxed<'static, 'static>, LBoxed<'_, '_>>(module) }]
    });

    let erase = |v: &LValue<'s, 'i>| {
        let boxed = LBoxed::box_lvalue(v.clone());
        // SAFETY: only the lifetimes change; see `MODULES`.
        unsafe { std::mem::transmute::<LBoxed<'s, 'i>, LBoxed<'static, 'static>>(boxed) }
    };
    // `jit.promote(v)`: `v`, and the code after it specialized to its value. See Note [Promoted
    // values]. A global only: `require("jit")` is LuaJIT's, which code
    // probes for. A magic JIT intrinsic (feature `magic`): without it there is no `jit`, as
    // in a Lua other than LuaJIT, and code probing for it runs without. `jit.versions()`: how many
    // versions the code it is in has (`versions_generator`), for tests.
    #[cfg(feature = "magic")]
    let jit_lib = {
        #[allow(unused_mut)]
        let mut natives = vec![
            ("promote", native!(pure generator: promote_generator, |owner, args| vec![arg(&args, 0)])),
            ("versions", native!(pure generator: versions_generator, |owner, args| vec![LBoxed::from_int(0)])),
            ("learn", native!(pure generator: learn_generator, |owner, args| vec![arg(&args, 0)])),
        ];
        // `jit.frozen(t)`: `t`, frozen; `jit.tripped(t)`: whether a store into it tripped its
        // watchpoint since, for tests. See Notes [Frozen tables] and [Watched tables].
        #[cfg(feature = "watchpoints")]
        natives.extend([
            ("frozen", native!(generator: frozen_generator, |owner, args| {
                let t = table(arg(&args, 0));
                t.rw(owner).watched = true;
                vec![arg(&args, 0)]
            })),
            ("tripped", native!(pure generator: tripped_generator, |owner, args| {
                vec![LBoxed::from_bool(!table(arg(&args, 0)).ro(owner).watched)]
            })),
        ]);
        module(intern, natives)
    };

    MODULES.with_borrow_mut(|modules| {
        *modules = vec![("bit", erase(&bit_lib)), ("table.new", erase(&table_new)), ("table.clear", erase(&table_clear))];
    });

    let mut globals = vec![
        (InternString::intern(intern, "type"), type_),
        (InternString::intern(intern, "tostring"), tostring),
        (InternString::intern(intern, "tonumber"), tonumber),
        (InternString::intern(intern, "require"), require),
        (InternString::intern(intern, "unpack"), unpack),
        (InternString::intern(intern, "next"), next),
        (InternString::intern(intern, "rawget"), rawget),
        (InternString::intern(intern, "pairs"), pairs),
        (InternString::intern(intern, "ipairs"), ipairs),
        (InternString::intern(intern, "select"), select),
        (InternString::intern(intern, "error"), error),
        (InternString::intern(intern, "pcall"), pcall),
        (InternString::intern(intern, "setmetatable"), setmetatable),
        (InternString::intern(intern, "getmetatable"), getmetatable),
        (InternString::intern(intern, "newproxy"), newproxy),
        (InternString::intern(intern, "string"), string_lib),
        (InternString::intern(intern, "table"), table_lib),
        (InternString::intern(intern, "io"), io_lib),
        (InternString::intern(intern, "bit"), bit_lib),
    ];
    #[cfg(feature = "magic")]
    globals.push((InternString::intern(intern, "jit"), jit_lib));
    globals
}
