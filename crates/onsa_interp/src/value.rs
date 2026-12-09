//! Runtime values of the interpreter (T3-7).
//!
//! Values have value semantics: cloning an `Array` / `Struct` copies it.
//! The two reference-like kinds are `Buf` (a heap buffer, Affine, D-08) and
//! `Span` (a view over an array place or a buffer, §5.3). Both point at a
//! [`Slot`], the shared cell every local and every buffer lives in, so a
//! `Span` stays valid for as long as the interpreter keeps the slot alive.

use std::cell::RefCell;
use std::rc::Rc;

use onsa_core::{CTy, FloatKind, FnId, IntKind, Module, TyKind, TypeDefKind, Types};
use onsa_diag::Span;

use crate::place::ArgVal;

/// A storage cell: one per local binding and one per `Buf`.
pub type Slot = Rc<RefCell<Value>>;

pub fn slot(v: Value) -> Slot {
    Rc::new(RefCell::new(v))
}

/// One step into an aggregate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Proj {
    /// Struct field, tuple element, or enum payload field by position.
    Field(u32),
    /// Array element (already bounds-checked and offset for spans).
    Index(u32),
}

/// A view over `len` elements of the array found at `root` + `projs`,
/// starting at `start` (spec §5.3).
#[derive(Debug, Clone)]
pub struct SpanRef {
    pub root: Slot,
    pub projs: Vec<Proj>,
    pub start: u32,
    pub len: u32,
}

/// Array storage; `F32` is the fast path for signal buffers.
#[derive(Debug, Clone)]
pub enum ArrayData {
    F32(Vec<f32>),
    Any(Vec<Value>),
    /// `n` elements, none written yet ([`unset`]): each a [`Value::Unset`],
    /// held by their number alone till one is written ([`ArrayData::widen`]).
    Unset(u32),
}

impl ArrayData {
    pub fn len(&self) -> u32 {
        match self {
            ArrayData::F32(v) => v.len() as u32,
            ArrayData::Any(v) => v.len() as u32,
            ArrayData::Unset(n) => *n,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, i: u32) -> Value {
        match self {
            ArrayData::F32(v) => Value::F32(v[i as usize]),
            ArrayData::Any(v) => v[i as usize].clone(),
            ArrayData::Unset(_) => Value::Unset,
        }
    }

    /// Of one with no element written, the same with each element a [`Value::Unset`], to write one.
    pub fn widen(&mut self) {
        if let ArrayData::Unset(n) = *self {
            *self = ArrayData::Any(vec![Value::Unset; n as usize]);
        }
    }

    /// The element `i` written `v`, of the node at `at` (of a tool, none).
    pub fn set(&mut self, i: u32, v: Value, at: Option<Span>) {
        match self {
            ArrayData::F32(xs) => xs[i as usize] = f32_element(&v, at),
            ArrayData::Any(xs) => xs[i as usize] = v,
            ArrayData::Unset(_) => {
                self.widen();
                if let ArrayData::Any(xs) = self {
                    xs[i as usize] = v;
                }
            }
        }
    }

    /// The array of `vs`, elements of `elem`, made by the node at `at` (of a tool, none).
    pub fn from_values(elem: CTy, vs: Vec<Value>, at: Option<Span>) -> ArrayData {
        if elem == Types::float(FloatKind::F32) {
            ArrayData::F32(vs.iter().map(|v| f32_element(v, at)).collect())
        } else {
            ArrayData::Any(vs)
        }
    }
}

/// An element of an `F32` array: an `F32`, or an internal error at `at` (R-92 (1)).
#[track_caller]
fn f32_element(v: &Value, at: Option<Span>) -> f32 {
    match v {
        Value::F32(x) => *x,
        _ => onsa_diag::internal::bug(at, format!("a value that is not an `F32` in an `F32` array: {v:?}")),
    }
}

#[derive(Debug, Clone)]
pub enum Value {
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    F32(f32),
    F64(f64),
    Bool(bool),
    Char(char),
    Unit,
    Array(ArrayData),
    Tuple(Vec<Value>),
    Struct(Vec<Value>),
    Enum {
        tag: u32,
        fields: Vec<Value>,
    },
    Span(SpanRef),
    /// The slot holds a `Value::Array`, or `Freed` once the `Buf` is dropped.
    Buf(Slot),
    Fn(FnId),
    /// A value of a `Closure` type: the function and its captures, given
    /// after the arguments of a call of it (`FnDef::env`); of `AsClosure`, none.
    Closure {
        fn_: FnId,
        caps: Rc<[ArgVal]>,
    },
    /// What the slot of a `Buf` dropped holds (W8-04): no read finds an array.
    Freed,
    /// A part of a value not yet written ([`unset`]), which a read of it, of
    /// a part of it or a write into a part of it find (internal errors); a
    /// copy of a whole value carries it.
    Unset,
}

impl Value {
    pub fn as_f32(&self) -> Option<f32> {
        match self {
            Value::F32(x) => Some(*x),
            _ => None,
        }
    }

    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Value::F64(x) => Some(*x),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_u32(&self) -> Option<u32> {
        match self {
            Value::U32(x) => Some(*x),
            _ => None,
        }
    }

    /// Any integer as `i128`.
    pub fn to_i128(&self) -> Option<i128> {
        Some(match self {
            Value::I8(x) => *x as i128,
            Value::I16(x) => *x as i128,
            Value::I32(x) => *x as i128,
            Value::I64(x) => *x as i128,
            Value::U8(x) => *x as i128,
            Value::U16(x) => *x as i128,
            Value::U32(x) => *x as i128,
            Value::U64(x) => *x as i128,
            _ => return None,
        })
    }

    pub fn int_kind(&self) -> Option<IntKind> {
        Some(match self {
            Value::I8(_) => IntKind::I8,
            Value::I16(_) => IntKind::I16,
            Value::I32(_) => IntKind::I32,
            Value::I64(_) => IntKind::I64,
            Value::U8(_) => IntKind::U8,
            Value::U16(_) => IntKind::U16,
            Value::U32(_) => IntKind::U32,
            Value::U64(_) => IntKind::U64,
            _ => return None,
        })
    }

    /// The `f32` samples of a `Buf[F32]` or `[F32; N]` (tests and tools).
    pub fn f32_samples(&self) -> Option<Vec<f32>> {
        match self {
            Value::Array(a) => match a {
                ArrayData::F32(v) => Some(v.clone()),
                ArrayData::Any(v) => v.iter().map(|x| x.as_f32()).collect(),
                ArrayData::Unset(n) => (*n == 0).then(Vec::new),
            },
            Value::Buf(s) => s.borrow().f32_samples(),
            _ => None,
        }
    }

    /// Fields of a struct value.
    pub fn struct_fields(&self) -> Option<&[Value]> {
        match self {
            Value::Struct(f) => Some(f),
            _ => None,
        }
    }
}

pub fn in_range(k: IntKind, v: i128) -> bool {
    let (lo, hi) = k.range();
    lo <= v && v <= hi
}

/// Two's complement wraparound into the kind's range.
pub fn wrap_int(k: IntKind, v: i128) -> i128 {
    let bits = k.bits();
    let m = v.rem_euclid(1i128 << bits);
    let (_, hi) = k.range();
    if m > hi { m - (1i128 << bits) } else { m }
}

pub fn clamp_int(k: IntKind, v: i128) -> i128 {
    let (lo, hi) = k.range();
    v.clamp(lo, hi)
}

/// Build a value of kind `k` from an in-range `i128`.
pub fn int_value(k: IntKind, v: i128) -> Value {
    match k {
        IntKind::I8 => Value::I8(v as i8),
        IntKind::I16 => Value::I16(v as i16),
        IntKind::I32 => Value::I32(v as i32),
        IntKind::I64 => Value::I64(v as i64),
        IntKind::U8 => Value::U8(v as u8),
        IntKind::U16 => Value::U16(v as u16),
        IntKind::U32 => Value::U32(v as u32),
        IntKind::U64 => Value::U64(v as u64),
    }
}

/// What [`build`] makes of a type: a value, or one of its parts, of the
/// types given in order, by the function given.
enum Open {
    Leaf(Value),
    Parts(fn(Vec<Value>) -> Value, Vec<CTy>),
}

/// The value `open` makes of `ty`, the parts of each type made in a loop,
/// with no recursion on the depth of the types (R-319): O(the value made).
fn build(ty: CTy, open: &mut dyn FnMut(CTy) -> Open) -> Value {
    let (mut made, mut parts, mut next) = (None, Vec::new(), Some(ty));
    loop {
        match next.take().map(&mut *open) {
            Some(Open::Leaf(v)) => made = Some(v),
            Some(Open::Parts(make, ts)) => parts.push((make, ts.into_iter(), Vec::new())),
            None => {}
        }
        let Some((make, ts, vs)) = parts.last_mut() else { return made.unwrap_or(Value::Unit) };
        vs.extend(made.take());
        next = ts.next();
        if next.is_none() {
            made = Some(make(std::mem::take(vs)));
            parts.pop();
        }
    }
}

fn any_array(vs: Vec<Value>) -> Value {
    Value::Array(ArrayData::Any(vs))
}

/// The zero value of a type (the elements of `Buf.zeroed`, of the node at
/// `at`; of a tool, none): numbers 0, `false`,
/// `'\0'`, zeroed aggregates, enums at tag 0 with a zeroed payload, empty
/// buffers and spans.
pub fn zero(m: &Module, ty: CTy, at: Option<Span>) -> Value {
    let empty = |e: &CTy| slot(Value::Array(zero_array(m, *e, 0, at)));
    build(ty, &mut |t| {
        Open::Leaf(match m.tys.kind(t) {
            TyKind::Int(k) => int_value(*k, 0),
            TyKind::Float(FloatKind::F32) => Value::F32(0.0),
            TyKind::Float(FloatKind::F64) => Value::F64(0.0),
            TyKind::Bool => Value::Bool(false),
            TyKind::Char => Value::Char('\0'),
            TyKind::Unit => Value::Unit,
            TyKind::Array(e, n) if *e == Types::float(FloatKind::F32) => Value::Array(zero_array(m, *e, *n, at)),
            TyKind::Array(e, n) => return Open::Parts(any_array, vec![*e; *n as usize]),
            TyKind::Tuple(ts) => return Open::Parts(Value::Tuple, ts.to_vec()),
            TyKind::Struct(id) => match &m.ty(*id).kind {
                TypeDefKind::Struct { fields } => {
                    return Open::Parts(Value::Struct, fields.iter().map(|f| f.1).collect());
                }
                _ => onsa_diag::internal::bug(at, "the zero value of a struct type whose definition is not a struct"),
            },
            TyKind::Enum(id) => match &m.ty(*id).kind {
                TypeDefKind::Enum { variants } => {
                    let fields = variants.first().map(|v| v.1.clone()).unwrap_or_default();
                    return Open::Parts(|vs| Value::Enum { tag: 0, fields: vs }, fields);
                }
                _ => onsa_diag::internal::bug(at, "the zero value of an enum type whose definition is not an enum"),
            },
            TyKind::Span(e) => Value::Span(SpanRef { root: empty(e), projs: Vec::new(), start: 0, len: 0 }),
            TyKind::Buf(e) => Value::Buf(empty(e)),
            TyKind::FnPtr(_) => Value::Fn(FnId(u32::MAX)),
            TyKind::Closure(_) => Value::Closure { fn_: FnId(u32::MAX), caps: Rc::new([]) },
        })
    })
}

/// `n` elements of `elem`, each its [`zero`] (of the node at `at`).
pub fn zero_array(m: &Module, elem: CTy, n: u32, at: Option<Span>) -> ArrayData {
    match elem == Types::float(FloatKind::F32) {
        true => ArrayData::F32(vec![0.0; n as usize]),
        false => ArrayData::Any((0..n).map(|_| zero(m, elem, at)).collect()),
    }
}

/// Of each type of `m`, by its id, whether it is the type of the state of
/// a flow (`FlowMeta::states`): the struct types [`unset`] opens.
pub fn state_types(m: &Module) -> Vec<bool> {
    let mut of = vec![false; m.types.len()];
    for (id, _) in m.flows.iter().flat_map(|f| &f.states) {
        of[id.0 as usize] = true;
    }
    of
}

/// A value of `ty` not yet written (`ExprKind::Unset`, V-27): of an array,
/// each element (of an `F32` one too; of elements not opened, an
/// [`ArrayData::Unset`] of their number); of a type of the state of a flow
/// (`states`, of [`state_types`]), each field; of another type, one
/// [`Value::Unset`], which is written whole (no recursion into the types of
/// the program, R-319).
pub fn unset(m: &Module, states: &[bool], ty: CTy) -> Value {
    let state = |t: CTy| match m.tys.kind(t) {
        TyKind::Struct(id) if states[id.0 as usize] => match &m.ty(*id).kind {
            TypeDefKind::Struct { fields } => Some(fields.iter().map(|f| f.1).collect::<Vec<_>>()),
            _ => None,
        },
        _ => None,
    };
    let opened = |t: CTy| matches!(m.tys.kind(t), TyKind::Array(..)) || state(t).is_some();
    build(ty, &mut |t| match m.tys.kind(t) {
        TyKind::Array(e, n) if opened(*e) => Open::Parts(any_array, vec![*e; *n as usize]),
        TyKind::Array(_, n) => Open::Leaf(Value::Array(ArrayData::Unset(*n))),
        _ => state(t).map_or(Open::Leaf(Value::Unset), |fs| Open::Parts(Value::Struct, fs)),
    })
}

/// The `Show` string of a float (spec §6.3): the shortest decimal that reads
/// back to the value in its own type, as an Onsa float literal with a point
/// (`1.0`, `0.1`, `-0.0`), in the exponent form when the magnitude is at least
/// `1.0e21` or below `1.0e-7` (`1.0e308`, `1.5e-8`); `NaN`, `inf` and `-inf`.
/// `x` is the value (an `F32` widened exactly) and `exp` its Rust `{:e}` form
/// in its own type, which is the shortest round trip (`1.5e-8`, `1e308`).
fn show_float(x: f64, exp: &str) -> String {
    if x.is_nan() {
        return "NaN".into();
    }
    if x.is_infinite() {
        return if x < 0.0 { "-inf".into() } else { "inf".into() };
    }
    let (sign, exp) = match exp.strip_prefix('-') {
        Some(rest) => ("-", rest),
        None => ("", exp),
    };
    // `{:e}` of a finite float is always `<digits>[.<digits>]e<exponent>`.
    let Some((mantissa, e)) = exp.split_once('e') else {
        onsa_diag::internal::bug(None, format!("`{exp}` is not the exponent form of a float"))
    };
    let Ok(e) = e.parse::<i32>() else {
        onsa_diag::internal::bug(None, format!("`{exp}` has no exponent the form of a float has"))
    };
    let digits: String = mantissa.chars().filter(|c| c.is_ascii_digit()).collect();
    if x != 0.0 && (x.abs() >= 1.0e21 || x.abs() < 1.0e-7) {
        let (first, rest) = digits.split_at(1);
        let rest = if rest.is_empty() { "0" } else { rest };
        return format!("{sign}{first}.{rest}e{e}");
    }
    // The point goes after `e + 1` digits.
    let point = e + 1;
    let (int, frac) = if point <= 0 {
        ("0".to_string(), format!("{}{digits}", "0".repeat((-point) as usize)))
    } else if point as usize >= digits.len() {
        (format!("{digits}{}", "0".repeat(point as usize - digits.len())), String::new())
    } else {
        (digits[..point as usize].to_string(), digits[point as usize..].to_string())
    };
    let frac = if frac.is_empty() { "0".to_string() } else { frac };
    format!("{sign}{int}.{frac}")
}

/// Human-readable form for panic messages and test reports. Numbers are in
/// the `Show` form of spec §6.3 (`spec/tools.md` §4).
pub fn show(v: &Value) -> String {
    match v {
        Value::I8(x) => x.to_string(),
        Value::I16(x) => x.to_string(),
        Value::I32(x) => x.to_string(),
        Value::I64(x) => x.to_string(),
        Value::U8(x) => x.to_string(),
        Value::U16(x) => x.to_string(),
        Value::U32(x) => x.to_string(),
        Value::U64(x) => x.to_string(),
        Value::F32(x) => show_float(f64::from(*x), &format!("{x:e}")),
        Value::F64(x) => show_float(*x, &format!("{x:e}")),
        Value::Bool(b) => b.to_string(),
        // SPEC-GAP(S-270): a `Char` in its literal form (§6.3, S-1261 G5) with the escapes of Rust's
        // `{:?}`; which characters are escaped, and how, is not decided.
        Value::Char(c) => format!("{c:?}"),
        Value::Unit => "()".into(),
        Value::Array(ArrayData::F32(xs)) => format!("[F32; {}]", xs.len()),
        Value::Array(ArrayData::Any(xs)) => format!("[{}]", xs.iter().map(show).collect::<Vec<_>>().join(", ")),
        Value::Array(ArrayData::Unset(n)) => format!("[{}]", vec![show(&Value::Unset); *n as usize].join(", ")),
        Value::Tuple(xs) => format!("({})", xs.iter().map(show).collect::<Vec<_>>().join(", ")),
        Value::Struct(xs) => format!("{{ {} }}", xs.iter().map(show).collect::<Vec<_>>().join(", ")),
        Value::Enum { tag, fields } => {
            format!("#{tag}({})", fields.iter().map(show).collect::<Vec<_>>().join(", "))
        }
        Value::Span(s) => format!("Span[{}..{}]", s.start, s.start + s.len),
        Value::Buf(b) => format!("Buf[{}]", b.borrow().f32_samples().map(|v| v.len()).unwrap_or(0)),
        Value::Fn(f) | Value::Closure { fn_: f, .. } => format!("fn#{}", f.0),
        Value::Freed => "<freed>".into(),
        Value::Unset => "<unset>".into(),
    }
}

/// The `Show` string of `v`, a value of the type `ty` (§6.3): of an array
/// (of either storage), a tuple and an enum, by their parts, an enum by the
/// names of its variants. The enums with `Show` in this version are `Option`
/// and `Result` alone (a derive of it is E0200), which §6.3 writes with no
/// type name; no struct has it.
pub fn show_as(m: &Module, ty: CTy, v: &Value) -> String {
    let all = |xs: &mut dyn Iterator<Item = String>| xs.collect::<Vec<_>>().join(", ");
    match (m.tys.kind(ty), v) {
        (TyKind::Array(t, _), Value::Array(xs)) => {
            format!("[{}]", all(&mut (0..xs.len()).map(|i| show_as(m, *t, &xs.get(i)))))
        }
        (TyKind::Tuple(ts), Value::Tuple(xs)) => {
            format!("({})", all(&mut ts.iter().zip(xs).map(|(t, x)| show_as(m, *t, x))))
        }
        (TyKind::Enum(id), Value::Enum { tag, fields }) => match &m.ty(*id).kind {
            TypeDefKind::Enum { variants } if (*tag as usize) < variants.len() => {
                let (name, tys) = &variants[*tag as usize];
                match fields.is_empty() {
                    true => name.clone(),
                    false => format!("{name}({})", all(&mut tys.iter().zip(fields).map(|(t, x)| show_as(m, *t, x)))),
                }
            }
            _ => show(v),
        },
        _ => show(v),
    }
}
