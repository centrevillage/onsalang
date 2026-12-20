//! The primitives of Core ([`Prim`]).

use onsa_core::prim::{CheckedOp, MathFn, NAN_BITS_F32, NAN_BITS_F64, Prim};
use onsa_core::{Arg, BinOp, Expr, FloatKind, FnId, IntKind, Overflow, TyKind};
use onsa_diag::Span;

use crate::numeric::{float_of, int_of, math_f32, math_f64, mismatch, trunc_to_int};
use crate::place::ArgVal;
use crate::value::{SpanRef, Value, int_value, slot, zero_array};
use crate::{FpMode, Interp, R, internal, panic};

pub(super) enum Primitive {
    Value(Value),
    Soft(FnId, Vec<ArgVal>),
}

pub(super) fn sequence(prim: &Prim, i: usize) -> bool {
    match prim {
        Prim::Len | Prim::Slice | Prim::Fill => i == 0,
        Prim::AddFrom | Prim::CopyFrom => true,
        _ => false,
    }
}

impl<'m> Interp<'m> {
    /// Resolve the sequence before evaluating the next operand.
    pub(super) fn seq_of_arg(&self, arg: ArgVal, span: Span) -> R<Value> {
        Ok(Self::span_value(match arg {
            ArgVal::Place(r) => self.seq_of_place(r, span)?,
            ArgVal::Val(v) => self.seq_of_value(v, span)?,
        }))
    }

    /// A depth panic belongs to the Onsa call, outside own_panic (S-1346).
    pub(super) fn primitive(&self, prim: &Prim, args: &[Arg], mut vs: Vec<Value>, at: &Expr) -> R<Primitive> {
        if let Prim::Math(mf, k) = prim {
            if self.fp.get() == FpMode::Strict || *mf == MathFn::Abs {
                return Ok(self.math(prim, *mf, *k, &vs, at.span));
            }
            vs.iter_mut().for_each(Value::flush);
            let mut result = self.math(prim, *mf, *k, &vs, at.span);
            if let Primitive::Value(v) = &mut result {
                v.flush();
            }
            return Ok(result);
        }
        if sequence(prim, 0) || matches!(prim, Prim::BufZeroed | Prim::BufFilled) {
            return self.seq_prim(prim, args, vs, at).map(Primitive::Value);
        }
        self.prim_values(prim, &vs, at.span).map(Primitive::Value).or_else(|s| self.own_panic(at, s))
    }

    /// The primitives that take their receiver as a sequence reference.
    #[inline(never)]
    fn seq_prim(&self, prim: &Prim, args: &[Arg], vs: Vec<Value>, at: &Expr) -> R<Value> {
        let (ty, span) = (at.ty, at.span);
        let mut values = vs.into_iter();
        let mut next = || values.next().unwrap();
        let bound = |v: Value, i: usize| int_of(&v, IntKind::U32, args[i].expr.span) as u32;
        let charge = |len| {
            if self.steps.get().is_some() {
                let parts = onsa_core::Parts { tys: &self.m.tys, types: &self.m.types };
                let elem = parts.elem(args[0].expr.ty).unwrap_or_else(|_| internal(span, "sequence expected"));
                self.array_steps(elem, len, span)?;
            }
            Ok(())
        };
        match prim {
            Prim::Len => {
                let s = self.seq_of_value(next(), span)?;
                Ok(Value::U32(s.len))
            }
            Prim::Slice => {
                let s = self.seq_of_value(next(), span)?;
                let from = bound(next(), 1);
                let to = bound(next(), 2);
                if from > to || to > s.len {
                    let msg = format!("slice {from}..{to} is out of range for a sequence of length {}", s.len);
                    return panic(span, msg).or_else(|s| self.own_panic(at, s));
                }
                Ok(Value::Span(SpanRef { root: s.root, projs: s.projs, start: s.start + from, len: to - from }))
            }
            Prim::Fill => {
                let s = self.seq_of_value(next(), span)?;
                let v = next();
                charge(s.len)?;
                if let Value::F32(x) = v
                    && self.with_f32_slice(&s, |xs| xs.fill(x)).is_some()
                {
                    return Ok(Value::Unit);
                }
                for i in 0..s.len {
                    self.seq_set(&s, i, v.clone(), span)?;
                }
                Ok(Value::Unit)
            }
            Prim::AddFrom | Prim::CopyFrom => {
                let dst = self.seq_of_value(next(), span)?;
                let src = self.seq_of_value(next(), span)?;
                if dst.len != src.len {
                    return panic(span, format!("span lengths differ: {} and {}", dst.len, src.len));
                }
                charge(dst.len)?;
                let add = *prim == Prim::AddFrom;
                let fp = self.fp.get();
                let src_vals: Option<Vec<f32>> = self.with_f32_slice(&src, |xs| xs.to_vec());
                if let Some(sv) = src_vals
                    && self
                        .with_f32_slice(&dst, |xs| {
                            for (d, s) in xs.iter_mut().zip(&sv) {
                                if add {
                                    *d = match fp {
                                        FpMode::Strict => *d + *s,
                                        FpMode::Ftz(tiny) => tiny.binary32(BinOp::Add, *d, *s, |x, y| x + y),
                                    };
                                } else {
                                    *d = *s;
                                }
                            }
                        })
                        .is_some()
                {
                    return Ok(Value::Unit);
                }
                for i in 0..dst.len {
                    let sv = self.seq_get(&src, i, span)?;
                    let nv = if add {
                        self.binary(BinOp::Add, Overflow::Checked, self.seq_get(&dst, i, span)?, sv, span)?
                    } else {
                        sv
                    };
                    self.seq_set(&dst, i, nv, span)?;
                }
                Ok(Value::Unit)
            }
            Prim::BufFilled => {
                let n = bound(next(), 0);
                let array = self.repeat(&args[1].expr, n, next())?;
                self.count_buf(1);
                Ok(Value::Buf(slot(array)))
            }
            Prim::BufZeroed => {
                let n = bound(next(), 0);
                let elem = match self.kind(ty) {
                    TyKind::Buf(e) => *e,
                    _ => internal(span, "render buffer type"),
                };
                self.array_steps(elem, n, span)?;
                self.count_buf(1);
                Ok(Value::Buf(slot(Value::Array(zero_array(self.m, elem, n, Some(span))))))
            }
            _ => internal(span, "not a sequence primitive"),
        }
    }

    /// A primitive on the values of its arguments. Each operand has the type
    /// the primitive names, or the interpreter stops with an internal error
    /// (R-92 (1)).
    #[inline(never)]
    fn prim_values(&self, prim: &Prim, vs: &[Value], span: Span) -> R<Value> {
        match prim {
            Prim::Math(..) => unreachable!(),
            Prim::IntAbs(k) => {
                let [a] = args(prim, vs, span);
                let x = int_of(a, *k, span);
                let r = x.abs();
                if !k.in_range(r) {
                    return panic(span, format!("integer overflow in `abs({x})`"));
                }
                Ok(int_value(*k, r))
            }
            Prim::IntMin(k) | Prim::IntMax(k) => {
                let [a, b] = args(prim, vs, span);
                let (x, y) = (int_of(a, *k, span), int_of(b, *k, span));
                Ok(int_value(*k, if matches!(prim, Prim::IntMin(_)) { x.min(y) } else { x.max(y) }))
            }
            Prim::NarrowParts { from, to } => {
                let [a] = args(prim, vs, span);
                Ok(parts(*to, Some(int_of(a, *from, span))))
            }
            Prim::IntToFloat { from, to } => {
                let [a] = args(prim, vs, span);
                let x = int_of(a, *from, span);
                // Round to nearest, ties to even (§3.3): Rust's `as` from an integer.
                Ok(match to {
                    FloatKind::F32 => Value::F32(x as f32),
                    FloatKind::F64 => Value::F64(x as f64),
                })
            }
            Prim::FloatToFloat { from, to } => {
                let [a] = args(prim, vs, span);
                let x = float_of(a, *from, span);
                let fp = self.fp.get();
                Ok(match (from, to) {
                    (FloatKind::F64, FloatKind::F32) => Value::F32(fp.narrow(x)),
                    (FloatKind::F32, FloatKind::F32) => Value::F32(fp.f32(x as f32)),
                    (FloatKind::F32, FloatKind::F64) => Value::F64(fp.f32(x as f32) as f64),
                    (FloatKind::F64, FloatKind::F64) => Value::F64(fp.f64(x)),
                })
            }
            Prim::TruncToInt { from, to, sat } => {
                let [a] = args(prim, vs, span);
                Ok(int_value(*to, trunc_to_int(float_of(a, *from, span), *from, *to, *sat, span)?))
            }
            Prim::ToBits(k) => {
                let [a] = args(prim, vs, span);
                // A NaN reads as the positive quiet NaN (spec §3.4, S-106).
                Ok(match (k, a) {
                    (FloatKind::F32, Value::F32(x)) => Value::U32(if x.is_nan() { NAN_BITS_F32 } else { x.to_bits() }),
                    (FloatKind::F64, Value::F64(x)) => Value::U64(if x.is_nan() { NAN_BITS_F64 } else { x.to_bits() }),
                    _ => mismatch(span, &format!("an `{}`", k.name()), a),
                })
            }
            Prim::FromBits(k) => {
                let [a] = args(prim, vs, span);
                Ok(match k {
                    FloatKind::F32 => {
                        Value::F32(self.fp.get().f32(f32::from_bits(int_of(a, IntKind::U32, span) as u32)))
                    }
                    FloatKind::F64 => {
                        Value::F64(self.fp.get().f64(f64::from_bits(int_of(a, IntKind::U64, span) as u64)))
                    }
                })
            }
            Prim::Parts(op, k) => {
                let [a, b] = args(prim, vs, span);
                let (x, y) = (int_of(a, *k, span), int_of(b, *k, span));
                let r = match op {
                    CheckedOp::Add => x.checked_add(y),
                    CheckedOp::Sub => x.checked_sub(y),
                    CheckedOp::Mul => x.checked_mul(y),
                    CheckedOp::Div => (y != 0).then(|| x / y),
                };
                Ok(parts(*k, r))
            }
            Prim::DivEuclid(k) | Prim::RemEuclid(k) => {
                let [a, b] = args(prim, vs, span);
                let (x, y) = (int_of(a, *k, span), int_of(b, *k, span));
                if y == 0 {
                    return panic(span, "division by zero");
                }
                // `MIN.rem_euclid(-1)` is 0; `MIN.div_euclid(-1)` does not fit (§3.4).
                let r = if matches!(prim, Prim::DivEuclid(_)) { x.div_euclid(y) } else { x.rem_euclid(y) };
                if !k.in_range(r) {
                    return panic(span, format!("integer overflow in euclidean division of {x} by {y}"));
                }
                Ok(int_value(*k, r))
            }
            Prim::IsNan(k) => {
                let [a] = args(prim, vs, span);
                Ok(Value::Bool(float_of(a, *k, span).is_nan()))
            }
            Prim::IsFinite(k) => {
                let [a] = args(prim, vs, span);
                Ok(Value::Bool(float_of(a, *k, span).is_finite()))
            }
            Prim::Check => internal(span, "expected a check instruction"),
            Prim::Gen(op) => crate::std_fns::generator(*op, vs, span),
            Prim::AssertNear => self.assert_near(prim, vs, span),
            Prim::BytesDefault | Prim::StrLen => self.lacking(prim, span),
            Prim::Len
            | Prim::Slice
            | Prim::Fill
            | Prim::AddFrom
            | Prim::CopyFrom
            | Prim::BufFilled
            | Prim::BufZeroed => internal(span, format!("the sequence primitive `{}` on values", prim.name())),
        }
    }

    fn math(&self, prim: &Prim, mf: MathFn, k: FloatKind, vs: &[Value], span: Span) -> Primitive {
        let (x, y) = if mf.arity() == 2 {
            let [a, b] = args(prim, vs, span);
            (float_of(a, k, span), float_of(b, k, span))
        } else {
            let [a] = args(prim, vs, span);
            (float_of(a, k, span), 0.0)
        };
        if !mf.is_exact() {
            let Some(&id) = self.m.soft.get(&(mf, k)) else {
                internal(span, format!("{} lowered without a soft binding", prim.name()));
            };
            return Primitive::Soft(id, vs.iter().cloned().map(ArgVal::Val).collect());
        }
        // An `F32` operand is exact as an `f64`, and back.
        Primitive::Value(match k {
            FloatKind::F32 => Value::F32(math_f32(mf, x as f32, y as f32)),
            FloatKind::F64 => Value::F64(math_f64(mf, x, y)),
        })
    }
}

/// Whether the interpreter provides `prim` (S-69 (3), spec §15.2): the one
/// place that decides it (D-15). A run that reaches one it does not provide
/// is E0200 before it starts ([`crate::unsupported`]).
pub(crate) fn supports(p: &Prim) -> bool {
    match p {
        Prim::BytesDefault | Prim::StrLen => false,
        Prim::Math(..)
        | Prim::IntAbs(_)
        | Prim::IntMin(_)
        | Prim::IntMax(_)
        | Prim::NarrowParts { .. }
        | Prim::IntToFloat { .. }
        | Prim::FloatToFloat { .. }
        | Prim::TruncToInt { .. }
        | Prim::ToBits(_)
        | Prim::FromBits(_)
        | Prim::Parts(..)
        | Prim::DivEuclid(_)
        | Prim::RemEuclid(_)
        | Prim::IsNan(_)
        | Prim::IsFinite(_)
        | Prim::Len
        | Prim::Slice
        | Prim::Fill
        | Prim::AddFrom
        | Prim::CopyFrom
        | Prim::BufFilled
        | Prim::BufZeroed
        | Prim::Check
        | Prim::Gen(_)
        | Prim::AssertNear => true,
    }
}

/// The `(Bool, T)` of `narrow_parts` and `add_parts` (and the others):
/// whether the exact result `r` is a value of `k`, and it (0 when not).
fn parts(k: IntKind, r: Option<i128>) -> Value {
    match r {
        Some(r) if k.in_range(r) => Value::Tuple(vec![Value::Bool(true), int_value(k, r)]),
        _ => Value::Tuple(vec![Value::Bool(false), int_value(k, 0)]),
    }
}

/// The `N` operands of `prim` (an internal error for another number).
#[track_caller]
pub(super) fn args<'v, const N: usize>(prim: &Prim, vs: &'v [Value], span: Span) -> &'v [Value; N] {
    match vs.try_into() {
        Ok(a) => a,
        Err(_) => internal(span, format!("`{}` given {} operands, not {N}", prim.name(), vs.len())),
    }
}
