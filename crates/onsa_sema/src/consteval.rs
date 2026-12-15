//! Compile-time values of `const` items whose initializer is a literal, a
//! negated literal, or an aggregate of those (T2-11, spec §6.6). Initializers
//! that call functions are evaluated by the interpreter in M3.

use onsa_syntax::ast::{ExprId, ExprKind, Lit, UnOp};
use serde::{Deserialize, Serialize};

use crate::body::{Checker, Target};
use crate::ty::{IntKind, Ty};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ConstValue {
    Int(i128),
    /// The value rounded once to its type (`onsa_syntax::float_value`): an
    /// `F32` value is held exactly, so it is not rounded twice (R-20).
    Float(f64),
    /// A float literal (with a `-` written on it) whose type was still open
    /// when it was evaluated (the initial value of a delay whose type a later
    /// statement decides, `prev~(^y, 0.1)`): the lowering rounds it once to
    /// the decided type (`onsa_syntax::float_value`, R-20).
    FloatText(String),
    Bool(bool),
    Char(char),
    Unit,
    Array(Vec<ConstValue>),
    /// Keep repetitions compact until the evaluator charges their leaves (§12.5).
    Repeat(Box<ConstValue>, usize),
    Tuple(Vec<ConstValue>),
    /// Struct fields in declaration order.
    Struct(Vec<ConstValue>),
}

impl ConstValue {
    /// Lower the original initializer for these values: a read of another
    /// constant must not pay again for making its array.
    pub fn has_repeat(&self) -> bool {
        match self {
            Self::Repeat(..) => true,
            Self::Array(xs) | Self::Tuple(xs) | Self::Struct(xs) => xs.iter().any(Self::has_repeat),
            _ => false,
        }
    }
}

/// The body of `ck` reads a constant whose check stopped at an error (§18.1;
/// one not checked yet is none): it has no value, an evaluation reading it
/// gives none and reports nothing ([`eval`]), and neither does the unit.
pub(crate) fn reads_failed(ck: &Checker<'_>) -> bool {
    ck.info.targets.values().any(|t| match t {
        Target::Const { def, of: None, .. } => ck.a.bodies.get(def).is_some_and(|b| !b.complete),
        _ => false,
    })
}

/// Only an attribute still reports overflow here. Other initializers
/// without a folded value are evaluated in Core (§6.6).
pub(crate) enum Folded {
    Value(ConstValue),
    Overflow(IntKind),
    Unknown,
}

pub(crate) fn eval(ck: &mut Checker<'_>, e: ExprId) -> Folded {
    let mut overflow = None;
    match fold(ck, e, &mut overflow) {
        Some(v) => Folded::Value(v),
        None => overflow.map_or(Folded::Unknown, Folded::Overflow),
    }
}

fn fold(ck: &mut Checker<'_>, e: ExprId, overflow: &mut Option<IntKind>) -> Option<ConstValue> {
    let expr = ck.expr(e);
    match &expr.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(ConstValue::Int(*value as i128)),
        ExprKind::Lit(Lit::Float { text }) => match ck.ty(ck.shallow(ck.body_type(e)?)) {
            Ty::Float(k) => onsa_syntax::float_value(text, k.width()).ok().map(ConstValue::Float),
            Ty::Var(_) => Some(ConstValue::FloatText(text.clone())),
            _ => None,
        },
        ExprKind::Lit(Lit::Bool(b)) => Some(ConstValue::Bool(*b)),
        ExprKind::Lit(Lit::Char(c)) => Some(ConstValue::Char(*c)),
        ExprKind::Unary { op: UnOp::Neg, expr: inner } => match fold(ck, *inner, overflow)? {
            ConstValue::Int(v) => {
                // The first minus belongs to the literal (S-184). Check each
                // result, even if a later minus would put it back in range.
                let Ty::Int(k) = ck.ty(ck.shallow(ck.body_type(e)?)) else { return None };
                match crate::int_ops::neg(k, v) {
                    Ok(r) => Some(ConstValue::Int(r)),
                    Err(_) => {
                        *overflow = Some(k);
                        None
                    }
                }
            }
            ConstValue::Float(v) => Some(ConstValue::Float(-v)),
            ConstValue::FloatText(t) => {
                Some(ConstValue::FloatText(t.strip_prefix('-').map_or_else(|| format!("-{t}"), str::to_string)))
            }
            _ => None,
        },
        ExprKind::Tuple(elems) => {
            if elems.is_empty() {
                return Some(ConstValue::Unit);
            }
            elems.iter().map(|&x| fold(ck, x, overflow)).collect::<Option<Vec<_>>>().map(ConstValue::Tuple)
        }
        ExprKind::Array(elems) => {
            elems.iter().map(|&x| fold(ck, x, overflow)).collect::<Option<Vec<_>>>().map(ConstValue::Array)
        }
        ExprKind::Repeat { elem, len } => {
            let v = fold(ck, *elem, overflow)?;
            // The type and the constant are recorded at the whole length (`const_len`), its literal in parentheses too.
            let n = match ck.body_type(*len).and_then(|_| match &ck.expr(*len).kind {
                ExprKind::Lit(Lit::Int { value, .. }) => Some(*value as usize),
                _ => None,
            }) {
                Some(n) => n,
                None => match ck.target_of(*len) {
                    Some(Target::Const { def, of: None, .. }) => match &ck.a.def(def).kind {
                        crate::def::DefKind::Const(c) => c.int_value? as usize,
                        _ => return None,
                    },
                    _ => return None,
                },
            };
            Some(ConstValue::Repeat(Box::new(v), n))
        }
        ExprKind::Struct { fields, .. } => {
            // Fields in declaration order.
            let t = ck.body_type(e)?;
            let Ty::Named(d, _) = ck.a.types.get(t).clone() else { return None };
            let def = ck.a.def(d).as_struct()?.clone();
            let crate::def::Fields::Named(fs) = &def.fields else { return None };
            let mut out = Vec::new();
            for f in fs {
                let (_, v) = fields.iter().find(|(n, _)| n.name == f.name)?;
                out.push(fold(ck, *v, overflow)?);
            }
            Some(ConstValue::Struct(out))
        }
        ExprKind::Path(_) | ExprKind::Field { .. } => match ck.target_of(e) {
            // A member of a type parameter has a value of its instantiation.
            Some(Target::Const { def, of: None, .. }) => ck.a.const_values.get(&def).cloned(),
            _ => None,
        },
        _ => None,
    }
}
