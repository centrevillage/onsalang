//! Value operations for instruction execution.

use onsa_core::effects::{Own, own};
use onsa_core::verify::Form;
use onsa_core::{Bounds, Expr, ExprKind, Lit, Mode, MsgId, PanicOrigin, TyKind};
use onsa_diag::Span;

use crate::place::{ArgVal, Leaf, SeqRef, written};
use crate::value::{ArrayData, SpanRef, Value, int_value, show};
use crate::{Failure, Interp, Panic, R, Signal, internal, out_of_range};

impl<'m> Interp<'m> {
    pub(super) fn by_place(&self, mode: Mode, e: &Expr) -> bool {
        mode == Mode::Inout || (self.m.form == Form::Normal && mode.by_address(&self.m.tys, e.ty))
    }

    /// The panic `s` of the node `at` itself, not of a child: an internal
    /// error when [`own`] classifies the node `Pure` (W8-03), which the order
    /// of the normal form does not keep. Read on the way of a panic only.
    #[cold]
    #[inline(never)]
    pub(super) fn own_panic<T>(&self, at: &Expr, s: Signal) -> R<T> {
        if let Signal::Fail(f) = &s
            && let Failure::Panic(p) = &**f
            && own(at, &self.m.tys) == Own::Pure
        {
            internal(p.span, format!("{}, of a node classified pure", p.message));
        }
        Err(s)
    }

    pub(super) fn shown(&self, ty: onsa_core::CTy, v: &Value) -> String {
        onsa_diag::cut(&show(self.m, ty, v))
    }

    pub(super) fn panic_signal(
        &self,
        msg: MsgId,
        origin: PanicOrigin,
        shown: Option<[String; 2]>,
        span: Span,
    ) -> Signal {
        let message = self.m.messages[msg.0 as usize].clone();
        Signal::Fail(Box::new(Failure::Panic(Panic {
            message,
            span,
            calls: Vec::new(),
            origin,
            shown: shown.map(Box::new),
            input: None,
        })))
    }

    /// Materialize a typed Core literal in this interpreter's floating-point mode.
    #[inline(never)]
    pub fn literal(&self, l: &Lit, ty: onsa_core::CTy, at: Span) -> Value {
        match l {
            Lit::Int(n) => match self.kind(ty) {
                TyKind::Int(k) => int_value(*k, *n),
                _ => internal(at, "integer literal type"),
            },
            Lit::F32(x) => Value::F32(self.fp.get().f32(*x)),
            Lit::F64(x) => Value::F64(self.fp.get().f64(*x)),
            Lit::Bool(b) => Value::Bool(*b),
            Lit::Char(c) => Value::Char(*c),
            Lit::Unit => Value::Unit,
        }
    }

    pub(super) fn field_value(v: Value, index: u32, span: Span) -> R<Value> {
        match v {
            Value::Struct(fs) | Value::Tuple(fs) | Value::Enum { fields: fs, .. } => fs
                .into_iter()
                .nth(index as usize)
                .map_or_else(|| internal(span, "field out of range"), |v| Ok(written(v, span))),
            _ => internal(span, "field on a non-aggregate"),
        }
    }

    #[inline(never)]
    pub(super) fn index_value(&self, v: Value, i: u32, bounds: Bounds, span: Span) -> R<Value> {
        let s = self.seq_of_value(v, span)?;
        if i >= s.len {
            return out_of_range(bounds, span, format!("index {i} out of range for a sequence of length {}", s.len));
        }
        self.seq_get(&s, i, span)
    }

    pub(super) fn span_value(s: SeqRef) -> Value {
        Value::Span(SpanRef { root: s.root, projs: s.projs, start: s.start, len: s.len })
    }

    pub(super) fn array(&self, e: &Expr, out: Vec<Value>) -> Value {
        let elem = match self.kind(e.ty) {
            TyKind::Array(el, _) => *el,
            _ => internal(e.span, "array literal type"),
        };
        Value::Array(ArrayData::from_values(elem, out, Some(e.span)))
    }

    pub(super) fn repeat(&self, elem: &Expr, n: u32, v: Value) -> R<Value> {
        self.array_steps(elem.ty, n, elem.span)?;
        Ok(Value::Array(match v {
            Value::F32(x) => ArrayData::F32(vec![x; n as usize]),
            v => ArrayData::Any(vec![v; n as usize]),
        }))
    }

    pub(super) fn tag_value(&self, arg: ArgVal, e: &Expr) -> R<Value> {
        let span = e.span;
        let tag = match arg {
            ArgVal::Place(r) => self.peek(&r, span, |v| match v {
                Leaf::Val(Value::Enum { tag, .. }) => Some(*tag),
                _ => None,
            })?,
            ArgVal::Val(v) => match v {
                Value::Enum { tag, .. } => Some(tag),
                _ => None,
            },
        };
        if matches!(e.kind, ExprKind::Switch { .. }) {
            return Ok(Value::U32(tag.unwrap_or_else(|| internal(span, "switch on a non-enum"))));
        }
        let Some(tag) = tag else { internal(span, "tag of a non-enum") };
        match self.kind(e.ty) {
            TyKind::Int(k) => Ok(int_value(*k, tag as i128)),
            _ => internal(span, "tag type"),
        }
    }

    pub(super) fn payload_value(v: Value, tag: u32, index: u32, span: Span) -> R<Value> {
        match v {
            Value::Enum { tag: t, fields } if t == tag => {
                fields.into_iter().nth(index as usize).map_or_else(|| internal(span, "payload field out of range"), Ok)
            }
            _ => internal(span, "payload of the wrong variant"),
        }
    }
}
