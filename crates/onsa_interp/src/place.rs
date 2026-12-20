//! Places: locals, projections, and the sequences a primitive reads or
//! writes.

use onsa_core::{Bounds, CTy, DropWhen, Expr, FnId, LocalId, Place};
use onsa_diag::Span;

use crate::numeric::mismatch;
use crate::value::{ArrayData, Proj, Slot, SpanRef, Value, slot};
use crate::{Interp, R, internal, out_of_range};

/// A resolved memory location: a slot and the projections inside its value.
#[derive(Debug, Clone)]
pub struct PlaceRef {
    pub(super) root: Slot,
    pub(super) projs: Vec<Proj>,
}

/// What a local binding refers to.
#[derive(Debug, Clone)]
pub(super) enum Loc {
    Slot(Slot),
    /// An `inout` parameter: the caller's place; an alias (`StmtKind::Alias`): its place.
    Alias(PlaceRef),
}

pub(super) struct Frame {
    pub(super) locals: Vec<Option<Loc>>,
    /// The locals moved or dropped by a path since their `let` or their
    /// assignment as a whole: partly, which a drop `IfLive` leaves (V-11,
    /// W8-04). Empty till one is.
    pub(super) parted: Vec<bool>,
}

impl crate::Rendered<'_> {
    pub fn args(&self) -> impl Iterator<Item = (CTy, std::cell::Ref<'_, Value>)> {
        self.params.iter().map(|p| {
            let v = match self.frame.locals[p.local.0 as usize].as_ref().unwrap() {
                Loc::Slot(s) => s.borrow(),
                // Only aggregates are borrowed by address (§11.6).
                Loc::Alias(r) => std::cell::Ref::map(r.root.borrow(), |v| {
                    let Some(Leaf::Val(x)) = Interp::walk(v, &r.projs) else { unreachable!() };
                    x
                }),
            };
            (p.ty, v)
        })
    }
}

impl SpanRef {
    /// Borrow the backing array, including for a view into an aggregate.
    pub fn array(&self) -> std::cell::Ref<'_, ArrayData> {
        std::cell::Ref::map(self.root.borrow(), |v| {
            let Some(Leaf::Val(Value::Array(a))) = Interp::walk(v, &self.projs) else { unreachable!() };
            a
        })
    }
}

impl Frame {
    pub(super) fn new(locals: Vec<Option<Loc>>) -> Frame {
        Frame { locals, parted: Vec::new() }
    }

    /// The local `l` taken by a path (a `Move`, a `Drop`) now, or defined
    /// whole again (`part` false).
    pub(super) fn part(&mut self, l: LocalId, part: bool) {
        let i = l.0 as usize;
        if part && self.parted.len() <= i {
            self.parted.resize(self.locals.len().max(i + 1), false);
        }
        if let Some(p) = self.parted.get_mut(i) {
            *p = part;
        }
    }

    /// Whether `l` holds its value whole: defined, and taken by no path.
    pub(super) fn whole(&self, l: LocalId) -> bool {
        let i = l.0 as usize;
        self.locals[i].is_some() && !self.parted.get(i).copied().unwrap_or(false)
    }
}

/// A leaf found by walking projections.
pub(super) enum Leaf<'a> {
    Val(&'a Value),
    F32(f32),
}

enum LeafMut<'a> {
    Val(&'a mut Value),
    F32(&'a mut f32),
}

/// An argument after evaluation: a value, or the caller's place for `inout`
/// (and of a capture of a closure, [`Value::Closure`]).
#[derive(Debug, Clone)]
pub enum ArgVal {
    Val(Value),
    Place(PlaceRef),
}

/// A sequence a prim reads or writes: the array at `root` + `projs`, from
/// `start` for `len` elements.
pub(super) struct SeqRef {
    pub(super) root: Slot,
    pub(super) projs: Vec<Proj>,
    pub(super) start: u32,
    pub(super) len: u32,
}
impl<'m> Interp<'m> {
    // ------------------------------------------------------------ places

    pub(super) fn local_place(&self, f: &Frame, l: LocalId, span: Span) -> R<PlaceRef> {
        match &f.locals[l.0 as usize] {
            Some(Loc::Slot(s)) => Ok(PlaceRef { root: s.clone(), projs: Vec::new() }),
            Some(Loc::Alias(p)) => Ok(p.clone()),
            None => internal(span, "local read before initialization"),
        }
    }

    pub(super) fn should_drop(f: &Frame, p: &Place, when: DropWhen) -> bool {
        when != DropWhen::IfLive || f.whole(p.root())
    }

    /// Finish a leaf here. For parts, leave the place live until the call returns.
    pub(super) fn start_drop(
        &self,
        f: &mut Frame,
        p: &Place,
        r: PlaceRef,
        via: Option<FnId>,
        span: Span,
        paired: bool,
    ) -> R<Option<(FnId, Value)>> {
        if let Some(g) = via {
            let ty = self.m.fn_(g).params[0].ty;
            return Ok(Some((g, self.read(&r, ty, span)?)));
        }
        let b = self.peek(&r, span, |v| match v {
            Leaf::Val(Value::Buf(b)) => b.clone(),
            Leaf::Val(v) => mismatch(span, "a `Buf` to drop", v),
            Leaf::F32(x) => mismatch(span, "a `Buf` to drop", &Value::F32(x)),
        })?;
        if let Value::Freed = std::mem::replace(&mut *b.borrow_mut(), Value::Freed) {
            internal(span, "a `Buf` dropped twice");
        }
        self.count_buf(-1);
        Self::finish_drop(f, p, paired);
        Ok(None)
    }

    pub(super) fn finish_drop(f: &mut Frame, p: &Place, paired: bool) {
        match p {
            Place::Local(l) if matches!(f.locals[l.0 as usize], Some(Loc::Alias(_))) => {}
            Place::Local(l) => f.locals[l.0 as usize] = None,
            _ if paired => {}
            _ => f.part(p.root(), true),
        }
    }

    pub(super) fn assign_local(&self, f: &mut Frame, l: LocalId, v: Value, span: Span) -> R<()> {
        // A whole local gone (moved or dropped) is defined again, as by a
        // `let`; one taken by a path is whole again.
        f.part(l, false);
        if f.locals[l.0 as usize].is_none() {
            f.locals[l.0 as usize] = Some(Loc::Slot(slot(v)));
            return Ok(());
        }
        let r = self.local_place(f, l, span)?;
        self.write(&r, v, span)
    }

    pub(super) fn finish_move(f: &mut Frame, p: &Place) {
        match p {
            Place::Local(l) => f.locals[l.0 as usize] = None,
            _ => f.part(p.root(), true),
        }
    }

    #[inline]
    pub(super) fn read_local(&self, f: &Frame, l: LocalId, e: &Expr) -> R<Value> {
        match &f.locals[l.0 as usize] {
            Some(Loc::Slot(s)) => self.copy_read(&s.borrow(), e.ty, e.span),
            Some(Loc::Alias(p)) => self.read(p, e.ty, e.span),
            None => internal(e.span, "local read before initialization"),
        }
    }

    pub(super) fn pick(alts: &[Place], i: u32, span: Span) -> &Place {
        alts.get(i as usize).unwrap_or_else(|| internal(span, "the choice of a `Pick` past its alts"))
    }

    /// Field `i` of the variant `tag` of the enum at `r`: of another variant,
    /// an internal error (Core reads a payload under its tag test).
    pub(super) fn project_payload(&self, r: PlaceRef, tag: u32, i: u32, span: Span) -> R<PlaceRef> {
        let ok = self.peek(&r, span, |v| matches!(v, Leaf::Val(Value::Enum { tag: t, .. }) if *t == tag))?;
        if !ok {
            internal(span, "payload of the wrong variant");
        }
        self.project_field(r, i, span)
    }

    pub(super) fn project_field(&self, mut r: PlaceRef, i: u32, span: Span) -> R<PlaceRef> {
        if let Some(target) = self.peek(&r, span, |v| match v {
            Leaf::Val(Value::Ref(p)) => Some(p.clone()),
            Leaf::Val(Value::Struct(fs) | Value::Tuple(fs) | Value::Enum { fields: fs, .. })
                if (i as usize) < fs.len() =>
            {
                None
            }
            _ => internal(span, "field projection on a non-aggregate"),
        })? {
            r = target;
        }
        r.projs.push(Proj::Field(i));
        Ok(r)
    }

    /// Index into the sequence at `r`, following `Span` / `Buf` indirection.
    pub(super) fn project_index(&self, r: PlaceRef, i: u32, bounds: Bounds, span: Span) -> R<PlaceRef> {
        enum Kind {
            Array(u32),
            Span(SpanRef),
            Buf(Slot),
            Other,
        }
        let kind = self.peek(&r, span, |v| match v {
            Leaf::Val(Value::Array(a)) => Kind::Array(a.len()),
            Leaf::Val(Value::Span(s)) => Kind::Span(s.clone()),
            Leaf::Val(Value::Buf(b)) => Kind::Buf(b.clone()),
            _ => Kind::Other,
        })?;
        match kind {
            Kind::Array(len) => {
                if i >= len {
                    return out_of_range(
                        bounds,
                        span,
                        format!("index {i} out of range for a sequence of length {len}"),
                    );
                }
                let mut r = r;
                r.projs.push(Proj::Index(i));
                Ok(r)
            }
            Kind::Span(s) => {
                if i >= s.len {
                    return out_of_range(
                        bounds,
                        span,
                        // As a span read as a value says (`exec.rs::index_value`): N6 may name one.
                        format!("index {i} out of range for a sequence of length {}", s.len),
                    );
                }
                let mut projs = s.projs.clone();
                projs.push(Proj::Index(s.start + i));
                Ok(PlaceRef { root: s.root, projs })
            }
            Kind::Buf(b) => {
                let len = buf_len(&b, span);
                if i >= len {
                    return out_of_range(bounds, span, format!("index {i} out of range for a buffer of length {len}"));
                }
                Ok(PlaceRef { root: b, projs: vec![Proj::Index(i)] })
            }
            Kind::Other => internal(span, "index on a non-sequence"),
        }
    }

    fn walk<'a>(v: &'a Value, projs: &[Proj]) -> Option<Leaf<'a>> {
        let mut cur = v;
        for (k, p) in projs.iter().enumerate() {
            match (cur, p) {
                (Value::Struct(fs) | Value::Tuple(fs) | Value::Enum { fields: fs, .. }, Proj::Field(i)) => {
                    cur = fs.get(*i as usize)?;
                }
                (Value::Array(a), Proj::Index(i)) => match a {
                    ArrayData::Any(xs) => cur = xs.get(*i as usize)?,
                    ArrayData::F32(xs) => {
                        return if k + 1 == projs.len() { xs.get(*i as usize).map(|x| Leaf::F32(*x)) } else { None };
                    }
                    ArrayData::Unset(n) => cur = if i < n { UNSET } else { return None },
                },
                _ => return None,
            }
        }
        Some(Leaf::Val(cur))
    }

    /// The leaf at `projs` in `v`, to write: an array of no element written
    /// on the way is widened ([`ArrayData::widen`]) to write one.
    fn walk_mut<'a>(v: &'a mut Value, projs: &[Proj]) -> Option<LeafMut<'a>> {
        let mut cur = v;
        for (k, p) in projs.iter().enumerate() {
            match (cur, p) {
                (Value::Struct(fs) | Value::Tuple(fs) | Value::Enum { fields: fs, .. }, Proj::Field(i)) => {
                    cur = fs.get_mut(*i as usize)?;
                }
                (Value::Array(a), Proj::Index(i)) => {
                    a.widen();
                    match a {
                        ArrayData::Any(xs) => cur = xs.get_mut(*i as usize)?,
                        ArrayData::F32(xs) => {
                            return if k + 1 == projs.len() { xs.get_mut(*i as usize).map(LeafMut::F32) } else { None };
                        }
                        // Widened above.
                        ArrayData::Unset(_) => return None,
                    }
                }
                _ => return None,
            }
        }
        Some(LeafMut::Val(cur))
    }

    /// The value at `r`, of which a part is read or written: one not yet
    /// written, an internal error at `span` (of no part, V-27).
    pub(super) fn peek<T>(&self, r: &PlaceRef, span: Span, f: impl FnOnce(Leaf<'_>) -> T) -> R<T> {
        let v = r.root.borrow();
        match Self::walk(&v, &r.projs) {
            Some(Leaf::Val(Value::Unset)) => internal(span, "a part of a place not yet written"),
            Some(leaf) => Ok(f(leaf)),
            None => internal(span, "dangling place"),
        }
    }

    /// The value at `r`, read by the node at `span`: one not yet written
    /// ([`Value::Unset`]), an internal error there; a whole value with a part
    /// not yet written is copied as it is (V-27).
    pub(super) fn read(&self, r: &PlaceRef, ty: CTy, span: Span) -> R<Value> {
        let v = r.root.borrow();
        match Self::walk(&v, &r.projs) {
            Some(Leaf::Val(x)) => self.copy_read(x, ty, span),
            Some(Leaf::F32(x)) => Ok(Value::F32(x)),
            None => internal(span, "dangling place"),
        }
    }

    #[inline]
    pub(super) fn copy_read(&self, x: &Value, ty: CTy, span: Span) -> R<Value> {
        if self.steps.get().is_some()
            && matches!(x, Value::Array(_) | Value::Tuple(_) | Value::Struct(_) | Value::Enum { .. })
        {
            self.spend(self.m.facts(ty).leaves, span)?;
        }
        Ok(written(x.clone(), span))
    }

    pub(super) fn write(&self, r: &PlaceRef, value: Value, span: Span) -> R<()> {
        let mut v = r.root.borrow_mut();
        match Self::walk_mut(&mut v, &r.projs) {
            Some(LeafMut::Val(x)) => {
                *x = value;
                Ok(())
            }
            Some(LeafMut::F32(x)) => match value {
                Value::F32(y) => {
                    *x = y;
                    Ok(())
                }
                _ => internal(span, "non-F32 written into an F32 array"),
            },
            None => internal(span, "dangling place"),
        }
    }

    pub(super) fn seq_of_place(&self, r: PlaceRef, span: Span) -> R<SeqRef> {
        enum K {
            Array(u32),
            Span(SpanRef),
            Buf(Slot),
            Other,
        }
        let k = self.peek(&r, span, |v| match v {
            Leaf::Val(Value::Array(a)) => K::Array(a.len()),
            Leaf::Val(Value::Span(s)) => K::Span(s.clone()),
            Leaf::Val(Value::Buf(b)) => K::Buf(b.clone()),
            _ => K::Other,
        })?;
        match k {
            K::Array(len) => Ok(SeqRef { root: r.root, projs: r.projs, start: 0, len }),
            K::Span(s) => Ok(SeqRef { root: s.root, projs: s.projs, start: s.start, len: s.len }),
            K::Buf(b) => {
                let len = buf_len(&b, span);
                Ok(SeqRef { root: b, projs: Vec::new(), start: 0, len })
            }
            K::Other => internal(span, "sequence expected"),
        }
    }

    pub(super) fn seq_of_value(&self, v: Value, span: Span) -> R<SeqRef> {
        match v {
            Value::Span(s) => Ok(SeqRef { root: s.root, projs: s.projs, start: s.start, len: s.len }),
            Value::Buf(b) => {
                let len = buf_len(&b, span);
                Ok(SeqRef { root: b, projs: Vec::new(), start: 0, len })
            }
            Value::Array(a) => {
                let len = a.len();
                Ok(SeqRef { root: slot(Value::Array(a)), projs: Vec::new(), start: 0, len })
            }
            _ => internal(span, "sequence expected"),
        }
    }

    pub(super) fn seq_get(&self, s: &SeqRef, i: u32, span: Span) -> R<Value> {
        let mut projs = s.projs.clone();
        projs.push(Proj::Index(s.start + i));
        let r = PlaceRef { root: s.root.clone(), projs };
        let v = r.root.borrow();
        match Self::walk(&v, &r.projs) {
            Some(Leaf::Val(x)) => Ok(written(x.clone(), span)),
            Some(Leaf::F32(x)) => Ok(Value::F32(x)),
            None => internal(span, "dangling sequence"),
        }
    }

    pub(super) fn seq_set(&self, s: &SeqRef, i: u32, v: Value, span: Span) -> R<()> {
        let mut projs = s.projs.clone();
        projs.push(Proj::Index(s.start + i));
        self.write(&PlaceRef { root: s.root.clone(), projs }, v, span)
    }

    /// Fast path: the `f32` slice of a sequence, when its storage is `F32`.
    pub(super) fn with_f32_slice<T>(&self, s: &SeqRef, f: impl FnOnce(&mut [f32]) -> T) -> Option<T> {
        let mut v = s.root.borrow_mut();
        match Self::walk_mut(&mut v, &s.projs) {
            Some(LeafMut::Val(Value::Array(data))) => match data {
                ArrayData::F32(xs) => {
                    let (a, b) = (s.start as usize, (s.start + s.len) as usize);
                    Some(f(&mut xs[a..b]))
                }
                ArrayData::Any(_) | ArrayData::Unset(_) => None,
            },
            _ => None,
        }
    }
}

/// An element of an [`ArrayData::Unset`], which [`Interp::walk`] finds.
const UNSET: &Value = &Value::Unset;

/// `v`, read by the node at `span` ([`Interp::read`]).
#[inline]
pub(super) fn written(v: Value, span: Span) -> Value {
    match v {
        Value::Unset => internal(span, "a read of a place not yet written"),
        v => v,
    }
}

/// The length of the `Buf` in `b`, whose slot holds an array.
#[track_caller]
fn buf_len(b: &Slot, span: Span) -> u32 {
    match &*b.borrow() {
        Value::Array(a) => a.len(),
        v => mismatch(span, "the array of a `Buf`", v),
    }
}
