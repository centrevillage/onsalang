//! The C lvalues of the places: locals, fields and elements.

use super::*;
use onsa_core::{NoPart, Parts};

/// The base of a field access: a C lvalue, or the name of a pointer to the
/// record (a local [`LocalC`] reaches through one), whose field is `p->f`.
pub(super) type Base = (String, bool);

impl<'a, 'm> FnEmitter<'a, 'm> {
    /// The base of a field access of the local `l`: its name, and whether it is of a pointer.
    pub(super) fn base_of_local(&self, l: LocalId) -> R<Base> {
        let c = self.local(l)?;
        Ok((c.name.clone(), c.ptr))
    }

    /// Render a field access on a C lvalue / rvalue of type `base_ty`.
    pub(super) fn field_access(&mut self, (base, ptr): &Base, base_ty: CTy, index: u32) -> R<String> {
        let dot = if *ptr { format!("{base}->") } else { format!("{base}.") };
        match self.kind(base_ty) {
            TyKind::Ref(_) => Err(internal("field through a bulk pointer")),
            TyKind::Tuple(_) => Ok(format!("{dot}f{index}")),
            TyKind::Struct(id) => {
                let (fname, _) = self.cx.fields(*id).get(index as usize).ok_or_else(|| internal("field index"))?;
                if let Some(b) = self.cx.bulk.get(id).cloned()
                    && b.fields.contains(&index)
                {
                    return Ok(format!("(*({}*){dot}bulk).{}", b.struct_name, ident(fname)));
                }
                Ok(format!("{dot}{}", ident(fname)))
            }
            _ => Err(internal("field of a non-record")),
        }
    }

    /// The type of the place `p` and its C lvalue, in one walk from its root.
    pub(super) fn place(&mut self, p: &Place) -> R<(CTy, String)> {
        let m = self.cx.m;
        let parts = Parts { tys: &m.tys, types: &m.types };
        let part = |t: Result<CTy, NoPart>| t.map_err(|n| internal(&format!("the type of a place: {n:?}")));
        match p {
            Place::Local(l) => Ok((self.local_ty(*l), self.local(*l)?.lvalue())),
            Place::Field(b, i) => {
                let (bt, bs) = match &**b {
                    Place::Local(l) => (self.local_ty(*l), self.base_of_local(*l)?),
                    _ => self.place(b).map(|(t, s)| (t, (s, false)))?,
                };
                let s = self.field_access(&bs, bt, *i)?;
                Ok((part(parts.field(bt, *i))?, s))
            }
            Place::Index(b, i, at, bounds) => {
                let (bt, bs) = self.place(b)?;
                let idx = self.expr(i)?;
                let s = self.index_access(&bs, bt, &idx, *at, *bounds)?;
                Ok((part(parts.elem(bt))?, s))
            }
            Place::Payload(b, tag, i) => {
                let (bt, bs) = self.place(b)?;
                let s = self.payload_access(&bs, bt, *tag, *i)?;
                Ok((part(parts.payload(bt, *tag, *i))?, s))
            }
            Place::Pick { choice, alts } => self.pick(choice, alts, "const "),
        }
    }

    /// A `Pick` (V-35: at the top of the place of a statement), before the
    /// statement: `const T* onsa_pN; switch (c) { case 0: onsa_pN = &a0;
    /// break; … default: onsa_pN = &aK; }` (the last alt `default`, so C
    /// sees it set), its place `(*onsa_pN)`; the pointer `qualifier`.
    /// An inner `Pick` puts its `switch` before, of the same qualifier; an
    /// alt's index is checked in its case alone.
    pub(super) fn pick(&mut self, choice: &Expr, alts: &[Place], qualifier: &str) -> R<(CTy, String)> {
        let c = self.expr(choice)?;
        let (mut ty, mut cases) = (None, Vec::new());
        for a in alts {
            let (t, s) = match a {
                Place::Pick { choice, alts } => self.pick(choice, alts, qualifier)?,
                a => self.place(a)?,
            };
            ty = Some(t);
            cases.push(s);
        }
        let ty = ty.ok_or_else(|| internal("a `Pick` of no alt"))?;
        let (tn, name) = (self.cx.names.name(ty), self.fresh("onsa_p", &|n| format!("onsa_p{n}"), &mut 0));
        self.line(&format!("{qualifier}{tn}* {name};"));
        self.open(&format!("switch ({c}) {{"));
        for (k, s) in cases.iter().enumerate() {
            match k + 1 == cases.len() {
                true => self.line(&format!("default: {name} = &{s};")),
                false => self.line(&format!("case {k}: {name} = &{s}; break;")),
            }
        }
        self.close("}");
        Ok((ty, format!("(*{name})")))
    }

    /// Field `index` of the variant `tag` of the C lvalue `base` of the enum `base_ty`.
    pub(super) fn payload_access(&self, base: &str, base_ty: CTy, tag: u32, index: u32) -> R<String> {
        let TyKind::Enum(id) = self.kind(base_ty) else { return Err(internal("payload of a non-enum")) };
        let vname = ident(&self.cx.variants(*id)[tag as usize].0);
        Ok(format!("{base}.u.v_{vname}.f{index}"))
    }

    /// `base[idx]`; checked by `onsa_idx` unless known in range (S-196).
    pub(super) fn index_access(
        &mut self,
        base: &str,
        base_ty: CTy,
        idx: &str,
        span: Span,
        bounds: Bounds,
    ) -> R<String> {
        let loc = self.loc(span);
        match (self.kind(base_ty), bounds) {
            (TyKind::Array(..), Bounds::Known) => Ok(format!("{base}.a[{idx}]")),
            (TyKind::Span(_), Bounds::Known) => Ok(format!("{base}.ptr[{idx}]")),
            (TyKind::Array(_, n), Bounds::Checked) => Ok(format!("{base}.a[onsa_idx({idx}, UINT32_C({n}), {loc})]")),
            (TyKind::Span(_), Bounds::Checked) => Ok(format!("{base}.ptr[onsa_idx({idx}, {base}.len, {loc})]")),
            (TyKind::Buf(_), _) => Err(unsupported(span, Feature::Buf, &[])),
            _ => Err(internal("index of a non-sequence")),
        }
    }
}
