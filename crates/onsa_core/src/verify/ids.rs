//! The ids of a module the verifier reads (V-20). The tables of the module
//! are checked once, before any item ([`table`]); in an item, every look-up
//! of the verifier goes through the methods here, which give an id out of
//! range back as an error, never a panic.

use super::{R, Rule, V, VerifyError};
use crate::ir::*;

/// The tables of `m`, each entry once and with no recursion: every id in
/// them is in range, a part of a type is before it in the table (a walk
/// of a type ends), a struct or an enum type is of a definition of its
/// kind, and the facts cover the table. Past it, the types the items name
/// through the tables are in range.
pub(super) fn table(m: &Module) -> R<()> {
    let n = m.tys.kinds().len();
    let fail = |name: &str, span, message| Err(VerifyError { rule: Rule::V20, fn_name: name.into(), span, message });
    let def = |id: TypeId| m.types.get(id.0 as usize).map(|d| &d.kind);
    for (i, k) in m.tys.kinds().iter().enumerate() {
        if let Some(t) = k.parts().find(|t| t.index() >= i) {
            return fail("the type table", None, format!("ty {i} has the part {} not before it", t.index()));
        }
        let of_its_kind = match *k {
            TyKind::Struct(id) => matches!(def(id), Some(TypeDefKind::Struct { .. } | TypeDefKind::Event { .. } | TypeDefKind::Opaque)),
            // Only a split state has both the handle and its bulk record.
            TyKind::Ref(id) => matches!(def(id), Some(TypeDefKind::Struct { .. })) && m.flows.iter().any(|fl| {
                fl.states.iter().any(|(t, _)| *t == id) && fl.states.iter().any(|(t, _)| {
                    matches!(def(*t), Some(TypeDefKind::Struct { fields }) if fields.first().is_some_and(|f| f.1.index() == i))
                })
            }),
            TyKind::Enum(id) => matches!(def(id), Some(TypeDefKind::Enum { .. })),
            _ => true,
        };
        if !of_its_kind {
            return fail("the type table", None, format!("ty {i} is of no definition of its kind"));
        }
    }
    for d in &m.types {
        let tys: Box<dyn Iterator<Item = CTy>> = match &d.kind {
            TypeDefKind::Struct { fields } | TypeDefKind::Event { inputs: fields } => {
                Box::new(fields.iter().map(|f| f.1))
            }
            TypeDefKind::Enum { variants } => Box::new(variants.iter().flat_map(|v| v.1.iter().copied())),
            TypeDefKind::Opaque => Box::new(std::iter::empty()),
        };
        if let Some(e) = out(n, tys) {
            return fail(&d.name, None, e);
        }
    }
    for c in &m.consts {
        if let Some(e) = out(n, [c.ty]) {
            return fail(&c.name, Some(c.span), e);
        }
    }
    for (&(math, k), &id) in &m.soft {
        let Some(f) = m.fns.get(id.0 as usize) else {
            return fail("soft bindings", None, format!("{math:?} for {k:?}: function {} out of range", id.0));
        };
        let t = Types::float(k);
        if math.is_exact()
            || f.body.is_none()
            || f.env != 0
            || f.ret != t
            || f.params.len() != math.arity()
            || f.params.iter().any(|p| p.ty != t || p.mode != Mode::Borrow)
        {
            return Err(VerifyError {
                rule: Rule::V02,
                fn_name: f.name.clone(),
                span: Some(f.span),
                message: format!("invalid soft binding of {math:?} for {k:?}"),
            });
        }
    }
    for f in &m.fns {
        let tys = f.params.iter().map(|p| p.ty).chain(f.locals.iter().map(|l| l.ty)).chain([f.ret]);
        let local = |l: LocalId| l.0 as usize >= f.locals.len();
        let params = f.params.iter().any(|p| local(p.local)).then(|| "parameter local out of range".to_string());
        let hoisted = f.hoisted.iter().find(|&&h| local(h)).map(|h| format!("hoisted local {} out of range", h.0));
        for h in &f.homes {
            if local(h.local) || local(h.at.root()) {
                return fail(&f.name, Some(f.span), "home local out of range".into());
            }
            if f.body.is_none() {
                return Err(VerifyError {
                    rule: Rule::V38,
                    fn_name: f.name.clone(),
                    span: Some(f.span),
                    message: "home without body".into(),
                });
            }
        }
        let ret = f.result_local().filter(|&r| local(r)).map(|r| format!("result local {} out of range", r.0));
        if let Some(e) = out(n, tys).or(params).or(hoisted).or(ret) {
            return fail(&f.name, Some(f.span), e);
        }
    }
    let fn_out = |f: FnId| (f.0 as usize >= m.fns.len()).then(|| format!("fn {} out of range", f.0));
    for fl in &m.flows {
        let (fns, ins) = (&fl.fns, fl.params.iter().map(|p| p.1).chain(fl.sig_inputs.iter().map(|p| p.1)));
        let defs = [fns.state, fns.out].into_iter().chain(fns.config).chain(fns.params).find(|&id| def(id).is_none());
        let defs = defs.map(|id| format!("type {} out of range", id.0));
        let tys = out(n, ins.chain(fl.init.iter().map(|i| i.1)).chain(fl.outputs.iter().map(|o| o.1)));
        let constants = fl
            .params
            .iter()
            .filter_map(|p| match &p.2 {
                Some(crate::params::ParamInputMeta::Param(meta)) => Some(meta),
                _ => None,
            })
            .flat_map(|p| &p.numbers)
            .find(|(_, c)| c.0 as usize >= m.consts.len())
            .map(|(_, c)| format!("constant {} out of range", c.0));
        if let Some(e) = fns.generated().find_map(fn_out).or(defs).or(tys).or(constants) {
            return fail(&fl.name, Some(fl.name_span), e);
        }
    }
    for mv in &m.moves {
        if let Some(e) = fn_out(mv.fn_).or_else(|| out(n, [mv.ty])) {
            return fail("the copies", Some(mv.span), format!("a copy of {e}"));
        }
    }
    for &(f, span, l) in m.copy_why.keys() {
        if let Some(e) = fn_out(f).or_else(|| {
            (l.0 as usize >= m.fns[f.0 as usize].locals.len()).then(|| format!("local {} out of range", l.0))
        }) {
            return fail("the copies", Some(span), format!("a reason of {e}"));
        }
    }
    for &(caller, callee, _) in &m.move_calls {
        if let Some(e) = fn_out(caller).or_else(|| fn_out(callee)) {
            return fail("the copies", None, format!("a call with {e}"));
        }
    }
    if !m.has_all_facts() {
        return fail("the facts", None, "the facts do not cover the type table".into());
    }
    Ok(())
}

/// V-33: in the table of the types, of the functions and of the constants,
/// each name is of one entry. Lowering makes the names one to one (a type
/// in a name is of a prefix code, `crate::mangle`); this is its net, as a
/// backend names an item by its name.
pub(super) fn names(m: &Module) -> R<()> {
    let tables: [(&str, Vec<&str>); 3] = [
        ("type", m.types.iter().map(|d| d.name.as_str()).collect()),
        ("function", m.fns.iter().map(|f| f.name.as_str()).collect()),
        ("constant", m.consts.iter().map(|c| c.name.as_str()).collect()),
    ];
    for (what, names) in tables {
        let mut seen = std::collections::HashSet::with_capacity(names.len());
        if let Some(name) = names.into_iter().find(|&n| !seen.insert(n)) {
            let message = format!("two of the {what}s are named `{name}`");
            return Err(VerifyError { rule: Rule::V33, fn_name: name.into(), span: None, message });
        }
    }
    Ok(())
}

/// The first of `tys` out of a table of `n` types.
fn out(n: usize, tys: impl IntoIterator<Item = CTy>) -> Option<String> {
    tys.into_iter().find(|t| t.index() >= n).map(|t| format!("ty {} out of range", t.index()))
}

impl<'a> V<'a> {
    pub(super) fn local_ty(&self, l: LocalId) -> R<CTy> {
        let f = self.f.ok_or_else(|| self.err(Rule::V20, "local used outside a function"))?;
        f.locals.get(l.0 as usize).map(|x| x.ty).ok_or_else(|| self.err(Rule::V20, "local out of range"))
    }

    pub(super) fn kind(&self, t: CTy) -> R<&'a TyKind> {
        self.of(self.parts().kind(t))
    }

    pub(super) fn parts(&self) -> Parts<'a> {
        Parts { tys: &self.m.tys, types: &self.m.types }
    }

    /// A part [`Parts`] finds, else the error: an id out of its table, a part past the end are V-20.
    pub(super) fn of<T>(&self, part: Result<T, NoPart>) -> R<T> {
        let name = |t| crate::dump::type_name(self.m, t);
        part.map_err(|e| match e {
            NoPart::Ty(t) => self.err(Rule::V20, format!("ty {} out of range", t.index())),
            NoPart::Type(id) => self.err(Rule::V20, format!("type {} out of range", id.0)),
            NoPart::Local => self.err(Rule::V20, "local out of range"),
            NoPart::Field => self.err(Rule::V20, "field index out of range"),
            NoPart::TupleField => self.err(Rule::V20, "tuple index out of range"),
            NoPart::Opaque => self.err(Rule::V20, "field access on an opaque type"),
            NoPart::EnumField => self.err(Rule::V01, "field access on an enum"),
            NoPart::NoFields(t) => self.err(Rule::V01, format!("field access on `{}`", name(t))),
            NoPart::NoElems(t) => self.err(Rule::V01, format!("index on `{}`", name(t))),
        })
    }

    /// The table of the types, to ask of `t`, which is in it.
    pub(super) fn tys_of(&self, t: CTy) -> R<&'a Types> {
        self.kind(t).map(|_| &self.m.tys)
    }

    pub(super) fn ty(&self, id: TypeId) -> R<&'a TypeDef> {
        self.m.types.get(id.0 as usize).ok_or_else(|| self.err(Rule::V20, format!("type {} out of range", id.0)))
    }

    /// The variants of the enum type `Enum(id)`, which [`table`] made an enum.
    pub(super) fn variants(&self, id: TypeId) -> R<&'a [(String, Vec<CTy>)]> {
        match &self.ty(id)?.kind {
            TypeDefKind::Enum { variants } => Ok(variants),
            _ => Err(self.err(Rule::V20, format!("an enum type of the type {}, not an enum", id.0))),
        }
    }

    pub(super) fn const_(&self, c: ConstId) -> R<&'a ConstDef> {
        self.m.consts.get(c.0 as usize).ok_or_else(|| self.err(Rule::V20, format!("const {} out of range", c.0)))
    }

    pub(super) fn callee(&self, f: FnId) -> R<&'a FnDef> {
        self.m.fns.get(f.0 as usize).ok_or_else(|| self.err(Rule::V20, "call to an unknown fn"))
    }
}
