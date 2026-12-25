//! V-32: the forms of the function values (W8-09). A function as a value
//! (`FnRef`), an anonymous one with its captures (`Closure`), a function
//! pointer as a closure (`AsClosure`), the signature of a value called, and
//! where a `Closure` type may be: of the tables once ([`table`]), of a node
//! O(its parameters), of a local where it is defined or written.

use super::{R, Rule, V, VerifyError};
use crate::ir::*;

/// Of the tables of `m`, once: no part of an aggregate, a `Span` or a `Buf`
/// (an element, a field) is of a `Closure` type, no function and no
/// signature returns one or takes one `move` or `inout`, no `const` is one
/// (a `GenericArg` is in no Core: of a type of one, these parts), and the
/// last `env` parameters of a function are borrowed.
pub(super) fn table(m: &Module) -> R<()> {
    let clo = |t: CTy| matches!(m.tys.kind(t), TyKind::Closure(_));
    let taken = |(mode, t): (Mode, CTy)| mode != Mode::Borrow && clo(t);
    let fail =
        |name: &str, span, message: String| Err(VerifyError { rule: Rule::V32, fn_name: name.into(), span, message });
    for (i, k) in m.tys.kinds().iter().enumerate() {
        let bad = match k {
            TyKind::Array(e, _) | TyKind::Span(e) | TyKind::Buf(e) => clo(*e),
            TyKind::Tuple(ts) => ts.iter().any(|&t| clo(t)),
            TyKind::FnPtr(s) | TyKind::Closure(s) => clo(s.ret) || s.params.iter().any(|&p| taken(p)),
            _ => false,
        };
        if bad {
            return fail("the type table", None, format!("ty {i} has a part of a `Closure` type"));
        }
    }
    for d in &m.types {
        let fields: Vec<CTy> = match &d.kind {
            TypeDefKind::Struct { fields } | TypeDefKind::Event { inputs: fields } => {
                fields.iter().map(|f| f.1).collect()
            }
            TypeDefKind::Enum { variants } => variants.iter().flat_map(|v| v.1.iter().copied()).collect(),
            TypeDefKind::Opaque => Vec::new(),
        };
        if fields.into_iter().any(clo) {
            return fail(&d.name, None, "a field of a `Closure` type".into());
        }
    }
    if let Some(c) = m.consts.iter().find(|c| clo(c.ty)) {
        return fail(&c.name, Some(c.span), "a `const` of a `Closure` type".into());
    }
    for f in &m.fns {
        let env = f.env_split().map(|(_, env)| env);
        let bad = if clo(f.ret) {
            "it returns a `Closure`"
        } else if f.params.iter().any(|p| taken((p.mode, p.ty))) {
            "a parameter of a `Closure` type taken `move` or `inout`"
        } else if env.is_none_or(|ps| ps.iter().any(|p| p.mode != Mode::Borrow)) {
            "of an environment of parameters not all borrowed"
        } else {
            continue;
        };
        return fail(&f.name, Some(f.span), format!("`{}`: {bad}", f.name));
    }
    Ok(())
}

impl<'a> V<'a> {
    /// `FnRef(g)`, of the type `ty`: of an `FnPtr` of the signature of `g`,
    /// a function of no environment.
    pub(super) fn fn_ref(&self, g: FnId, ty: CTy) -> R<()> {
        let f = self.callee(g)?;
        let TyKind::FnPtr(s) = self.kind(ty)? else {
            return Err(self.err(Rule::V32, format!("the value of `{}` not of a function pointer type", f.name)));
        };
        if f.env != 0 {
            return Err(self.err(Rule::V32, format!("the value of `{}`, of an environment, as a pointer", f.name)));
        }
        self.signature(f, &f.params, s)
    }

    /// `Closure { fn_: g, caps }`, of the type `ty`: of a `Closure` of the
    /// signature of `g` but its environment, which `caps` gives, one each
    /// of its last `env` parameters (borrowed, `table`), of its type; a
    /// capture by address is of a place whose storage lives as long as the
    /// function ([`V::captured`]).
    pub(super) fn closure(&self, g: FnId, caps: &[Expr], ty: CTy) -> R<()> {
        let f = self.callee(g)?;
        let TyKind::Closure(s) = self.kind(ty)? else {
            return Err(self.err(Rule::V32, format!("a closure of `{}` not of a `Closure` type", f.name)));
        };
        let env = f.env as usize;
        if env == 0 || caps.len() != env {
            let n = caps.len();
            return Err(
                self.err(Rule::V32, format!("a closure of `{}` of {n} capture(s), of an environment of {env}", f.name))
            );
        }
        let Some((own, params)) = f.env_split() else {
            return Err(self.err(Rule::V32, format!("`{}` of an environment of more than its parameters", f.name)));
        };
        for (c, p) in caps.iter().zip(params) {
            if c.ty != p.ty {
                return Err(self.err(Rule::V32, format!("a capture of `{}` not of the type of its parameter", f.name)));
            }
            if Mode::Borrow.by_address(&self.m.tys, c.ty) {
                self.captured(c)?;
            }
        }
        self.signature(f, own, s)
    }

    /// A capture by address: a chain on a local (V-31) whose root (of an
    /// alias, the place it names) is a parameter, the local of the result,
    /// a local of a `let` at the function's level (of no scope a backend
    /// opens, `walk::Scope::Opens`, as `lower::storage` counts) or one
    /// `hoisted` (H4).
    fn captured(&self, c: &Expr) -> R<()> {
        let root = c.place_root().map(|l| crate::alias::resolve(self.aliases, &Place::Local(l)).root());
        let lives = root.zip(self.f).is_some_and(|(r, f)| {
            f.params.iter().any(|p| p.local == r)
                || f.result_local() == Some(r)
                || self.lets.get(r.0 as usize) == Some(&Some(0))
                || f.hoisted.binary_search(&r).is_ok()
        });
        match lives {
            true => Ok(()),
            false => Err(self.err(Rule::V32, "a capture by address of no place stored as long as the function")),
        }
    }

    /// `AsClosure(x)`, of the type `ty`: `x` of an `FnPtr`, `ty` the
    /// `Closure` of the same signature (no way back).
    pub(super) fn as_closure(&self, x: &Expr, ty: CTy) -> R<()> {
        match (self.kind(x.ty)?, self.kind(ty)?) {
            (TyKind::FnPtr(a), TyKind::Closure(b)) if a == b => Ok(()),
            _ => Err(self.err(Rule::V32, "a value as a closure not from a pointer to the closure of its signature")),
        }
    }

    /// That the signature of `f` of its parameters `own` (but those of its
    /// environment, [`FnDef::env_split`]) is `s`.
    fn signature(&self, f: &FnDef, own: &[Param], s: &FnSig) -> R<()> {
        let params = own.len() == s.params.len()
            && own.iter().zip(&s.params).all(|(p, &(m, t))| (p.mode, p.ty) == (self.m.passes(m, t), t));
        match params && f.ret == s.ret {
            true => Ok(()),
            false => Err(self.err(Rule::V32, format!("the signature of `{}` is not the one of its value", f.name))),
        }
    }

    /// The signature of the type of a value called (V-01).
    pub(super) fn called(&self, x: &Expr) -> R<&'a FnSig> {
        match self.kind(x.ty)? {
            TyKind::FnPtr(s) | TyKind::Closure(s) => Ok(s),
            _ => Err(self.err(Rule::V01, "a call of a value not of a function type")),
        }
    }

    /// A local of a `Closure` type is not `how` (defined again, written,
    /// named by an alias): one `let` gives it its one value.
    pub(super) fn closure_local(&self, l: LocalId, how: &str) -> R<()> {
        match self.kind(self.local_ty(l)?)? {
            TyKind::Closure(_) => Err(self.err(Rule::V32, format!("the local {} of a `Closure` type {how}", l.0))),
            _ => Ok(()),
        }
    }
}
