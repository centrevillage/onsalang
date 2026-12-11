//! The lengths the fields of the states of the flows are below, inferred of
//! their writes ([`inferred`], U4): of a field of `U8`, `U16` or `U32` of a
//! type of a state (`FlowMeta::states`) of no `below` of the lowering, one
//! more than the greatest value written to it, the writes V-26 proves below
//! it: an assignment of a place that ends in the field, and the element of
//! it of a literal of the type. Every other value of the type is a copy of
//! one, the result of an `init` made field by field (`ResultBy::Fields`) or
//! a literal (no `Unset` of it, V-27), and a backend starts the result of
//! an `init` at 0 in all its fields (`design/04-core.md`): so is every value
//! of the field below it. A field of a write not counted has none: given
//! `inout` (V-26 rejects it), named by an alias written through (V-26 does
//! not see a write through it) or by an alt of a `Pick`.

use std::collections::{HashMap, HashSet};

use super::tables::{Below, Tables};
use super::{Env, Var, int_max};
use crate::ir::*;
use crate::walk::{
    Child, Of, Part, Role, block_children, expr_children, place_children, stmt_children, written_places,
};

/// By (type, field) of a field inferred: the greatest of its type, and the
/// greatest value written to it, or none of a write not counted (from 0:
/// a field no write gives a value is 0).
type Written = HashMap<(TypeId, u32), (u64, Option<u64>)>;

/// The fields inferred of `m` of the tables `t` of the lowering's `below`
/// alone (one round: a read of another field inferred is of every value of
/// its type) and of the rules alone (`Tables::facts`, false), so that the
/// stage's passes and the verifier, of a Core whose writes are of the same
/// values or fewer, infer the same or below (monotone). Of the functions
/// only that have a local or a result of a type that holds a state.
pub(super) fn inferred(m: &Module, t: &Tables) -> Below {
    let parts = Parts { tys: &m.tys, types: &m.types };
    let mut written = Written::new();
    for (ty, fs) in m.flows.iter().flat_map(|f| &f.states) {
        let Some(TypeDefKind::Struct { fields }) = m.types.get(ty.0 as usize).map(|d| &d.kind) else { continue };
        for (i, (f, (_, ft))) in (0..).zip(fs.iter().zip(fields)) {
            if let Some(max) = int_max(parts, *ft).filter(|_| f.below.is_none()) {
                written.insert((*ty, i), (max, Some(0)));
            }
        }
    }
    let states: HashSet<TypeId> = written.keys().map(|k| k.0).collect();
    let (mut seen, bare) = (HashMap::new(), Env::new(parts, t, None, None));
    for (i, f) in m.fns.iter().enumerate().filter(|_| !states.is_empty()) {
        let Some(b) = &f.body else { continue };
        if f.locals.iter().map(|l| l.ty).chain([f.ret]).any(|t| holds(parts, &states, t, &mut seen)) {
            let mut w = Writes { env: None, bare: &bare, locals: &f.locals, written: &mut written, more: false };
            w.block(b);
            if w.more {
                w.env = Some(Env::new(parts, t, Some((FnId(i as u32), f)), None));
                w.block(b);
            }
        }
    }
    let below = |(max, hi): (u64, Option<u64>)| hi.filter(|&h| h < max).and_then(|h| u32::try_from(h + 1).ok());
    written.into_iter().filter_map(|(k, w)| Some((k, below(w)?))).collect()
}

/// Whether a value of `t` holds one of a type of `states`, judged once of a
/// type (`seen`; of a cycle through a `Buf`, of user types: no other type
/// than a state's holds one).
fn holds(parts: Parts<'_>, states: &HashSet<TypeId>, t: CTy, seen: &mut HashMap<CTy, bool>) -> bool {
    if let Some(&h) = seen.get(&t) {
        return h;
    }
    let state = matches!(parts.kind(t), Ok(TyKind::Struct(id)) if states.contains(id));
    seen.insert(t, state);
    let inner: Vec<CTy> = match parts.kind(t) {
        _ if state => return true,
        Ok(TyKind::Struct(id) | TyKind::Enum(id)) => match parts.types.get(id.0 as usize).map(|d| &d.kind) {
            Some(TypeDefKind::Struct { fields }) => fields.iter().map(|f| f.1).collect(),
            Some(TypeDefKind::Enum { variants }) => variants.iter().flat_map(|v| v.1.iter().copied()).collect(),
            Some(TypeDefKind::Opaque) | None => Vec::new(),
        },
        Ok(k) => k.parts().collect(),
        Err(_) => Vec::new(),
    };
    let h = inner.into_iter().any(|t| holds(parts, states, t, seen));
    seen.insert(t, h);
    h
}

/// The walk of [`inferred`] on a function. Of the rules alone, of no facts,
/// what the stage's walk (`Mark`) tells its [`Env`] but the locals and the
/// variables of the loops changes nothing: it tells those only. With no
/// `Env` (`env`), it counts the writes of a literal or a constant alone
/// (of `bare`), and finds whether one of another value is (`more`).
struct Writes<'a, 'm> {
    env: Option<Env<'m>>,
    bare: &'a Env<'m>,
    locals: &'m [Local],
    written: &'a mut Written,
    more: bool,
}

impl Writes<'_, '_> {
    fn block(&mut self, b: &Block) {
        block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => self.stmt(s),
            Part::Value(v, _) => self.expr(v),
        });
    }

    fn stmt(&mut self, s: &Stmt) {
        let var = self.env.as_ref().and_then(|env| env.variable(Of::Stmt(s)));
        stmt_children(s, &mut |c| self.child(var, c));
        match &s.kind {
            StmtKind::Assign(Place::Field(b, i), e) => self.write(self.bare.parts.place(self.locals, b), *i, Some(e)),
            StmtKind::Alias(l, p)
                if self.locals.get(l.0 as usize).is_some_and(|l| l.kind == LocalKind::Alias { write: true }) =>
            {
                self.named(p)
            }
            _ => {}
        }
        if let Some(env) = &mut self.env {
            env.define(s);
        }
    }

    /// A child: the body of a `for` or of a `Build`, its only block, has the variable `var`.
    fn child(&mut self, var: Option<Var>, c: Child<'_>) {
        match c {
            Child::Expr(x, _, role) => {
                if role == Role::Inout {
                    let mut given = Vec::new();
                    written_places(x, &mut |p| {
                        if let ExprKind::Field { base, index } = &p.kind {
                            given.push((base.ty, *index));
                        }
                    });
                    given.into_iter().for_each(|(b, i)| self.write(Ok(b), i, None));
                }
                self.expr(x);
            }
            Child::Block(b, ..) => {
                let saved = self.env.as_mut().zip(var).and_then(|(env, v)| env.enter(v));
                self.block(b);
                if let Some(env) = &mut self.env {
                    env.leave(saved);
                }
            }
            Child::Place(p, role) => {
                if let Place::Pick { alts, .. } = p {
                    alts.iter().for_each(|a| self.named(a));
                }
                place_children(p, role, &mut |c| self.child(None, c));
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        let var = self.env.as_ref().and_then(|env| env.variable(Of::Expr(e)));
        expr_children(e, &mut |c| self.child(var, c));
        if let ExprKind::Struct { fields, .. } = &e.kind {
            fields.iter().for_each(|(k, v)| self.write(Ok(e.ty), *k, Some(v)));
        }
    }

    /// The place `p` named by an alias written through or by an alt of a `Pick`: of a field, a write not counted.
    fn named(&mut self, p: &Place) {
        if let Place::Field(b, i) = p {
            self.write(self.bare.parts.place(self.locals, b), *i, None);
        }
    }

    /// A write of `v` to the field `i` of a value of `base`, or of a value not counted (`None`).
    fn write(&mut self, base: Result<CTy, NoPart>, i: u32, v: Option<&Expr>) {
        let Ok(&TyKind::Struct(t)) = base.and_then(|b| self.bare.parts.kind(b)) else { return };
        let Some(w) = self.written.get_mut(&(t, i)).filter(|w| w.1.is_some()) else { return };
        let iv = match (&self.env, v) {
            (Some(env), Some(v)) => env.interval(v),
            (None, Some(v)) if matches!(v.kind, ExprKind::Lit(_) | ExprKind::Const(_)) => self.bare.interval(v),
            (None, Some(_)) => return self.more = true,
            (_, None) => None,
        };
        w.1 = w.1.zip(iv).map(|(h, iv)| h.max(iv.hi));
    }
}
