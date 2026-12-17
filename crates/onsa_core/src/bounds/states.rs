//! The lengths the fields of the states of the flows are below, inferred of
//! their writes (U4) in the stage's first pass ([`Written`], of its walk)
//! and recorded (`StateField::inferred`), which its later pass and the
//! verifier read: of a field of `U8`, `U16` or `U32` of a type of a state
//! (`FlowMeta::states`) of no `below` of the lowering, one more than the
//! greatest value written to it, the writes V-26 proves below it: an
//! assignment of a place that ends in the field, and the element of it of
//! a literal of the type. Every other value of the type is a copy of one,
//! the result of an `init` made field by field (`ResultBy::Fields`) or a
//! literal (no `Unset` of it, V-27), and a backend starts the result of an
//! `init` at 0 in all its fields (`design/04-core.md`): so is every value
//! of the field below it. A field of a write of no value counted
//! ([`Env::unbounded`]) has none, as V-26 rejects such a write of a field
//! of a length.

use std::collections::HashMap;

use super::{Env, Iv, int_max};
use crate::alias;
use crate::ir::*;

/// By (type, field) of a field inferred: the greatest of its type, and the
/// greatest value written to it, or none of a write not counted (from 0:
/// a field no write gives a value is 0).
pub(super) struct Written(HashMap<(TypeId, u32), (u64, Option<u64>)>);

impl Written {
    /// The fields of `m` to infer, their records cleared: the first pass
    /// reads the lowering's `below` alone (one round: a read of another
    /// field inferred is of every value of its type).
    pub(super) fn of(m: &mut Module) -> Written {
        let (Module { flows, tys, types, .. }, mut w) = (m, HashMap::new());
        let parts = Parts { tys, types };
        for (ty, fs) in flows.iter_mut().flat_map(|f| &mut f.states) {
            let Some(TypeDefKind::Struct { fields }) = types.get(ty.0 as usize).map(|d| &d.kind) else { continue };
            for (i, (f, (_, ft))) in (0..).zip(fs.iter_mut().zip(fields)) {
                f.inferred = None;
                if let Some(max) = int_max(parts, *ft).filter(|_| f.below.is_none()) {
                    w.insert((*ty, i), (max, Some(0)));
                }
            }
        }
        Written(w)
    }

    /// A write of the values `iv` to the field `i` of a value of `base`, of
    /// no value counted of none.
    pub(super) fn write(&mut self, parts: Parts<'_>, base: Result<CTy, NoPart>, i: u32, iv: Option<Iv>) {
        let Ok(&(TyKind::Struct(t) | TyKind::Ref(t))) = base.and_then(|b| parts.kind(b)) else { return };
        if let Some(w) = self.0.get_mut(&(t, i)) {
            w.1 = w.1.zip(iv).map(|(h, iv)| h.max(iv.hi));
        }
    }

    /// Each field inferred recorded in every state of `m` its type is of.
    pub(super) fn record(self, m: &mut Module) {
        let below = |&(max, hi): &(u64, Option<u64>)| hi.filter(|&h| h < max).and_then(|h| u32::try_from(h + 1).ok());
        for (ty, fs) in m.flows.iter_mut().flat_map(|f| &mut f.states) {
            for (i, f) in (0..).zip(fs.iter_mut()) {
                f.inferred = self.0.get(&(*ty, i)).and_then(below);
            }
        }
    }
}

/// A node that may write a field a value no interval bounds ([`Env::unbounded`]).
#[derive(Clone, Copy)]
pub enum Unbounded<'a> {
    /// An `inout` argument.
    Arg(&'a Expr),
    /// The local and the place of an `Alias` statement.
    Alias(LocalId, &'a Place),
}

impl Env<'_> {
    /// The fields `w` lets be written of any value, each given to `f` as
    /// the type of its base and its number: of an `inout` argument, each
    /// place it writes ([`alias::written`]) that is a field; of an alias
    /// written through, each alt of its place ([`Place::alts`]) that is a
    /// field. The one judgment of the inference ([`Written`]) and of V-26
    /// (D-15): the stage counts no write of such a field, and the verifier
    /// rejects one of a field below a length.
    pub fn unbounded(&self, locals: &[Local], w: Unbounded<'_>, f: &mut dyn FnMut(Result<CTy, NoPart>, u32)) {
        match w {
            Unbounded::Arg(x) => {
                _ = alias::written(&self.aliases, x, &mut |p| {
                    if let ExprKind::Field { base, index } = &p.kind {
                        f(Ok(base.ty), *index);
                    }
                })
            }
            Unbounded::Alias(l, p) => {
                if locals.get(l.0 as usize).is_some_and(|l| l.kind == LocalKind::Alias { write: true }) {
                    p.alts(&mut |a| {
                        if let Place::Field(b, i) = a {
                            f(self.parts.place(locals, b), *i);
                        }
                    });
                }
            }
        }
    }
}
