//! The local of the caller's slot of an `sret` function (§12.7, W8-05,
//! `FnDef::ret_local`): judged once of each function, after the normal
//! form, before `storage::hoisted`. The one choice of the NRVO: what the
//! copies counted (`lower::moves`), the C backend (`out`) and V-14 read;
//! and how the body makes it (`ResultBy`).

use crate::ir::*;
use crate::owns::ends;
use crate::walk::{Child, Eval, Part, Role, block_children, expr_children, place_children, stmt_children};

/// What [`returned`] finds in a body.
pub(crate) struct Returned<'a> {
    /// The tails of the values returned: of each `Return(Some(e))` and of
    /// the body's value, `e` or, of a form, its tails (`owns::ends`); a
    /// panic gives none.
    pub tails: Vec<&'a Expr>,
    /// Of the local asked about: a `Let` of it, and a use of it by name
    /// (a read, the root of a place, a `Let`).
    pub let_: bool,
    pub named: bool,
}

/// The values `body` returns, and the uses of local `l`: each node once.
pub(crate) fn returned(body: &Block, l: Option<LocalId>) -> Returned<'_> {
    let mut r = Returned { tails: Vec::new(), let_: false, named: false };
    if let Some(v) = &body.value {
        tails(v, &mut r.tails);
    }
    block(body, l, &mut r);
    r
}

fn tails<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match &e.kind {
        ExprKind::Block(_) | ExprKind::IfExpr { .. } | ExprKind::Switch { .. } => {
            let mut blocks = Vec::new();
            ends(e, &mut blocks);
            out.extend(blocks.iter().filter_map(|b| b.value.as_deref()));
        }
        ExprKind::Panic { .. } => {}
        _ => out.push(e),
    }
}

fn block<'a>(b: &'a Block, l: Option<LocalId>, r: &mut Returned<'a>) {
    block_children(b, Role::Read, &mut |p| match p {
        Part::Stmt(s) => {
            match &s.kind {
                StmtKind::Return(Some(e)) => tails(e, &mut r.tails),
                StmtKind::Let(x, _) if Some(*x) == l => (r.let_, r.named) = (true, true),
                _ => {}
            }
            stmt_children(s, &mut |c| child(c, l, r));
        }
        Part::Value(v, _) => child(Child::Expr(v, Eval::Always, Role::Read), l, r),
    });
}

fn child<'a>(c: Child<'a>, l: Option<LocalId>, r: &mut Returned<'a>) {
    match c {
        Child::Expr(x, ..) => {
            r.named |= matches!(x.kind, ExprKind::Local(y) if Some(y) == l);
            expr_children(x, &mut |c| child(c, l, r));
        }
        Child::Block(b, ..) => block(b, l, r),
        Child::Place(p, role) => {
            r.named |= Some(p.root()) == l;
            place_children(p, role, &mut |c| child(c, l, r));
        }
    }
}

/// The local the values `f` returns are built in (§12.7): a local every
/// tail is a whole read of (`Local`, `Move`; a `Dup` leaves it live), of
/// a value of its own, no parameter, of the type returned (NRVO); else
/// `None`, and the caller makes one the body does not name.
// SPEC-GAP(S-1293): §12.7's "one local returned on every path" is read as
// every tail of every `return` and of the body's value, the same local.
pub(crate) fn nrvo(f: &FnDef) -> Option<LocalId> {
    let found = returned(f.body.as_ref()?, None);
    let b = whole(found.tails.first()?)?;
    let local = &f.locals[b.0 as usize];
    let own = local.kind == LocalKind::Value && local.ty == f.ret && f.params.iter().all(|p| p.local != b);
    (own && found.tails.iter().all(|e| whole(e) == Some(b))).then_some(b)
}

/// The local `e` reads whole (`Local`, `Move`); not of a `Dup`.
pub(crate) fn whole(e: &Expr) -> Option<LocalId> {
    match &e.kind {
        ExprKind::Local(l) | ExprKind::Move(Place::Local(l)) => Some(*l),
        _ => None,
    }
}

/// `FnDef::ret_local` of each function (`finish`): of the NRVO's local,
/// made by its `let`, or field by field when the body has none (V-14);
/// else a new local, not named.
pub(crate) fn place(m: &mut Module) {
    for f in m.fns.iter_mut().filter(|f| f.sret && f.body.is_some()) {
        f.ret_local = Some(match (nrvo(f), f.body.as_ref()) {
            (Some(local), Some(b)) if returned(b, Some(local)).let_ => ResultLocal { local, by: ResultBy::Let },
            (Some(local), _) => ResultLocal { local, by: ResultBy::Fields },
            (None, _) => {
                f.locals.push(Local::value("__ret", f.ret));
                ResultLocal { local: LocalId(f.locals.len() as u32 - 1), by: ResultBy::Unnamed }
            }
        });
    }
}
