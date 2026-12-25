//! The local of the caller's slot of an `sret` function (§12.7, W8-05,
//! `FnDef::ret_local`): judged once of each function, after the normal
//! form, before `storage::hoisted`. The one choice of the NRVO: what the
//! copies counted (`lower::moves`), the C backend (`out`) and V-14 read;
//! and how the body makes it (`ResultBy`).

use crate::ir::*;
use crate::walk::{
    Child, ChildMut, Eval, Met, Part, PartMut, Role, Scope, block_children, block_children_mut, expr_children,
    expr_children_mut, place_children, place_children_mut, stmt_children, stmt_children_mut, walk_expr,
};

/// What [`returned`] finds in a body.
pub(crate) struct Returned<'a> {
    /// The tails of the values returned: of each `Return(Some(e))` and of
    /// the body's value, its tails (`owns::tails`); a panic gives none.
    pub tails: Vec<&'a Expr>,
    /// Of the locals asked about: a `Let` of one, a use of one by name (a
    /// read, the root of a place, a `Let`), and a `return` before a `Let`.
    pub let_: bool,
    pub named: bool,
    pub early: bool,
}

/// The values `body` returns, and the uses of local `l`: each node once.
pub(crate) fn returned(body: &Block, l: Option<LocalId>) -> Returned<'_> {
    found(body, &|x| Some(x) == l)
}

/// [`returned`] of the locals `l` holds of.
fn found<'a>(body: &'a Block, l: &dyn Fn(LocalId) -> bool) -> Returned<'a> {
    let mut r = Returned { tails: Vec::new(), let_: false, named: false, early: false };
    if let Some(v) = &body.value {
        tails(v, &mut r.tails);
    }
    block(body, l, &mut r);
    r
}

fn tails<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    crate::owns::tails(e, &mut |v| out.push(v));
}

fn block<'a>(b: &'a Block, l: &dyn Fn(LocalId) -> bool, r: &mut Returned<'a>) {
    block_children(b, Role::Read, &mut |p| match p {
        Part::Stmt(s) => {
            match &s.kind {
                StmtKind::Return(Some(e)) => {
                    r.early |= !r.let_;
                    tails(e, &mut r.tails)
                }
                StmtKind::Let(x, _) if l(*x) => (r.let_, r.named) = (true, true),
                _ => {}
            }
            stmt_children(s, &mut |c| child(c, l, r));
        }
        Part::Value(v, _) => child(Child::Expr(v, Eval::Always, Role::Read), l, r),
    });
}

fn child<'a>(c: Child<'a>, l: &dyn Fn(LocalId) -> bool, r: &mut Returned<'a>) {
    match c {
        Child::Expr(x, ..) => {
            r.named |= matches!(x.kind, ExprKind::Local(y) if l(y));
            expr_children(x, &mut |c| child(c, l, r));
        }
        Child::Block(b, ..) => block(b, l, r),
        Child::Place(p, role) => {
            r.named |= l(p.root());
            place_children(p, role, &mut |c| child(c, l, r));
        }
    }
}

/// The local the values `f` returns are built in (§12.7): a local every
/// tail is a whole read of (`Local`, `Move`; a `Dup` leaves it live), of
/// a value of its own, no parameter, of the type returned (NRVO); else
/// `None`, and the caller makes one the body does not name.
// S-1293 (§12.7): every `return` and every tail of the body's value is the
// same `let` or `var` binding, no parameter (a `return` not reached too).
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

/// What a tail of [`close`] is: a whole read of its local (W), a literal of
/// fields of it in their places (L; `agg`: of an aggregate element not of
/// its own field), or a new value (F).
#[derive(Clone, Copy, PartialEq)]
enum Tail {
    Whole,
    Lit { agg: bool },
    New,
}

/// M11-02 U3c (R-664): of an `sret` function whose body's one top `let n = p`
/// copies a parameter its result may be built where (`homes::reusable`), no
/// `return` before, the values it returns made `n`, so that [`nrvo`] names
/// `n` and `homes` reuses `p` (§12.7): of a new value `t`, `n = t`; of a
/// literal of fields of `n` in their places, its other elements written to
/// `n` in their order (a scalar to a `let` first, written last). Each tail
/// W, L or F, one W or L, not all W; of an `n` nothing writes
/// (`bounds::fixed`), no F and no aggregate element but its own fields.
/// Before the normal form, which orders what it adds as what a writer writes.
pub(crate) fn close(m: &mut Module) {
    for i in 0..m.fns.len() {
        let Some(n) = closed(m, &m.fns[i]) else { continue };
        let (f, tys) = (&mut m.fns[i], &m.tys);
        let Some(mut body) = f.body.take() else { continue };
        let mut end = |e: &mut Expr| ends(e, n, &mut f.locals, tys);
        if let Some(v) = body.value.as_deref_mut() {
            end(v);
        }
        returns_mut(ChildMut::Block(&mut body, Scope::Opens, Eval::Always), &mut end);
        f.body = Some(body);
    }
}

/// The local `n` of [`close`] of `f`, if it closes.
fn closed(m: &Module, f: &FnDef) -> Option<LocalId> {
    let body = f.body.as_ref().filter(|_| f.sret)?;
    let mut lets = body.stmts.iter().filter_map(|s| match &s.kind {
        StmtKind::Let(n, Expr { kind: ExprKind::Local(p), .. }) => {
            f.params.iter().any(|q| q.local == *p && super::homes::reusable(m, f, q)).then_some(*n)
        }
        _ => None,
    });
    let n = lets.next().filter(|_| lets.next().is_none())?;
    let local = &f.locals[n.0 as usize];
    let found = returned(body, Some(n));
    if local.kind != LocalKind::Value || local.ty != f.ret || found.early {
        return None;
    }
    let apart = |l: LocalId| {
        let local = f.locals.get(l.0 as usize);
        local.is_none_or(|x| matches!(x.kind, LocalKind::Alias { .. }) || m.facts(x.ty).views)
    };
    // Of `n` too: an aggregate bound to a place of it (`let d = n.k`; a payload is a copy, `moves`), which a
    // write of `n` before its last read makes a copy.
    let mut of_n = vec![false; f.locals.len()];
    of_n[n.0 as usize] = true;
    crate::walk::walk_decls(body, &mut |d| {
        if let Met::Decl(Stmt { kind: StmtKind::Let(x, e), .. }, _) = d
            && e.read_place().is_some_and(|p| m.tys.is_aggregate(e.ty) && of_n[p.root().0 as usize])
        {
            of_n[x.0 as usize] = true;
        }
    });
    let of_n = |l: LocalId| of_n.get(l.0 as usize) == Some(&true);
    let kinds: Vec<Tail> =
        found.tails.into_iter().map(|e| tail(e, n, &of_n, &apart, &m.tys, f.ret)).collect::<Option<_>>()?;
    let new = |t: &Tail| matches!(t, Tail::New | Tail::Lit { agg: true });
    let written = || !crate::bounds::fixed(body, &f.locals).0[n.0 as usize];
    let some = kinds.iter().any(|t| *t != Tail::New) && kinds.iter().any(|t| *t != Tail::Whole);
    (some && (!kinds.iter().any(new) || written())).then_some(n)
}

/// What tail `e` of [`closed`] is, if one: `of_n` holds of `n` and the locals
/// bound to a place of it, `apart` of the locals of an alias or of a view.
fn tail(
    e: &Expr,
    n: LocalId,
    of_n: &dyn Fn(LocalId) -> bool,
    apart: &dyn Fn(LocalId) -> bool,
    tys: &Types,
    ret: CTy,
) -> Option<Tail> {
    if whole(e) == Some(n) {
        return Some(Tail::Whole);
    }
    let Some(parts) = literal(e).filter(|p| p.iter().any(|&(k, x)| own(k, x, n))) else {
        let place = |a: &Arg| a.expr.as_place().is_some() && a.expr.ty == ret;
        let passes =
            matches!(&e.kind, ExprKind::Call { args, .. } | ExprKind::Prim { args, .. } if args.iter().any(place));
        let new = e.as_place().is_none() && !matches!(e.kind, ExprKind::Move(_) | ExprKind::Dup(_));
        return (new && !passes && !names(e, &|l| of_n(l) || apart(l))).then_some(Tail::New);
    };
    let mut agg = false;
    for (_, x) in parts.into_iter().filter(|&(k, x)| !own(k, x, n)) {
        let ok = if tys.is_aggregate(x.ty) {
            agg = true;
            !names(x, &|l| of_n(l) || apart(l))
        } else {
            let mut rooted = false;
            walk_expr(x, &mut |y| rooted |= crate::effects::rooted(y, tys));
            !(rooted || names(x, apart) || agg && names(x, of_n))
        };
        if !ok {
            return None;
        }
    }
    Some(Tail::Lit { agg })
}

/// Whether `e` names a local `l` holds of ([`Returned::named`]).
fn names(e: &Expr, l: &dyn Fn(LocalId) -> bool) -> bool {
    let mut r = Returned { tails: Vec::new(), let_: false, named: false, early: false };
    child(Child::Expr(e, Eval::Always, Role::Read), l, &mut r);
    r.named
}

/// The elements of a literal of a struct or a tuple, each with its field.
fn literal(e: &Expr) -> Option<Vec<(u32, &Expr)>> {
    match &e.kind {
        ExprKind::Struct { fields, .. } => Some(fields.iter().map(|(k, x)| (*k, x)).collect()),
        ExprKind::Tuple(xs) => Some((0..).zip(xs).collect()),
        _ => None,
    }
}

/// Element `x` of field `k` is a read of that field of `n`.
fn own(k: u32, x: &Expr, n: LocalId) -> bool {
    matches!(&x.kind, ExprKind::Field { base, index } if *index == k && whole(base) == Some(n))
}

/// Tail `e` of [`close`], or each of its tails (`owns::ends_mut`), made `n`:
/// in a block of the statements [`written`] gives, of a tail of a fork in its block.
fn ends(e: &mut Expr, n: LocalId, locals: &mut Vec<Local>, tys: &Types) {
    let mut made = |v: &mut Expr| {
        let mut out = Vec::new();
        written(std::mem::replace(v, Expr::new(v.ty, v.span, ExprKind::Local(n))), n, locals, tys, &mut out);
        out
    };
    if !crate::owns::forks(e) {
        if whole(e) != Some(n) {
            let stmts = made(e);
            *e = Expr::new(e.ty, e.span, ExprKind::Block(Block { stmts, value: Some(Box::new(e.clone())) }));
        }
        return;
    }
    let mut blocks = Vec::new();
    crate::owns::ends_mut(e, &mut blocks);
    for b in blocks {
        let at = b.stmts.len() - usize::from(b.value.is_none());
        if let Some(v) = crate::owns::tail_mut(b).filter(|v| whole(v) != Some(n)) {
            let stmts = made(v);
            b.stmts.splice(at..at, stmts);
        }
    }
}

/// The statements that write value `e` (L or F) to `n`, to `out`.
fn written(e: Expr, n: LocalId, locals: &mut Vec<Local>, tys: &Types, out: &mut Vec<Stmt>) {
    let parts: Vec<(u32, Expr)> = match e.kind {
        ExprKind::Struct { fields, .. } if fields.iter().any(|(k, x)| own(*k, x, n)) => fields,
        ExprKind::Tuple(xs) if (0..).zip(&xs).any(|(k, x)| own(k, x, n)) => (0..).zip(xs).collect(),
        kind => {
            return out
                .push(Stmt { span: e.span, kind: StmtKind::Assign(Place::Local(n), Expr::new(e.ty, e.span, kind)) });
        }
    };
    let mut last = Vec::new();
    for (k, x) in parts.into_iter().filter(|(k, x)| !own(*k, x, n)) {
        let (at, ty, span) = (Place::Field(Box::new(Place::Local(n)), k), x.ty, x.span);
        if tys.is_aggregate(ty) {
            out.push(Stmt { span, kind: StmtKind::Assign(at, x) });
            continue;
        }
        locals.push(Local::value("__t", ty));
        let t = LocalId(locals.len() as u32 - 1);
        out.push(Stmt { span, kind: StmtKind::Let(t, x) });
        last.push(Stmt { span, kind: StmtKind::Assign(at, Expr::new(ty, span, ExprKind::Local(t))) });
    }
    out.append(&mut last);
}

/// Each value of a `return` in `c`, to `f`.
fn returns_mut(c: ChildMut<'_>, f: &mut dyn FnMut(&mut Expr)) {
    match c {
        ChildMut::Expr(x, ..) => expr_children_mut(x, &mut |c| returns_mut(c, f)),
        ChildMut::Block(b, ..) => block_children_mut(b, Role::Read, &mut |p| match p {
            PartMut::Stmt(Stmt { kind: StmtKind::Return(Some(e)), .. }) => {
                f(e);
                returns_mut(ChildMut::Expr(e, Eval::Always, Role::Read), f)
            }
            PartMut::Stmt(s) => stmt_children_mut(s, &mut |c| returns_mut(c, f)),
            PartMut::Value(v, _) => returns_mut(ChildMut::Expr(v, Eval::Always, Role::Read), f),
        }),
        ChildMut::Place(p, role) => place_children_mut(p, role, &mut |c| returns_mut(c, f)),
    }
}
