//! Whether a `Let` owns the value it names (W8-04): of a type not Copy, a
//! value whose tails are reads of places is the bits of what the places
//! own, and the local that names it owns nothing (`LocalKind::Unowned`).
//! The one choice of the lowering and of the normalization, where they name
//! a value (D-15).

use crate::ir::{Block, CTy, Expr, ExprKind, LocalId, LocalKind, Stmt, StmtKind};

/// The kind of the local a `Let` of `e` names, `e` of a type Copy when
/// `copy`: a value of a type not Copy whose tails that give a value
/// ([`ends`]) are reads of places, some of them at least, is `Unowned`,
/// each of the other tails (`mkh(n)` of `if c { mkh(n) } else { h2 }`)
/// named first by a local of its own that `temp` makes in its arm, which
/// owns it (`{ let __owned = mkh(n); __owned }`); else `Value` (of a
/// value made, the `Let` owns it).
pub fn let_kind(e: &mut Expr, copy: bool, temp: &mut dyn FnMut(CTy) -> LocalId) -> LocalKind {
    if copy {
        return LocalKind::Value;
    }
    if e.as_place().is_some() {
        return LocalKind::Unowned;
    }
    let mut blocks = Vec::new();
    ends(e, &mut blocks);
    let read = |b: &Block| b.value.as_deref().is_some_and(|v| v.as_place().is_some());
    if !blocks.iter().any(|b| read(b)) {
        return LocalKind::Value;
    }
    for b in blocks.into_iter().filter(|b| !read(b)) {
        let Some(v) = b.value.take() else { continue };
        let (ty, span) = (v.ty, v.span);
        let l = temp(ty);
        b.stmts.push(Stmt { span, kind: StmtKind::Let(l, *v) });
        b.value = Some(Box::new(Expr::new(ty, span, ExprKind::Local(l))));
    }
    LocalKind::Unowned
}

/// The blocks whose values are the tails of `e`, of a block, an `if` and a
/// `switch`, each its value no other of those, nor a panic (no value).
fn ends<'e>(e: &'e mut Expr, out: &mut Vec<&'e mut Block>) {
    match &mut e.kind {
        ExprKind::Block(b) => end(b, out),
        ExprKind::IfExpr { then, else_, .. } => {
            end(then, out);
            end(else_, out);
        }
        ExprKind::Switch { arms, default, .. } => {
            arms.iter_mut().map(|a| &mut a.1).chain(default).for_each(|b| end(b, out));
        }
        _ => {}
    }
}

/// Of [`ends`], block `b`.
fn end<'e>(b: &'e mut Block, out: &mut Vec<&'e mut Block>) {
    match b.value.as_deref().map(|v| (forks(v), matches!(v.kind, ExprKind::Panic { .. }))) {
        Some((true, _)) => {
            if let Some(v) = b.value.as_deref_mut() {
                ends(v, out)
            }
        }
        Some((false, false)) => out.push(b),
        _ => {}
    }
}

/// Whether `e` gives the value of one of its blocks.
fn forks(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Block(_) | ExprKind::IfExpr { .. } | ExprKind::Switch { .. })
}
