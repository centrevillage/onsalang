//! Whether a `Let` owns the value it names (W8-04): of a type not Copy, a
//! value whose tails are reads of places is the bits of what the places
//! own, and the local that names it owns nothing (`LocalKind::Unowned`).
//! The one choice of the lowering and of the normalization, where they name
//! a value, and the tails V-11 reads of a `Let` of an `Unowned` (D-15);
//! and the `Move` of a value taken ([`taken`]). The values a value may
//! give, of an `Exits` too ([`tails`]).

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
    ends_mut(e, &mut blocks);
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

/// `e` where its value is taken (W8-04): of a place of a type not Copy
/// (`copy` false), a `Move` of it, which leaves the place gone; else `e`,
/// read. The one form of the lowering and of the normalization, where they
/// give a value of a local they made (a `__t`, the state of a flow's
/// `init`), which sema records no consumption of.
pub fn taken(e: Expr, copy: bool) -> Expr {
    match e.as_place() {
        Some(p) if !copy => Expr::new(e.ty, e.span, ExprKind::Move(p)),
        _ => e,
    }
}

/// V-11: the value `e` of a `Let` of an `Unowned` is what [`let_kind`]
/// makes: a place, or of tails ([`ends`]) that are all reads of places.
pub fn reads_places(e: &Expr) -> bool {
    let mut blocks = Vec::new();
    ends(e, &mut blocks);
    e.as_place().is_some() || !blocks.is_empty() && blocks.iter().all(|b| read(b))
}

/// The value of `b` is a read of a place.
fn read(b: &Block) -> bool {
    b.value.as_deref().is_some_and(|v| v.as_place().is_some())
}

/// The shared and the `&mut` versions of [`ends`], from one text (D-15).
macro_rules! tails {
    ($ends:ident, $end:ident, $iter:ident, $deref:ident $(, $m:tt)?) => {
        /// The blocks whose values are the tails of `e`, of a block, an `if`
        /// and a `switch`, each its value no other of those, nor a panic (no value).
        pub(crate) fn $ends<'e>(e: &'e $($m)? Expr, out: &mut Vec<&'e $($m)? Block>) {
            match &$($m)? e.kind {
                ExprKind::Block(b) => $end(b, out),
                ExprKind::IfExpr { then, else_, .. } => {
                    $end(then, out);
                    $end(else_, out);
                }
                ExprKind::Switch { arms, default, .. } => {
                    arms.$iter().map(|a| &$($m)? a.1).chain(default).for_each(|b| $end(b, out));
                }
                _ => {}
            }
        }

        /// Of the tails, block `b`.
        fn $end<'e>(b: &'e $($m)? Block, out: &mut Vec<&'e $($m)? Block>) {
            match b.value.as_deref().map(|v| (forks(v), matches!(v.kind, ExprKind::Panic { .. }))) {
                Some((true, _)) => {
                    if let Some(v) = b.value.$deref() {
                        $ends(v, out)
                    }
                }
                Some((false, false)) => out.push(b),
                _ => {}
            }
        }
    };
}

tails!(ends, end, iter, as_deref);
tails!(ends_mut, end_mut, iter_mut, as_deref_mut, mut);

/// The values `e` may give, each to `f`: of a block, an `if` and a
/// `switch`, of their tails ([`ends`]), of an `Exits`, of the values of its
/// `Leave`s (`walk::leaving`), each of those of its own; of a panic, none;
/// else `e`. The one reading of the copies counted (`lower::moves`), the
/// NRVO (`lower::result`) and what a value made in place reads
/// (`paths::built_reads`). An `Exits` is of no `Unowned` ([`let_kind`]): a
/// `Leave` takes its value (V-11's R13).
pub(crate) fn tails<'e>(e: &'e Expr, f: &mut dyn FnMut(&'e Expr)) {
    match &e.kind {
        ExprKind::Exits { arms } => crate::walk::leaving(arms, &mut |b| {
            crate::walk::left(b).into_iter().for_each(|v| tails(v, f));
        }),
        ExprKind::Panic { .. } => {}
        _ if forks(e) => {
            let mut blocks = Vec::new();
            ends(e, &mut blocks);
            blocks.iter().filter_map(|b| b.value.as_deref()).for_each(|v| tails(v, f));
        }
        _ => f(e),
    }
}

/// Whether `e` gives the value of one of its blocks.
pub(crate) fn forks(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Block(_) | ExprKind::IfExpr { .. } | ExprKind::Switch { .. })
}
