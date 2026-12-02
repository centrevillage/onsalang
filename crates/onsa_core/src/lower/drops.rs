//! The `Drop`s the lowering places of the drop points of a body (W8-04 U4,
//! R-32, §12.2): of an owned local at the end of its scope (`End`) and at
//! an exit (`Exit`). Core reads sema's record by what it is found by, the
//! binding or the exit, and reads no position again (D-15). The other kinds
//! are not placed yet (`Temp` and `Value` U4-2 and U4-3; `Overwrite`,
//! `IterRest`, `Discard` and `Unplaced` U5; `Rest` and `TempRest` U8).

use std::collections::HashMap;

use onsa_diag::Span;
use onsa_sema::body::{BodyInfo, Dropped};

use super::body::FnCx;
use super::build::{local_expr, stmt};
use super::drop::drop_stmt;
use super::{Lowerer, R};
use crate::ir::*;

/// The drop points of a body Core places, by their keys, made once
/// ([`Drops::new`], O(the points)).
#[derive(Default)]
pub(crate) struct Drops {
    /// Of an owned local, its point at the end of its scope: its number in
    /// sema's order, whether surely, and where.
    ends: HashMap<u32, (usize, bool, Span)>,
    /// Of an exit (the span of a `return`, a `break`, a `continue`, a `?`),
    /// the owned locals it leaves, in sema's order, and whether surely.
    exits: HashMap<Span, Vec<(LocalId, bool)>>,
}

impl Drops {
    pub(crate) fn new(info: &BodyInfo) -> Drops {
        let mut d = Drops::default();
        for (n, p) in info.drops.iter().enumerate() {
            match p.what {
                Dropped::End(l) => {
                    d.ends.insert(l.0, (n, p.sure, p.at));
                }
                Dropped::Exit(l) => d.exits.entry(p.at).or_default().push((LocalId(l.0), p.sure)),
                _ => {}
            }
        }
        d
    }
}

/// The end of the scope of the bindings bound after the first `mark`
/// (`FnCx::bound`: of a block, an arm, an iteration of a `for`, the
/// parameters), which leave it: `b` with a `Drop` of each with an `End`
/// point at its end, after its value ([`settle`]).
// SPEC-GAP(S-1283): the bindings of one scope are dropped in the order of sema's points.
pub(crate) fn close(lw: &mut Lowerer, cx: &mut FnCx, mark: usize, b: Block) -> R<Block> {
    let bound = cx.bound.split_off(mark);
    let mut ends: Vec<_> = bound.iter().filter_map(|l| cx.drops.ends.get(&l.0).map(|&e| (e, *l))).collect();
    ends.sort_unstable_by_key(|e| e.0.0);
    let mut drops = Vec::new();
    for ((_, sure, at), l) in ends {
        drops.extend(drop_of(lw, cx, Place::Local(l), l, sure, at)?);
    }
    Ok(settle(lw, cx, b, drops))
}

/// The exit at `at` (a `return`, a `break`, a `continue`, the arm of a `?`
/// that leaves) of the value `v`: the `Drop` of each local it leaves, in
/// sema's order, pushed to `out` after `v` ([`settle`]), and the value to
/// leave with. In a guard, a binding of its arm bound once it passes is
/// dropped by its place (`FnCx::guard_paths`).
pub(crate) fn exit(lw: &mut Lowerer, cx: &mut FnCx, at: Span, v: Option<Expr>, out: &mut Vec<Stmt>) -> R<Option<Expr>> {
    let left = cx.drops.exits.get(&at).cloned().unwrap_or_default();
    let mut drops = Vec::new();
    for (l, sure) in left {
        let place = cx.guard_paths.get(&l.0).cloned().unwrap_or(Place::Local(l));
        drops.extend(drop_of(lw, cx, place, l, sure, at)?);
    }
    let b = settle(lw, cx, Block { stmts: Vec::new(), value: v.map(Box::new) }, drops);
    out.extend(b.stmts);
    Ok(b.value.map(|v| *v))
}

/// The `Drop` of `place`, of the local `l` or a part of its type, `sure`
/// or if live: none in the initializer of a `const` (decision 8: it has no
/// local of its own), nor of a local Core has none of (a placeholder's).
fn drop_of(lw: &mut Lowerer, cx: &FnCx, place: Place, l: LocalId, sure: bool, at: Span) -> R<Option<Stmt>> {
    let Some(ty) = cx.locals.get(l.0 as usize).map(|x| x.ty).filter(|_| !cx.constant) else { return Ok(None) };
    let when = if sure { DropWhen::Sure } else { DropWhen::IfLive };
    drop_stmt(lw, place, ty, when, at)
}

/// `b` with `drops` at its end, after its value is evaluated: before a
/// value no drop changes (a literal, a constant, a variant of no payload,
/// a whole read or `Move` of a local not dropped here, decision 5), else
/// after it is named (`let __v = v`, of `owns::let_kind`, the value `__v`
/// taken where it owns it).
pub(crate) fn settle(lw: &mut Lowerer, cx: &mut FnCx, mut b: Block, drops: Vec<Stmt>) -> Block {
    if drops.is_empty() {
        return b;
    }
    if let Some(mut v) = b.value.take_if(|v| !unchanged(v, &drops)).map(|v| *v) {
        let (ty, span, copy) = (v.ty, v.span, lw.m.copy(v.ty));
        let kind = crate::owns::let_kind(&mut v, copy, &mut |ty| cx.temp("__owned", ty));
        let t = cx.temp("__v", ty);
        cx.locals[t.0 as usize].kind = kind;
        b.stmts.push(stmt(span, StmtKind::Let(t, v)));
        let named = local_expr(cx, t, span);
        b.value = Some(Box::new(if kind == LocalKind::Value { crate::owns::taken(named, copy) } else { named }));
    }
    b.stmts.extend(drops);
    b
}

/// Whether no `Drop` of `drops` changes the value `v` ([`settle`]).
fn unchanged(v: &Expr, drops: &[Stmt]) -> bool {
    let dropped =
        |l: LocalId| drops.iter().any(|d| matches!(&d.kind, StmtKind::Drop { place, .. } if place.root() == l));
    match &v.kind {
        ExprKind::Lit(_) | ExprKind::Const(_) => true,
        ExprKind::Variant { fields, .. } => fields.is_empty(),
        _ => matches!(v.read_place(), Some(Place::Local(l)) if !dropped(l)),
    }
}
