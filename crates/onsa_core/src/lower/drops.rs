//! The `Drop`s the lowering places of the drop points of a body (W8-04 U4,
//! R-32, §12.2): of an owned local at the end of its scope (`End`) and at
//! an exit (`Exit`), and of a value made that its consumer borrows or that
//! is read where it is made (`Temp`), which the lowering names and holds
//! till it ends. Core reads sema's record by what it is found by, the
//! binding, the exit or the expression, and reads no position again (D-15);
//! whether a temporary it named is left at an exit, and whether surely, it
//! knows of the Core it makes (decision 2, decision 1, 5). The other kinds
//! are not placed yet (`Value` U4-3; `Overwrite`, `IterRest`, `Discard` and
//! `Unplaced` U5; `Rest` and `TempRest` U8).

use std::collections::HashMap;

use onsa_diag::Span;
use onsa_sema::body::{BodyInfo, Dropped};
use onsa_syntax::ast::ExprId;

use super::body::FnCx;
use super::build::{after, local_expr, stmt};
use super::drop::drop_stmt;
use super::{Lowerer, R};
use crate::ir::*;
use crate::layout::DropKind;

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
    /// Of a value made with a `Temp` point, where it is dropped: its
    /// consumer, or itself when it is read where it is made.
    temps: HashMap<ExprId, Span>,
}

/// A temporary the lowering named ([`name`]), not dropped yet.
pub(crate) struct Held {
    local: LocalId,
    /// Its consumer, after which it is dropped (a call, an index, a path
    /// taken out); none: of a value read where it is made, the first
    /// expression around it of a value Copy and of no view (decision 4).
    at: Option<Span>,
    /// The depth and the number of the scope it is named in (`FnCx::scoped`).
    scope: (usize, u32),
    /// The value it holds.
    span: Span,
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
                Dropped::Temp(e) => {
                    d.temps.insert(e, p.at);
                }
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
/// sema's order, then of each temporary held (of the innermost loop's body,
/// `FnCx::loops`, when it leaves a loop), in the order named, pushed to `out` after
/// `v` ([`settle`]), and the value to leave with. In a guard, a binding of
/// its arm bound once it passes is dropped by its place (`FnCx::guard_paths`).
// SPEC-GAP(S-1283): at an exit the locals are dropped before the temporaries.
pub(crate) fn exit(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (at, looped): (Span, bool),
    v: Option<Expr>,
    out: &mut Vec<Stmt>,
) -> R<Option<Expr>> {
    let left = cx.drops.exits.get(&at).cloned().unwrap_or_default();
    let mut drops = Vec::new();
    for (l, sure) in left {
        let place = cx.guard_paths.get(&l.0).cloned().unwrap_or(Place::Local(l));
        drops.extend(drop_of(lw, cx, place, l, sure, at)?);
    }
    let from = if looped { cx.loops.last().copied().unwrap_or_default() } else { 0 };
    for h in &cx.held[from..] {
        drops.extend(held_drop(lw, cx, h, at)?);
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

/// `x`, the lowered `e`, named when sema has a `Temp` point of it and its
/// type has a kind of drop (of an instance at a type not to drop, none,
/// decision 1, 3), but in the initializer of a `const` (decision 8):
/// `{ let __tmp = x; __tmp }`, held till it ends ([`end`], [`stmt_end`],
/// [`exit`]). Its view, if any, is of the place (`build::inside`).
pub(crate) fn name(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId, x: Expr) -> Expr {
    let Some(&at) = cx.drops.temps.get(&e).filter(|_| !cx.constant) else { return x };
    lw.m.fill_facts(x.ty);
    if lw.m.facts(x.ty).drop == DropKind::None {
        return x;
    }
    let (ty, span) = (x.ty, x.span);
    let t = cx.temp("__tmp", ty);
    let at = (at != cx.ast.expr(e).span).then_some(at);
    let scope = (cx.scopes.len(), cx.scopes.last().copied().unwrap_or_default());
    cx.held.push(Held { local: t, at, scope, span });
    let (mut stmts, v) = parts(x);
    stmts.push(stmt(span, StmtKind::Let(t, v)));
    after(stmts, local_expr(cx, t, span))
}

/// `x`, the lowered `e`, with the temporaries held after the first `from`
/// that it ends dropped after it, in the order named ([`settle`], its value
/// `__r`): those whose consumer it is, and if its value is Copy and of no
/// view, those read where they are made (decision 4). At the root of a
/// statement, none: its end drops them ([`stmt_end`]).
pub(crate) fn end(lw: &mut Lowerer, cx: &mut FnCx, from: usize, e: ExprId, x: Expr) -> R<Expr> {
    if cx.held.len() <= from || cx.root == Some(e) {
        return Ok(x);
    }
    let span = cx.ast.expr(e).span;
    lw.m.fill_facts(x.ty);
    let plain = lw.m.copy(x.ty) && !lw.m.facts(x.ty).views;
    let (ended, kept): (Vec<_>, _) =
        cx.held.split_off(from).into_iter().partition(|h| h.at.map_or(plain, |a| a == span));
    cx.held.extend(kept);
    let mut drops = Vec::new();
    for h in &ended {
        drops.extend(held_drop(lw, cx, h, x.span)?);
    }
    if drops.is_empty() {
        return Ok(x);
    }
    let (ty, at, (stmts, v)) = (x.ty, x.span, parts(x));
    let b = settle_as(lw, cx, Block { stmts, value: Some(Box::new(v)) }, drops, "__r");
    Ok(Expr::new(ty, at, ExprKind::Block(b)))
}

/// The end of a statement: the temporaries held after the first `from`
/// (of its root, [`end`]; one an operator reads in an `assert` that shows
/// its values) dropped after it, none after one that diverges.
pub(crate) fn stmt_end(lw: &mut Lowerer, cx: &mut FnCx, from: usize, diverges: bool, out: &mut Vec<Stmt>) -> R<()> {
    let left = rest(lw, cx, from)?;
    if !diverges {
        out.extend(left);
    }
    Ok(())
}

/// The `Drop`s of the temporaries held after the first `from`, which are
/// held no more.
pub(crate) fn rest(lw: &mut Lowerer, cx: &mut FnCx, from: usize) -> R<Vec<Stmt>> {
    let left = cx.held.split_off(from);
    let mut drops = Vec::new();
    for h in &left {
        drops.extend(held_drop(lw, cx, h, h.span)?);
    }
    Ok(drops)
}

/// The `Drop` at `at` of the temporary `h`: surely where the scope it is
/// named in is open (decision 1, 5: by its number, not its depth, so that
/// of another arm at the same depth is not), else if live.
fn held_drop(lw: &mut Lowerer, cx: &FnCx, h: &Held, at: Span) -> R<Option<Stmt>> {
    let (depth, n) = h.scope;
    let sure = depth == 0 || cx.scopes.get(depth - 1) == Some(&n);
    let when = if sure { DropWhen::Sure } else { DropWhen::IfLive };
    drop_stmt(lw, Place::Local(h.local), cx.locals[h.local.0 as usize].ty, when, at)
}

/// The statements and the value of `x`: of a block expression, which ends
/// no life, its own.
fn parts(x: Expr) -> (Vec<Stmt>, Expr) {
    match x.kind {
        ExprKind::Block(Block { stmts, value: Some(v) }) => (stmts, *v),
        kind => (Vec::new(), Expr { kind, ..x }),
    }
}

/// `b` with `drops` at its end, after its value is evaluated: before a
/// value no drop changes (a literal, a constant, a variant of no payload,
/// a whole read or `Move` of a local not dropped here, decision 5), else
/// after it is named (`let __v = v`, of `owns::let_kind`, the value `__v`
/// taken where it owns it).
pub(crate) fn settle(lw: &mut Lowerer, cx: &mut FnCx, b: Block, drops: Vec<Stmt>) -> Block {
    settle_as(lw, cx, b, drops, "__v")
}

/// [`settle`], the value named `name`.
fn settle_as(lw: &mut Lowerer, cx: &mut FnCx, mut b: Block, drops: Vec<Stmt>, name: &str) -> Block {
    if drops.is_empty() {
        return b;
    }
    if let Some(mut v) = b.value.take_if(|v| !unchanged(v, &drops)).map(|v| *v) {
        let (ty, span, copy) = (v.ty, v.span, lw.m.copy(v.ty));
        let kind = crate::owns::let_kind(&mut v, copy, &mut |ty| cx.temp("__owned", ty));
        let t = cx.temp(name, ty);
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
