//! The `Drop`s the lowering places of the drop points of a body (W8-04 U4,
//! R-32, §12.2): of an owned local at the end of its scope (`End`) and at
//! an exit (`Exit`), and of a value made that its consumer borrows or that
//! is read where it is made (`Temp`), which the lowering names and holds
//! till it ends. Core reads sema's record by what it is found by, the
//! binding, the exit or the expression, and reads no position again (D-15);
//! whether a temporary it named is left at an exit, and whether surely, it
//! knows of the Core it makes (decision 2, decision 1, 5). Of a consumer a
//! value of an operand waits at (`Value`), it names the operands before it
//! ([`Waiting`], U4-3), and an exit drops those it holds. Of an assignment
//! to a place that may hold a value (`Overwrite`), the value before it is
//! written ([`overwrite`], U5-1). Of an owned `for` (`IterRest`), the
//! elements an exit leaves and the container of a `Buf` ([`rest_of`],
//! [`after_loop`], U5-2). The other kinds are not placed yet (`Discard`
//! U5-3; `Rest` and `TempRest` U8; `Unplaced` phase 2).

use std::collections::{HashMap, HashSet};

use onsa_diag::Span;
use onsa_sema::body::{BodyInfo, Dropped};
use onsa_syntax::ast::ExprId;

use super::body::FnCx;
use super::body::lower_expr;
use super::build::{after, bind_indices, index, local_expr, name_once, stmt, u32_lit};
use super::drop::drop_stmt;
use super::{Lowerer, R, internal};
use crate::ir::*;

/// The drop points of a body Core places, by their keys, made once
/// ([`Drops::new`], O(the points)).
#[derive(Default)]
pub(crate) struct Drops {
    /// Of an owned local, its point at the end of its scope: its number in
    /// sema's order, whether surely, and where.
    ends: HashMap<u32, (usize, bool, Span)>,
    /// Of an exit (the span of a `return`, a `break`, a `continue`, a `?`),
    /// what it leaves, in sema's order, and whether surely.
    exits: HashMap<Span, Vec<(Leaving, bool)>>,
    /// The values the owned `for`s iterate whose end drops their rest.
    rests: HashSet<ExprId>,
    /// Of a value made with a `Temp` point, where it is dropped: its
    /// consumer, or itself when it is read where it is made.
    temps: HashMap<ExprId, Span>,
    /// The operands with a `Value` point, a temporary's (of a `Temp` point,
    /// [`name`] holds it) not one: a value that waits at its consumer.
    values: HashSet<ExprId>,
    /// Of the target of an assignment with an `Overwrite` point, whether
    /// the place surely holds a value there.
    overwrites: HashMap<ExprId, bool>,
}

/// What an exit leaves ([`Drops::exits`]): an owned local, or the rest of
/// the value an owned `for` iterates (by it as written, `FnCx::fors`).
#[derive(Clone, Copy)]
enum Leaving {
    Local(LocalId),
    Rest(ExprId),
}

/// An owned `for` around where the lowering is (`FnCx::fors`): the value
/// it iterates as written, the place it iterates (named once, or `__seq`
/// where its head is taken, `body::expr::kept_head`), and its `__i`.
#[derive(Clone)]
pub(crate) struct Iterated {
    pub iter: ExprId,
    pub seq: Expr,
    pub i: LocalId,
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
                Dropped::Exit(l) => d.exits.entry(p.at).or_default().push((Leaving::Local(LocalId(l.0)), p.sure)),
                Dropped::IterRest { iter, early: true, .. } => {
                    d.exits.entry(p.at).or_default().push((Leaving::Rest(iter), p.sure))
                }
                Dropped::IterRest { iter, early: false, .. } => {
                    d.rests.insert(iter);
                }
                Dropped::Temp(e) => {
                    d.temps.insert(e, p.at);
                }
                Dropped::Value(e) => {
                    d.values.insert(e);
                }
                Dropped::Overwrite(e, _) => {
                    d.overwrites.insert(e, p.sure);
                }
                _ => {}
            }
        }
        d.values.retain(|e| !d.temps.contains_key(e));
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
/// that leaves) of the value `v`: the `Drop` of each local it leaves and
/// the rest of each owned `for` ([`rest_of`]; of a `break`, `looped`, its
/// container is the one after the loop's), in sema's order, then of each temporary held (of the innermost loop's body,
/// `FnCx::loops`, when it leaves a loop), in the order named, pushed to `out` after
/// `v` ([`settle`]), and the value to leave with. In a guard, a binding of
/// its arm bound once it passes is dropped by its place (`FnCx::guarded`).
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
    for (what, sure) in left {
        let l = match what {
            Leaving::Local(l) => l,
            Leaving::Rest(iter) => {
                let Some(f) = cx.fors.iter().rfind(|f| f.iter == iter).cloned() else {
                    return Err(internal(at, "the rest of an owned `for` not around"));
                };
                drops.extend(rest_of(lw, cx, &f, at, !looped)?);
                continue;
            }
        };
        let place = cx.guarded.get(&l.0).map_or(Place::Local(l), |g| g.place.clone());
        drops.extend(drop_of(lw, cx, place, l, sure, at)?);
    }
    let from = if looped { cx.loops.last().copied().unwrap_or_default() } else { 0 };
    #[cfg(test)]
    check::held_at_exit(lw, cx, at, from);
    for h in &cx.held[from..] {
        drops.extend(held_drop(lw, cx, h, at)?);
    }
    let b = settle(lw, cx, Block { stmts: Vec::new(), value: v.map(Box::new) }, drops);
    out.extend(b.stmts);
    Ok(b.value.map(|v| *v))
}

/// The rest of the owned `for` `f` an exit at `at` leaves (S-1037): of an
/// array of elements to drop at the instance, those after `__i`, `let
/// __from = __i + 1; for __j in __from ..< N { drop seq[__j] }` (`__i < N`:
/// the sum never wraps); of a `Buf`, its container where `container`.
/// None in the initializer of a `const` (decision 8).
fn rest_of(lw: &mut Lowerer, cx: &mut FnCx, f: &Iterated, at: Span, container: bool) -> R<Vec<Stmt>> {
    let array = match *lw.m.tys.kind(f.seq.ty) {
        TyKind::Array(elem, n) => Some((elem, n)),
        _ => None,
    };
    match array {
        _ if cx.constant => Ok(Vec::new()),
        Some((elem, n)) if lw.m.to_drop(elem) => {
            let (from, j) = (cx.temp("__from", Types::U32), cx.temp("__j", Types::U32));
            let (i, one) = (Box::new(local_expr(cx, f.i, at)), Box::new(u32_lit(at, 1)));
            let next = Expr::new(
                Types::U32,
                at,
                ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Wrap, lhs: i, rhs: one },
            );
            let e = index(f.seq.clone(), local_expr(cx, j, at), &lw.m.tys)?;
            let Some(place) = e.as_place() else { return Err(internal(at, "an element of no place")) };
            let body =
                Block { stmts: drop_stmt(lw, place, elem, DropWhen::Sure, at)?.into_iter().collect(), value: None };
            let lo = local_expr(cx, from, at);
            Ok(vec![stmt(at, StmtKind::Let(from, next)), stmt(at, StmtKind::for_excluded(j, lo, u32_lit(at, n), body))])
        }
        None if container => Ok(container_of(lw, cx, f, at)?.into_iter().collect()),
        _ => Ok(Vec::new()),
    }
}

/// The end of the owned `for` `f` at `at`, where sema drops its rest
/// (S-1037): the container of a `Buf` (an array has none).
pub(crate) fn after_loop(lw: &mut Lowerer, cx: &FnCx, f: &Iterated, at: Span) -> R<Option<Stmt>> {
    if !cx.drops.rests.contains(&f.iter) {
        return Ok(None);
    }
    container_of(lw, cx, f, at)
}

/// The `Drop` at `at` of the container of a `Buf` `f` iterates, surely
/// (none of an array, of no container, nor in the initializer of a `const`).
fn container_of(lw: &mut Lowerer, cx: &FnCx, f: &Iterated, at: Span) -> R<Option<Stmt>> {
    if cx.constant || !matches!(lw.m.tys.kind(f.seq.ty), TyKind::Buf(_)) {
        return Ok(None);
    }
    let Some(place) = f.seq.as_place() else { return Err(internal(at, "the value of an owned `for` is no place")) };
    drop_stmt(lw, place, f.seq.ty, DropWhen::Sure, at)
}

/// The `Drop` of `place`, of the local `l` or a part of its type, `sure`
/// or if live: none in the initializer of a `const` (decision 8: it has no
/// local of its own), nor of a local Core has none of (a placeholder's).
fn drop_of(lw: &mut Lowerer, cx: &FnCx, place: Place, l: LocalId, sure: bool, at: Span) -> R<Option<Stmt>> {
    let Some(ty) = cx.locals.get(l.0 as usize).map(|x| x.ty).filter(|_| !cx.constant) else { return Ok(None) };
    let when = if sure { DropWhen::Sure } else { DropWhen::IfLive };
    drop_stmt(lw, place, ty, when, at)
}

/// The assignment of `value` to `target` (R-32, S-1265, W8-04 U5-1): of a
/// place sema says may hold a value there (its `Overwrite` point), of a
/// type with a kind of drop at the instance (decision 1, 3), the value
/// first, named and held, so that an exit in the target drops it (U4,
/// decision 6); then the place, each index bound once (it is written
/// twice), and one of an index named once by an alias written through,
/// so that the pair is of a local whole, of which normalization names no
/// part between them (`walk::overwritten`); the value it held dropped,
/// `IfLive` where sema is not sure (of a whole one alone), at the target
/// (where an index out of range panics); then the new one written:
/// `let __new = v; alias inout __to = p; drop __to; __to = move __new`.
/// Else false: the assignment as written ([`super::body`]).
pub(crate) fn overwrite(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (target, value): (ExprId, ExprId),
    out: &mut Vec<Stmt>,
) -> R<bool> {
    let Some(&sure) = cx.drops.overwrites.get(&target).filter(|_| !cx.constant) else { return Ok(false) };
    let at = cx.ast.expr(target).span;
    let Some(ty) = to_drop(lw, cx, target)? else { return Ok(false) };
    let v = lower_expr(lw, cx, value)?;
    let (t, owned, new) = let_named(lw, cx, v, "__new", out);
    if owned {
        let span = cx.ast.expr(operand(cx, value)).span;
        cx.held.push(Held { local: t, at: Some(at), scope: scope(cx), span });
    }
    let mut p = lower_expr(lw, cx, target)?;
    bind_indices(cx, &mut p, out, &lw.m.tys);
    let Some(mut place) = p.as_place() else { return Err(internal(at, "assignment target is not a place")) };
    if place.indexed() {
        let to = cx.alias("__to", ty, true);
        out.push(stmt(at, StmtKind::Alias(to, place)));
        place = Place::Local(to);
    }
    cx.held.retain(|h| h.local != t);
    let when = if sure { DropWhen::Sure } else { DropWhen::IfLive };
    out.extend(drop_stmt(lw, place.clone(), ty, when, at)?);
    out.push(stmt(at, StmtKind::Assign(place, new)));
    Ok(true)
}

/// The type of `e` at the instance, if it has a kind of drop (of an
/// instance of a generic at a type not to drop, none: decision 1, 3).
fn to_drop(lw: &mut Lowerer, cx: &FnCx, e: ExprId) -> R<Option<CTy>> {
    let span = cx.ast.expr(e).span;
    let Some(&t) = cx.info.expr_types.get(&e) else { return Err(internal(span, "a value to drop with no type")) };
    let ty = lw.core_ty(t, &cx.args, span)?;
    Ok(lw.m.to_drop(ty).then_some(ty))
}

/// `x` named by a `let` of a local `name` pushed to `stmts`, of the kind
/// `owns::let_kind` says: the local, whether it owns a value not Copy, and
/// the value to take of it (its `Move` where it owns it).
fn let_named(lw: &mut Lowerer, cx: &mut FnCx, mut x: Expr, name: &str, stmts: &mut Vec<Stmt>) -> (LocalId, bool, Expr) {
    let (ty, span, copy) = (x.ty, x.span, lw.m.copy(x.ty));
    let kind = crate::owns::let_kind(&mut x, copy, &mut |ty| cx.temp("__owned", ty));
    let t = cx.temp(name, ty);
    cx.locals[t.0 as usize].kind = kind;
    stmts.push(stmt(span, StmtKind::Let(t, x)));
    let named = local_expr(cx, t, span);
    let owns = kind == LocalKind::Value;
    (t, owns && !copy, if owns { crate::owns::taken(named, copy) } else { named })
}

/// The operand `x` of a consumer, its parentheses and its `move` let go:
/// the expression of sema's `Value` point of it.
fn operand(cx: &FnCx, x: ExprId) -> ExprId {
    let mut x = cx.ast.without_parens(x);
    while let onsa_syntax::ast::ExprKind::Move(y) = cx.ast.expr(x).kind {
        x = cx.ast.without_parens(y);
    }
    x
}

/// `x`, the lowered `e`, named when sema has a `Temp` point of it and its
/// type has a kind of drop (of an instance at a type not to drop, none,
/// decision 1, 3), but in the initializer of a `const` (decision 8):
/// `{ let __tmp = x; __tmp }`, held till it ends ([`end`], [`stmt_end`],
/// [`exit`]). Its view, if any, is of the place (`build::inside`).
pub(crate) fn name(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId, x: Expr) -> Expr {
    let Some(&at) = cx.drops.temps.get(&e).filter(|_| !cx.constant) else { return x };
    if !lw.m.to_drop(x.ty) {
        return x;
    }
    let (ty, span) = (x.ty, x.span);
    let t = cx.temp("__tmp", ty);
    let at = (at != cx.ast.expr(e).span).then_some(at);
    cx.held.push(Held { local: t, at, scope: scope(cx), span });
    let (mut stmts, v) = parts(x);
    stmts.push(stmt(span, StmtKind::Let(t, v)));
    after(stmts, local_expr(cx, t, span))
}

/// The depth and the number of the scope the lowering is in (`FnCx::scoped`).
fn scope(cx: &FnCx) -> (usize, u32) {
    (cx.scopes.len(), cx.scopes.last().copied().unwrap_or_default())
}

/// How a consumer takes an operand ([`Waiting::put`]): it owns it (a `move`
/// argument or receiver, an element of a literal, a payload), borrows it,
/// or writes it (`inout`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Slot {
    Own,
    Borrow,
    Inout,
}

impl Slot {
    pub(crate) fn of(m: Mode) -> Slot {
        match m {
            Mode::Move => Slot::Own,
            Mode::Borrow => Slot::Borrow,
            Mode::Inout => Slot::Inout,
        }
    }
}

/// The operands of a consumer (a call and its receiver, a literal of a
/// tuple, an array, a struct, a variant) one of which waits there (sema's
/// `Value` point of it, its parentheses and its `move` let go, of a type
/// with a kind of drop at the instance: decision 1, 3), named left to
/// right before it (U4-3, decided 3), so that an exit in a later one drops
/// those it owns ([`exit`]), and the order of their effects and panics is
/// the one written (§3.5). Of another consumer, or in the initializer of a
/// `const` (decision 8), none ([`Waiting::put`] gives the operand).
pub(crate) struct Waiting {
    on: bool,
    at: Span,
    stmts: Vec<Stmt>,
    /// Those held that the consumer takes (`Move`), held no more after it,
    /// after the first `from` of `FnCx::held`.
    moved: HashSet<LocalId>,
    from: usize,
}

impl Waiting {
    /// Of the consumer `e` of the operands `xs`.
    pub(crate) fn new(lw: &mut Lowerer, cx: &FnCx, e: ExprId, xs: &[ExprId]) -> R<Waiting> {
        let mut on = false;
        for &x in xs.iter().filter(|_| !cx.constant && !cx.drops.values.is_empty()) {
            let x = operand(cx, x);
            if cx.drops.values.contains(&x) {
                on |= to_drop(lw, cx, x)?.is_some();
            }
        }
        Ok(Waiting { on, at: cx.ast.expr(e).span, stmts: Vec::new(), moved: HashSet::new(), from: cx.held.len() })
    }

    /// The lowered operand `x`, taken as `slot` says, named here unless a
    /// literal or a constant: one owned by a `let` (a `Move` of its place,
    /// a Copy one copied: no alias of a value a later operand may write),
    /// held when it is to drop, the consumer given its `Move`; one borrowed
    /// or written, a place of no index as it is (E0702: no other operand
    /// writes it), else by an alias (written through, of `inout`) or a
    /// `let` of its value ([`name_once`]; a temporary [`name`] holds stays
    /// its, of a `let` that owns nothing).
    pub(crate) fn put(&mut self, lw: &mut Lowerer, cx: &mut FnCx, x: Expr, slot: Slot) -> Expr {
        if !self.on || matches!(x.kind, ExprKind::Lit(_) | ExprKind::Const(_)) {
            return x;
        }
        let (ty, span) = (x.ty, x.span);
        match (slot, x.as_place()) {
            (Slot::Own, _) => {}
            (_, Some(p)) if !p.indexed() => return x,
            (Slot::Inout, Some(p)) => {
                let r = cx.alias("__w", ty, true);
                self.stmts.push(stmt(span, StmtKind::Alias(r, p)));
                return local_expr(cx, r, span);
            }
            (_, p) => return name_once(cx, (x, p), &mut self.stmts, ("__w", &mut lw.m)),
        }
        let (t, owned, taken) = let_named(lw, cx, x, "__w", &mut self.stmts);
        if owned && lw.m.to_drop(ty) {
            cx.held.push(Held { local: t, at: Some(self.at), scope: scope(cx), span });
            self.moved.insert(t);
        }
        taken
    }

    /// The consumer `x` after the operands named, those it takes held no more.
    pub(crate) fn finish(self, cx: &mut FnCx, x: Expr) -> Expr {
        let mut held = cx.held.split_off(self.from.min(cx.held.len()));
        held.retain(|h| !self.moved.contains(&h.local));
        cx.held.extend(held);
        after(self.stmts, x)
    }
}

/// `x`, the lowered `e`, with the temporaries held after the first `from`
/// that it ends dropped after it, in the order named ([`settle`], its value
/// `__r`): those whose consumer it is, and if its value is Copy and of no
/// view, those read where they are made (decision 4). At the root of a
/// statement, none: its end drops them ([`stmt_end`]).
// SPEC-GAP(S-1283): the temporaries one consumer ends are dropped in the order named.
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
// SPEC-GAP(S-1283): the temporaries left at the end of a statement are dropped in the order named.
pub(crate) fn stmt_end(lw: &mut Lowerer, cx: &mut FnCx, from: usize, diverges: bool, out: &mut Vec<Stmt>) -> R<()> {
    let left = rest(lw, cx, from)?;
    if !diverges {
        out.extend(left);
    }
    Ok(())
}

/// The `Drop`s of the temporaries held after the first `from`, which are
/// held no more.
// SPEC-GAP(S-1283): the temporaries left are dropped in the order named.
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
    if let Some(v) = b.value.take_if(|v| !unchanged(v, &drops)).map(|v| *v) {
        b.value = Some(Box::new(let_named(lw, cx, v, name, &mut b.stmts).2));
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

/// The tests' own look at the exits (W8-04 U4-3): no guard of the lowering.
#[cfg(test)]
mod check {
    use super::*;

    /// At the exit `at`, each value sema's `Value` point says it leaves is
    /// held after the first `from`, which [`exit`] drops: but of a type of
    /// no kind of drop at the instance, in the initializer of a `const`
    /// (decision 8) or in a body with a placeholder (its operands are not
    /// lowered). Panics if one is not.
    pub(super) fn held_at_exit(lw: &mut Lowerer, cx: &FnCx, at: Span, from: usize) {
        if cx.constant || cx.placeholder {
            return;
        }
        for p in cx.info.drops.iter().filter(|p| p.at == at) {
            let Dropped::Value(e) = p.what else { continue };
            let span = cx.ast.expr(e).span;
            let Ok(ty) = to_drop(lw, cx, e) else { panic!("no type at {span:?}") };
            if ty.is_none() {
                continue;
            }
            let held = cx.held[from..].iter().any(|h| h.span == span);
            assert!(held, "the value at {span:?} that waits is not held at the exit at {at:?}");
        }
    }
}
