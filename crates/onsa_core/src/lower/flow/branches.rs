//! `if~` and `match~` in `tick` (§11.5, S-110, R-14, S-1094): every branch
//! evaluated, one chosen; and the choice of an arm of `match~` at a stage,
//! which writes the places of its bindings (S-1131). Their parts of a
//! slower stage are written by [`super::hoist`].

use std::vec::IntoIter;

use onsa_sema::flow::chain;
use onsa_syntax::ast::{ExprKind as AK, MatchArm};

use super::super::body::{arm_test, drop_value, lower_block_expr, pat_bind, push_expr_stmt};
use super::hoist::{cond_value, placed, work};
use super::*;

/// The `if~` chain `e` of the type `ty`, in one block: the conditions from
/// the first to the one that holds (S-1094), giving the number of its link
/// (the number of links of none); then every branch ([`every`]). One loop
/// over the chain.
pub(crate) fn tilde_if(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId, ty: CTy) -> R<Expr> {
    let span = cx.ast.expr(e).span;
    let chain = chain(cx.ast, e);
    let Some(last) = chain.last else { return Err(internal(span, "an `if~` with no `else`")) };
    let mut conds = Vec::with_capacity(chain.links.len());
    for l in &chain.links {
        conds.push(lower_expr(lw, cx, l.cond)?);
    }
    let mut taken = u32_lit(span, conds.len() as u32);
    for (k, c) in conds.into_iter().enumerate().rev() {
        let then = value(u32_lit(span, k as u32));
        taken = Expr::new(Types::U32, span, ExprKind::IfExpr { cond: Box::new(c), then, else_: value(taken) });
    }
    let mut stmts = Vec::new();
    let taken = materialize(cx, taken, &mut stmts, "__taken", &mut lw.m);
    let bodies: Vec<ExprId> = chain.links.iter().map(|l| l.then).chain([last]).collect();
    every(lw, cx, &bodies, taken, ty, stmts, span)
}

/// The `match~` `e` of the type `ty`, in one block: the choice of its arm
/// among all ([`choose`]), then every arm body ([`every`]).
pub(crate) fn tilde_match(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId, ty: CTy) -> R<Expr> {
    let span = cx.ast.expr(e).span;
    let AK::Match { arms, .. } = &cx.ast.expr(e).kind else { return Err(internal(span, "no `match~`")) };
    let (s, state) = here(cx, span)?;
    let mut stmts = Vec::new();
    let all = Pick { upto: arms.len(), eval: arms.len(), write: false };
    let taken = choose(lw, cx, e, all, At::Stage(s, &state), &mut stmts)?;
    let bodies: Vec<ExprId> = arms.iter().map(|a| a.body).collect();
    every(lw, cx, &bodies, taken, ty, stmts, span)
}

fn value(v: Expr) -> Block {
    Block { stmts: Vec::new(), value: Some(Box::new(v)) }
}

/// The stage of the function lowered and the state of its innermost scope.
pub(super) fn here(cx: &FnCx, span: Span) -> R<(ClockStage, Expr)> {
    let f = cx.flow.as_ref().ok_or_else(|| internal(span, "a flow form outside a flow"))?;
    let scope = f.now.scopes.last().ok_or_else(|| internal(span, "a flow form outside the state"))?;
    Ok((f.now.stage, scope.state.clone()))
}

/// After `stmts`, every one of `bodies` in the order of the text, each in a
/// temporary (R-14: the state in each goes on); the value of the one of the
/// number `taken`, of the type `ty` (the last of a number past them).
fn every(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    bodies: &[ExprId],
    taken: Expr,
    ty: CTy,
    mut stmts: Vec<Stmt>,
    span: Span,
) -> R<Expr> {
    let mut values = Vec::with_capacity(bodies.len());
    for &x in bodies {
        let b = lower_block_expr(lw, cx, x)?;
        if ty == Types::UNIT {
            push_expr_stmt(Expr::new(Types::UNIT, span, ExprKind::Block(drop_value(b))), &mut stmts);
            continue;
        }
        let Some(t) = b.value.as_ref().map(|v| v.ty) else {
            return Err(internal(cx.ast.expr(x).span, "a branch of an `if~` or `match~` with no value"));
        };
        values.push(materialize(cx, Expr::new(t, span, ExprKind::Block(b)), &mut stmts, "__branch", &mut lw.m));
    }
    let n = values.len() as u32;
    let chosen = pick(&taken, &mut values.into_iter(), (0, n), ty, span);
    Ok(Expr::new(ty, span, ExprKind::Block(Block { stmts, value: chosen.map(Box::new) })))
}

/// The value of the number `taken` among those of `lo ..< hi`, read from
/// `values` in order, where `taken` is at least `lo` (the last of a number
/// past them): a tree of compares on `taken` split at the middle, a left
/// of one by `==`, ⌈log2⌉ deep (V-22). Up to three it is the chain of `==`.
fn pick(taken: &Expr, values: &mut IntoIter<Expr>, (lo, hi): (u32, u32), ty: CTy, span: Span) -> Option<Expr> {
    if hi - lo <= 1 {
        return values.next();
    }
    let mid = lo + (hi - lo) / 2;
    let cond = match mid == lo + 1 {
        true => cmp(CmpOp::Eq, taken.clone(), u32_lit(span, lo)),
        false => cmp(CmpOp::Lt, taken.clone(), u32_lit(span, mid)),
    };
    let then = value(pick(taken, values, (lo, mid), ty, span)?);
    let else_ = value(pick(taken, values, (mid, hi), ty, span)?);
    Some(Expr::new(ty, span, ExprKind::IfExpr { cond: Box::new(cond), then, else_ }))
}

/// What a [`choose`] looks at: the patterns of the arms before `upto`, the
/// guards of those before `eval` (whether each is taken), and with `write`
/// the fields of their guards.
#[derive(Debug, Clone, Copy)]
pub(super) struct Pick {
    pub(super) upto: usize,
    pub(super) eval: usize,
    pub(super) write: bool,
}

/// A phase with state, or the bindings needed by one clock initializer.
#[derive(Clone, Copy)]
pub(super) enum At<'a> {
    Stage(ClockStage, &'a Expr),
    Clock(&'a BTreeSet<onsa_sema::LocalId>, &'a FlowInfo),
}

impl At<'_> {
    fn condition(self, lw: &mut Lowerer, cx: &mut FnCx, e: ExprId) -> R<Expr> {
        match self {
            At::Stage(s, state) => cond_value(lw, cx, cx.flow.as_ref().unwrap().info, e, s, state),
            At::Clock(..) => lower_expr(lw, cx, e),
        }
    }
}

/// Only a runtime place needs a write. A clock constant overrides the
/// same name in the body, and like a place is hidden in its own guard.
pub(super) fn has_slot(lw: &Lowerer, cx: &FnCx, b: &onsa_sema::LocalId) -> bool {
    cx.flow.as_ref().unwrap().now.local_override.contains_key(&b.0) && !lw.clock_locals.contains_key(&(cx.def, b.0))
}

/// The arm of the `match~` `m` taken at the stage `s` in the scope of
/// `state`, into `out` (S-1094: its scrutinee, then the patterns and guards
/// from the first to the one taken); its number in a local, that of the
/// arms for none. With `pick.write` the fields of `s` of the scrutinee and
/// of each guard are written before them, a guard's under the arms before
/// not taken and its pattern (§11.3, [`work`]). Then the place of each
/// binding of an arm before `pick.eval` that has one in the function: the
/// value of its pattern of the arm taken, else the default of its type
/// (§11.5).
pub(super) fn choose(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    m: ExprId,
    pick: Pick,
    at: At<'_>,
    out: &mut Vec<Stmt>,
) -> R<Expr> {
    let (ast, span) = (cx.ast, cx.ast.expr(m).span);
    let info = match at {
        At::Stage(..) => cx.flow.as_ref().unwrap().info,
        At::Clock(_, info) => info,
    };
    let (AK::Match { scrutinee, arms, .. }, Some(t)) = (&ast.expr(m).kind, info.tilde_matches.get(&m)) else {
        return Err(internal(span, "a `match~` the plan did not record"));
    };
    if pick.write
        && let At::Stage(s, state) = at
    {
        work(lw, cx, info, *scrutinee, s, state, out)?;
    }
    let v = at.condition(lw, cx, *scrutinee)?;
    let place = materialize(cx, v, out, "__match", &mut lw.m);
    let none = u32_lit(span, arms.len() as u32);
    let taken = cx.temp("__arm", Types::U32);
    out.push(stmt(span, StmtKind::Let(taken, none.clone())));
    let taken = local_expr(cx, taken, span);
    let mut binds = vec![false; pick.upto];
    for (i, arm) in arms.iter().enumerate().take(pick.upto) {
        // In the guard, a binding is the value of the pattern, not its place.
        let held: Vec<_> =
            t.arms[i].iter().filter_map(|b| cx.flow.as_mut()?.now.local_override.remove_entry(&b.0)).collect();
        let tested = test_arm(lw, cx, arm, (i, &taken, &place), pick, at);
        if let Some(flow) = &mut cx.flow {
            flow.now.local_override.extend(held);
        }
        let (test, then);
        (test, binds[i], then) = tested?;
        let open = cmp(CmpOp::Eq, taken.clone(), none.clone());
        let cond = match test {
            None => open,
            Some(t) => Expr::new(
                Types::BOOL,
                span,
                ExprKind::Logic { op: LogicOp::And, lhs: Box::new(open), rhs: Box::new(t) },
            ),
        };
        out.push(stmt(span, StmtKind::If(cond, then, Block::default())));
    }
    for (i, (arm, bound)) in arms.iter().zip(&t.arms).enumerate().take(pick.eval) {
        let needed = |b: &&onsa_sema::LocalId| match at {
            At::Stage(..) => has_slot(lw, cx, b),
            At::Clock(reads, _) => reads.contains(b),
        };
        let slots: Vec<_> = bound.iter().filter(needed).copied().collect();
        if slots.is_empty() || !binds[i] {
            continue;
        }
        let (mut then, mut else_) = (Vec::new(), Vec::new());
        pat_bind(lw, cx, arm.pat, (&place, None), &mut then)?;
        for name in slots {
            let (b, slot) = match at {
                At::Stage(..) => (LocalId(name.0), cx.flow.as_ref().unwrap().now.local_override[&name.0].clone()),
                At::Clock(..) => {
                    let b = cx.clock_bindings.as_ref().unwrap()[&name.0];
                    let local = &cx.locals[b.0 as usize];
                    let (label, ty) = (format!("__bind.{}", local.name), local.ty);
                    let slot = cx.temp(&label, ty);
                    out.push(stmt(span, StmtKind::Let(slot, Expr::new(ty, span, ExprKind::Unset))));
                    cx.clock_bindings.as_mut().unwrap().insert(name.0, slot);
                    (b, local_expr(cx, slot, span))
                }
            };
            let ty = cx.locals[b.0 as usize].ty;
            assign(&mut then, &slot, local_expr(cx, b, span))?;
            assign(&mut else_, &slot, crate::lower::derived::default_value(lw, ty, span)?)?;
        }
        let is = cmp(CmpOp::Eq, taken.clone(), u32_lit(span, i as u32));
        out.push(stmt(span, StmtKind::If(is, Block { stmts: then, value: None }, Block { stmts: else_, value: None })));
    }
    Ok(taken)
}

/// The test of the pattern of the arm `i` against `place` (none: always),
/// whether it binds ([`arm_test`]), and what its arm does where it holds:
/// its bindings, the fields of `s` of
/// its guard (with `pick.write`), and, of an arm before `pick.eval`, its
/// number into `taken` where its guard holds.
fn test_arm(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    arm: &MatchArm,
    (i, taken, place): (usize, &Expr, &Expr),
    pick: Pick,
    at: At<'_>,
) -> R<(Option<Expr>, bool, Block)> {
    let span = cx.ast.pat(arm.pat).span;
    let (test, binds) = arm_test(lw, cx, arm.pat, place)?;
    let mut then = Vec::new();
    if binds && arm.guard.is_some() {
        pat_bind(lw, cx, arm.pat, (place, None), &mut then)?;
    }
    if let (true, Some(g), At::Stage(s, state)) = (pick.write, arm.guard, at) {
        placed(lw, cx, true, [g], (s, state), &mut then)?;
    }
    if i < pick.eval {
        let set = vec![stmt(span, StmtKind::Assign(place_of(taken)?, u32_lit(span, i as u32)))];
        match arm.guard {
            Some(g) => {
                let c = at.condition(lw, cx, g)?;
                then.push(stmt(span, StmtKind::If(c, Block { stmts: set, value: None }, Block::default())));
            }
            None => then.extend(set),
        }
    }
    Ok((test, binds, Block { stmts: then, value: None }))
}
