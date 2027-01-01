//! Constants of one flow (§11.3). The plan gives their names' order.
//! A delayed read may precede the let it reads, so make all the lets
//! first. Each let itself reads earlier lets only.

use super::super::body::{arm_test, pat_bind};
use super::super::build::{bool_lit, name_once};
use super::*;
use onsa_sema::flow::{Cond, FlowConst, FlowStep};
use onsa_syntax::ast::ExprKind as AK;

use super::replicas::{dimensions, read_id, table};

/// Apply the projections of bind_clock after selecting this replica.
pub(in crate::lower) fn local(lw: &Lowerer, cx: &FnCx, mut value: Expr) -> R<Expr> {
    fn select(lw: &Lowerer, cx: &FnCx, v: &mut Expr) -> R<()> {
        match &mut v.kind {
            ExprKind::Field { base, .. } | ExprKind::Payload { base, .. } => select(lw, cx, base),
            ExprKind::Const(id) => {
                *v = read_id(&lw.m, cx, *id, v.span)?;
                Ok(())
            }
            _ => Err(internal(v.span, "invalid clock binding")),
        }
    }
    select(lw, cx, &mut value)?;
    Ok(value)
}

pub(in crate::lower) fn read(lw: &Lowerer, cx: &FnCx, e: ExprId, span: Span) -> R<Option<Expr>> {
    lw.clock_consts.get(&(cx.def, e, 0)).map(|&id| read_id(&lw.m, cx, id, span)).transpose()
}

/// Keep source numbers, but lower constant lets before the parts that read them.
fn ordered<'a>(info: &'a FlowInfo, ast: &onsa_syntax::ast::Ast) -> Vec<(usize, &'a FlowConst)> {
    // A statement and all its choices precede the value enclosing it.
    if info.has_inner_lets() {
        let mut out: Vec<_> = info.konsts.iter().enumerate().collect();
        out.sort_by_key(|(_, k)| {
            let top = info.innermost_let(k.expr).map(|i| info.work_root(i));
            let direct = top.is_some_and(|i| i < info.all_lets().len() && info.let_at(i).stage == Clock::Const);
            (!direct, ast.expr(k.expr).span.end)
        });
        return out;
    }
    let entries = info.konsts.iter().enumerate();
    let mut out: Vec<_> = entries.clone().filter(|(_, k)| k.binding.is_some()).collect();
    out.extend(entries.filter(|(_, k)| k.binding.is_none()));
    out
}

/// An extra Bool entry before the first reader of open[index].
/// It tests just arm index - 1 under the same outer path as the reader.
#[derive(Clone, Copy)]
pub(super) struct Open {
    depth: usize,
    head: ExprId,
    index: usize,
}

fn plan<'a>(info: &'a FlowInfo, ast: &onsa_syntax::ast::Ast) -> Vec<(usize, &'a FlowConst, Option<Open>)> {
    let mut made = HashMap::new();
    let mut out = Vec::new();
    for (n, k) in ordered(info, ast) {
        for (depth, step) in k.conditions(ast) {
            let FlowStep::Arm { head, index, .. } = step else { continue };
            let upto = made.entry(head).or_insert(0);
            while *upto < index {
                *upto += 1;
                out.push((n, k, Some(Open { depth, head, index: *upto })));
            }
        }
        out.push((n, k, None));
    }
    out
}

/// Stop before reading a later test that may have been skipped.
/// In the final arm of an open entry a miss returns true, but a
/// previously closed path stays closed. A miss outside it skips the entry.
fn require(lw: &mut Lowerer, test: Expr, take: bool, miss: Option<bool>) -> Stmt {
    let span = test.span;
    let stop = match miss {
        Some(v) => StmtKind::Return(Some(bool_lit(span, v))),
        None => {
            let kind = ExprKind::Panic { msg: lw.msg("unreachable"), origin: PanicOrigin::Untaken, shown: Vec::new() };
            StmtKind::Expr(Expr::new(Types::UNIT, span, kind))
        }
    };
    let skip = Block { stmts: vec![stmt(span, stop)], value: None };
    let (yes, no) = if take { (Block::default(), skip) } else { (skip, Block::default()) };
    stmt(span, StmtKind::If(test, yes, no))
}

fn conditional(lw: &mut Lowerer, cx: &mut FnCx, info: &FlowInfo, k: &FlowConst, open: Option<Open>) -> R<Block> {
    let mut block = path(lw, cx, info, k, open)?;
    if open.is_none() {
        let body = super::super::body::lower_fn_body(lw, cx, k.expr)?;
        block.stmts.extend(body.stmts);
        block.value = body.value;
    }
    Ok(block)
}

/// Require the path before reading the constant, including in a fold's pattern test.
pub(super) fn path(lw: &mut Lowerer, cx: &mut FnCx, info: &FlowInfo, k: &FlowConst, open: Option<Open>) -> R<Block> {
    let mut stmts = Vec::new();
    // Of a part whose branch is never taken, none (§11.5, S-1555); an open entry is shared.
    if open.is_none()
        && let Some(never) = super::never::read(lw, cx, info, k.expr, cx.ast.expr(k.expr).span)?
    {
        stmts.push(require(lw, never, false, None));
    }
    for (depth, step) in k.conditions(cx.ast) {
        let (head, index, guard) = match step {
            FlowStep::Test { cond, take } => {
                let test = lower_expr(lw, cx, cond)?;
                stmts.push(require(lw, test, take, None));
                continue;
            }
            FlowStep::Arm { head, index, guard } => (head, index, guard),
        };
        let span = cx.ast.expr(head).span;
        let AK::Match { scrutinee, arms, .. } = &cx.ast.expr(head).kind else { unreachable!() };
        let last = open.filter(|o| o.depth == depth);
        let index = last.map_or(index, |o| o.index - 1);
        if index > 0 {
            let id = lw.clock_consts[&(cx.def, head, index)];
            let test = read_id(&lw.m, cx, id, span)?;
            stmts.push(require(lw, test, true, last.map(|_| false)));
        }
        let arm = &arms[index];
        let runtime = arm.guard.is_some_and(|g| !info.clocks.constant_guard(g));
        if last.is_some() && runtime {
            // This arm can miss at runtime. Keep the preceding prefix open.
            return Ok(Block { stmts, value: Some(Box::new(bool_lit(span, true))) });
        }
        // Force the subject read even for an irrefutable pattern with
        // no bindings: a failed subject must silence the whole arm.
        let value = lower_expr(lw, cx, *scrutinee)?;
        let place = name_once(cx, (value, None), &mut stmts, ("__match", &mut lw.m));
        let (test, binds) = arm_test(lw, cx, arm.pat, &place)?;
        if let Some(test) = test {
            stmts.push(require(lw, test, true, last.map(|_| true)));
        }
        if binds {
            pat_bind(lw, cx, arm.pat, (&place, None), &mut stmts)?;
        }
        if !runtime
            && (!guard || last.is_some())
            && let Some(g) = arm.guard
        {
            let test = lower_expr(lw, cx, g)?;
            stmts.push(require(lw, test, true, last.map(|_| true)));
        }
        if last.is_some() {
            return Ok(Block { stmts, value: Some(Box::new(bool_lit(span, false))) });
        }
    }
    Ok(Block { stmts, value: None })
}

pub(super) fn clock_init(lw: &mut Lowerer, key: (DefId, ExprId, usize), name: &str, span: Span) -> FnId {
    if let Some(&g) = lw.clock_inits.get(&key) {
        return g;
    }
    let g = lw.empty_init(name, span);
    lw.clock_inits.insert(key, g);
    g
}

pub(super) fn context<'a>(lw: &mut Lowerer<'a>, flow: DefId, info: &'a FlowInfo, ty: CTy) -> R<FnCx<'a>> {
    FnCx::new(lw, flow, Vec::new(), &info.body, Ret::Clock(ty))
}

pub(super) fn lower<'a>(
    lw: &mut Lowerer<'a>,
    flow: DefId,
    info: &'a FlowInfo,
    base: &str,
) -> R<Vec<(ExprId, ConstId)>> {
    let mut parts = Vec::new();
    if info.konsts.is_empty()
        && info.folds.of.is_empty()
        && !info.nodes.iter().any(|n| matches!(n.kind, PlanKind::Vdelay { split: VdelaySplit::Const, .. }))
    {
        return Ok(parts);
    }
    let mut cx = context(lw, flow, info, Types::UNIT)?;
    for (n, k, open) in plan(info, cx.ast) {
        let e = k.expr;
        let key = match open {
            Some(o) => (flow, o.head, o.index),
            None => (flow, e, 0),
        };
        // S-67: an item retried with a hole keeps all completed entries.
        if lw.clock_consts.contains_key(&key) {
            continue;
        }
        let span = cx.ast.expr(open.map_or(e, |o| o.head)).span;
        let ty = if open.is_some() { Types::BOOL } else { lw.core_ty(cx.value_ty(e)?, &[], span)? };
        let name = match open {
            Some(o) => generated_name(base, &format!("k{n}_open{}_{}", o.depth, o.index)),
            None => generated_name(base, &format!("k{n}")),
        };
        let never = info.never_of(e).filter(|_| open.is_none());
        if let Some(r) = never {
            super::never::constant(lw, &mut cx, (flow, info, base), r, span)?;
        }
        cx.ret = ty;
        cx.placeholder = false;
        let pars = match open {
            None => k.pars.clone(),
            Some(o) => info.prefix_pars(cx.ast, k, o.head, o.index),
        };
        let replicas = dimensions(info, &pars, span)?;
        let plain = k.cond == Cond::None && never.is_none();
        let trial = if plain && replicas.is_empty() { lw.try_initializer(&mut cx, e)? } else { None };
        let init = match trial {
            Some(v) => ConstInit::Expr(v),
            None => {
                let g = clock_init(lw, key, &name, span);
                lw.init_body(
                    g,
                    ty,
                    &replicas,
                    |lw| context(lw, flow, info, ty),
                    |lw, cx| {
                        if plain {
                            super::super::body::lower_fn_body(lw, cx, e)
                        } else {
                            conditional(lw, cx, info, k, open)
                        }
                    },
                )?;
                ConstInit::Fn(g)
            }
        };
        if !cx.locals.is_empty() {
            cx = context(lw, flow, info, Types::UNIT)?;
        }
        let id = ConstId(lw.m.consts.len() as u32);
        let mut entry = ConstDef::new(name, ty, span, flow, init);
        entry.kind = ConstKind::Clock;
        entry.clock_expr = Some(key.1);
        entry.on_path = !k.cond.compile_time();
        table(lw, &mut entry, replicas);
        lw.m.consts.push(entry);
        let value = Expr::new(ty, span, ExprKind::Const(id));
        if open.is_none()
            && let Some(i) = k.binding
        {
            super::super::body::bind_clock(lw, &mut cx, info.let_at(i).pat, value)?;
        }
        lw.clock_consts.insert(key, id);
    }
    // Of the parts, after the constants their leaves are.
    let mut roots: Vec<(u32, ExprId)> = info.folds.of.iter().map(|(&e, &r)| (r, e)).collect();
    roots.sort_unstable();
    for (r, e) in roots {
        let span = cx.ast.expr(e).span;
        let fold = super::never::constant(lw, &mut cx, (flow, info, base), r, span)?;
        if info.node_of.get(&e).is_some_and(|&id| matches!(info.node(id).kind, PlanKind::Instance { .. })) {
            parts.push((e, fold));
        }
    }
    lower_distances(lw, flow, info, base)?;
    Ok(parts)
}

// A delay is never a match. Its entry 1 holds the pair (k, f), shared by specializations.
fn distance_key(flow: DefId, e: ExprId) -> (DefId, ExprId, usize) {
    (flow, e, 1)
}

/// Lower each distance after any constants it reads.
fn lower_distances<'a>(lw: &mut Lowerer<'a>, flow: DefId, info: &'a FlowInfo, base: &str) -> R<()> {
    for (i, node) in info.nodes.iter().enumerate() {
        let PlanKind::Vdelay { split: VdelaySplit::Const, ty, d, .. } = node.kind else { continue };
        let key = distance_key(flow, node.expr);
        if lw.clock_consts.contains_key(&key) {
            continue;
        }
        let span = node.span;
        let name = generated_name(base, &format!("vd{i}"));
        let t = lw.core_ty(ty, &[], span)?;
        let pair = lw.ty(TyKind::Tuple(vec![Types::U32, t].into()));
        let g = clock_init(lw, key, &name, span);
        let replicas =
            lw.clock_consts.get(&(flow, d, 0)).map(|&id| lw.m.const_(id).replicas.clone()).unwrap_or_default();
        lw.init_body(
            g,
            pair,
            &replicas,
            |lw| context(lw, flow, info, pair),
            |lw, cx| {
                let mut stmts = Vec::new();
                let (k, f) = super::nodes::split_distance(lw, cx, &mut stmts, node)?;
                let value = Expr::new(pair, span, ExprKind::Tuple(vec![k, f]));
                Ok(Block { stmts, value: Some(Box::new(value)) })
            },
        )?;
        let id = ConstId(lw.m.consts.len() as u32);
        let mut entry = ConstDef::new(name, pair, span, flow, ConstInit::Fn(g));
        entry.kind = ConstKind::Clock;
        entry.clock_expr = Some(d);
        table(lw, &mut entry, replicas);
        lw.m.consts.push(entry);
        lw.clock_consts.insert(key, id);
    }
    Ok(())
}

pub(super) fn distance(lw: &Lowerer, cx: &FnCx, e: ExprId, span: Span) -> R<(Expr, Expr)> {
    let &id =
        lw.clock_consts.get(&distance_key(cx.def, e)).ok_or_else(|| internal(span, "missing constant distance"))?;
    let pair = read_id(&lw.m, cx, id, span)?;
    Ok((field(lw, pair.clone(), 0)?, field(lw, pair, 1)?))
}

/// Replace every potentially panicking read after evaluation, including
/// those in initializers and short-circuit operands. Only ever remove
/// effects from the normalized trees (V-10).
pub(in crate::lower) fn resolve(m: &mut Module) -> bool {
    use crate::walk::*;
    if !m.consts.iter().any(replicas::needs_resolution) {
        return false;
    }
    fn visit(c: ChildMut<'_>, defs: &[ConstDef], holes: &ReplicaHoles, unreachable: MsgId) {
        let each = &mut |c| visit(c, defs, holes, unreachable);
        match c {
            ChildMut::Block(b, ..) => block_children_mut(b, Role::Read, &mut |p| match p {
                PartMut::Stmt(s) => stmt_children_mut(s, each),
                PartMut::Value(v, _) => each(ChildMut::Expr(v, Eval::Always, Role::Read)),
            }),
            ChildMut::Place(p, role) => place_children_mut(p, role, each),
            ChildMut::Expr(e, ..) => {
                if replicas::resolve(e, defs, holes, unreachable) {
                    return;
                }
                let ExprKind::ConstOnPath(id) = e.kind else { return expr_children_mut(e, each) };
                let panic = |msg, origin| ExprKind::Panic { msg, origin, shown: Vec::new() };
                e.kind = match defs[id.0 as usize].outcome() {
                    Some(Outcome::Value(_)) => ExprKind::Const(id),
                    Some(Outcome::Deferred(d)) => {
                        e.span = d.at;
                        panic(d.msg, d.origin)
                    }
                    Some(Outcome::Skipped) => panic(unreachable, PanicOrigin::Panic),
                    _ => onsa_diag::internal::bug(Some(e.span), "unresolved clock constant"),
                };
            }
        }
    }
    let unreachable = MsgId(m.messages.len() as u32);
    m.messages.push("unreachable".into());
    for b in m.fns.iter_mut().filter_map(|f| f.body.as_mut()) {
        visit(ChildMut::Block(b, Scope::Opens, Eval::Always), &m.consts, &m.values.holes, unreachable);
    }
    true
}
