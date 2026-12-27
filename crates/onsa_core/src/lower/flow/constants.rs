//! Constants of one flow (§11.3). The plan gives their names' order.
//! A delayed read may precede the let it reads, so make all the lets
//! first. Each let itself reads earlier lets only.

use super::super::body::{arm_test, pat_bind};
use super::super::build::{bool_lit, name_once};
use super::*;
use onsa_sema::flow::{Cond, FlowConst, FlowStep};
use onsa_syntax::ast::ExprKind as AK;

pub(in crate::lower) fn read(lw: &Lowerer, flow: DefId, e: ExprId, span: Span) -> Option<Expr> {
    let &id = lw.clock_consts.get(&(flow, e, 0))?;
    Some(read_id(&lw.m, id, span))
}

fn read_id(m: &Module, id: ConstId, span: Span) -> Expr {
    let c = m.const_(id);
    Expr::new(c.ty, span, if c.on_path { ExprKind::ConstOnPath(id) } else { ExprKind::Const(id) })
}

/// Keep source numbers, but move the guards of a match~ immediately
/// before its choice. Its bodies alone use the bindings of the choice.
fn ordered(info: &FlowInfo) -> Vec<(usize, &FlowConst)> {
    let entries = info.konsts.iter().enumerate();
    let mut guards: HashMap<_, Vec<_>> =
        entries.clone().filter_map(|(_, k)| Some((k.choice.as_ref()?.0, Vec::new()))).collect();
    let mut out: Vec<_> = entries.clone().filter(|(_, k)| k.binding.is_some()).collect();
    let mut rest = Vec::new();
    'part: for (n, k) in entries.filter(|(_, k)| k.binding.is_none()) {
        for step in &k.path {
            if let FlowStep::Arm { head, guard: true, .. } = step
                && let Some(group) = guards.get_mut(head)
            {
                group.push((n, k));
                continue 'part;
            }
        }
        rest.push((n, k));
    }
    for (n, k) in rest {
        if let Some((head, ..)) = &k.choice {
            out.append(guards.get_mut(head).unwrap());
        }
        out.push((n, k));
    }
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
    for (n, k) in ordered(info) {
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
        && let Some(never) = super::never::read(lw, cx.def, info, k.expr, cx.ast.expr(k.expr).span)?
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
            let test = read_id(&lw.m, id, span);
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

pub(super) fn lower<'a>(lw: &mut Lowerer<'a>, flow: DefId, info: &'a FlowInfo, base: &str) -> R<()> {
    if info.konsts.is_empty()
        && info.folds.of.is_empty()
        && !info.nodes.iter().any(|n| matches!(n.kind, PlanKind::Vdelay { split: VdelaySplit::Const, .. }))
    {
        return Ok(());
    }
    let mut cx = context(lw, flow, info, Types::UNIT)?;
    for (n, k, open) in plan(info, cx.ast) {
        let e = k.expr;
        let key = match open {
            Some(o) => (flow, o.head, o.index),
            None => (flow, k.choice.as_ref().map_or(e, |c| c.0), 0),
        };
        // S-67: an item retried with a hole keeps all completed entries.
        let done = match &k.choice {
            Some((_, _, reads)) => reads.first().is_some_and(|b| lw.clock_locals.contains_key(&(flow, b.0))),
            None => lw.clock_consts.contains_key(&key),
        };
        if done {
            continue;
        }
        let span = cx.ast.expr(open.map_or(e, |o| o.head)).span;
        let ty = if open.is_some() {
            Types::BOOL
        } else if let Some((_, _, reads)) = &k.choice {
            let mut parts = Vec::with_capacity(reads.len());
            for b in reads {
                parts.push(lw.core_ty(info.body.locals[b.0 as usize].ty, &[], span)?);
            }
            if let [t] = parts.as_slice() { *t } else { lw.ty(TyKind::Tuple(parts.into())) }
        } else {
            lw.core_ty(cx.value_ty(e)?, &[], span)?
        };
        let name = match open {
            Some(o) => generated_name(base, &format!("k{n}_open{}_{}", o.depth, o.index)),
            None => generated_name(base, &format!("k{n}")),
        };
        let never = info.never_of(e).filter(|_| open.is_none() && k.choice.is_none());
        if let Some(r) = never {
            super::never::constant(lw, &mut cx, (flow, info, base), r, span)?;
        }
        cx.ret = ty;
        cx.placeholder = false;
        let plain = k.choice.is_none() && k.cond == Cond::None && never.is_none();
        let trial = if plain { lw.try_initializer(&mut cx, e)? } else { None };
        let init = match trial {
            Some(v) => ConstInit::Expr(v),
            None => {
                let g = clock_init(lw, key, &name, span);
                lw.init_body(
                    g,
                    ty,
                    |lw| context(lw, flow, info, ty),
                    |lw, cx| {
                        let Some((m, upto, ref reads)) = k.choice else {
                            if !plain {
                                return conditional(lw, cx, info, k, open);
                            }
                            return super::super::body::lower_fn_body(lw, cx, e);
                        };
                        let mut stmts = Vec::new();
                        let pick = branches::Pick { upto, eval: upto, write: false };
                        branches::choose(lw, cx, m, pick, branches::At::Clock(reads, info), &mut stmts)?;
                        let slots = cx.clock_bindings.as_ref().unwrap();
                        let mut parts = Vec::with_capacity(reads.len());
                        for b in reads {
                            let slot = slots.get(&b.0).ok_or_else(|| internal(span, "missing clock binding"))?;
                            parts.push(local_expr(cx, *slot, span));
                        }
                        let value = if parts.len() == 1 {
                            parts.remove(0)
                        } else {
                            Expr::new(ty, span, ExprKind::Tuple(parts))
                        };
                        Ok(Block { stmts, value: Some(Box::new(value)) })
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
        entry.on_path = !k.cond.compile_time();
        lw.m.consts.push(entry);
        let value = Expr::new(ty, span, ExprKind::Const(id));
        if let Some((_, _, reads)) = &k.choice {
            // The choice supplies bindings, never the value of the match itself.
            for (i, b) in reads.iter().enumerate() {
                let part = if reads.len() == 1 { value.clone() } else { field(lw, value.clone(), i as u32)? };
                lw.clock_locals.insert((flow, b.0), part);
            }
            continue;
        }
        if let Some(i) = k.binding {
            super::super::body::bind_clock(lw, &mut cx, info.lets[i].pat, value)?;
        }
        lw.clock_consts.insert(key, id);
    }
    // Of the parts, after the constants their leaves are.
    let mut roots: Vec<(u32, ExprId)> = info.folds.of.iter().map(|(&e, &r)| (r, e)).collect();
    roots.sort_unstable();
    for (r, e) in roots {
        let span = cx.ast.expr(e).span;
        super::never::constant(lw, &mut cx, (flow, info, base), r, span)?;
    }
    lower_distances(lw, flow, info, base)
}

// A delay is never a match. Its entry 1 holds the pair (k, f), shared by specializations.
fn distance_key(flow: DefId, e: ExprId) -> (DefId, ExprId, usize) {
    (flow, e, 1)
}

/// Lower each distance after any constants it reads.
fn lower_distances<'a>(lw: &mut Lowerer<'a>, flow: DefId, info: &'a FlowInfo, base: &str) -> R<()> {
    for (i, node) in info.nodes.iter().enumerate() {
        let PlanKind::Vdelay { split: VdelaySplit::Const, ty, .. } = node.kind else { continue };
        let key = distance_key(flow, node.expr);
        if lw.clock_consts.contains_key(&key) {
            continue;
        }
        let span = node.span;
        let name = generated_name(base, &format!("vd{i}"));
        let t = lw.core_ty(ty, &[], span)?;
        let pair = lw.ty(TyKind::Tuple(vec![Types::U32, t].into()));
        let g = clock_init(lw, key, &name, span);
        lw.init_body(
            g,
            pair,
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
        lw.m.consts.push(entry);
        lw.clock_consts.insert(key, id);
    }
    Ok(())
}

pub(super) fn distance(lw: &Lowerer, flow: DefId, e: ExprId, span: Span) -> R<(Expr, Expr)> {
    let &id = lw.clock_consts.get(&distance_key(flow, e)).ok_or_else(|| internal(span, "missing constant distance"))?;
    let pair = read_id(&lw.m, id, span);
    Ok((field(lw, pair.clone(), 0)?, field(lw, pair, 1)?))
}

/// Replace every potentially panicking read after evaluation, including
/// those in initializers and short-circuit operands. Only ever remove
/// effects from the normalized trees (V-10).
pub(in crate::lower) fn resolve(m: &mut Module) -> bool {
    use crate::walk::*;
    if !m.consts.iter().any(|c| c.on_path) {
        return false;
    }
    fn visit(c: ChildMut<'_>, defs: &[ConstDef], unreachable: MsgId) {
        let each = &mut |c| visit(c, defs, unreachable);
        match c {
            ChildMut::Block(b, ..) => block_children_mut(b, Role::Read, &mut |p| match p {
                PartMut::Stmt(s) => stmt_children_mut(s, each),
                PartMut::Value(v, _) => each(ChildMut::Expr(v, Eval::Always, Role::Read)),
            }),
            ChildMut::Place(p, role) => place_children_mut(p, role, each),
            ChildMut::Expr(e, ..) => {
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
        visit(ChildMut::Block(b, Scope::Opens, Eval::Always), &m.consts, unreachable);
    }
    true
}
