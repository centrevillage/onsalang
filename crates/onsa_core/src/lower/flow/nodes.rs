//! The on-demand value of a stateful node, `sample_rate()` or `par` while
//! an expression of the flow body is lowered (called from the lowering of
//! bodies).

use super::*;

/// On-demand value of a stateful node, `sample_rate()` or `par` while an
/// expression of the flow body is lowered. `None`: not a flow construct.
pub(crate) fn lower_flow_expr(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId) -> R<Option<Expr>> {
    let span = cx.ast.expr(e).span;
    let (stage, info, id, state) = {
        let f = cx.flow.as_ref().expect("flow context");
        if let Some(v) = f.now.expr_override.get(&e) {
            return Ok(Some(v.clone()));
        }
        if let Some(v) = super::constants::read(lw, cx, e, span)? {
            // Only the value was replaced. Statements still run in order.
            let mut stmts = Vec::new();
            if f.info.has_inner_lets() && f.info.contains_statement(span) {
                let (s, state) = super::branches::here(cx, span)?;
                super::hoist::children(lw, cx, f.info, e, s, &state, &mut stmts)?;
            }
            return Ok(Some(after(stmts, v)));
        }
        if f.sample_rate_calls.contains(&e) {
            return Ok(Some(f.now.sample_rate.clone()));
        }
        // A hoisted subexpression of an earlier stage: its field (§11.3), of
        // the owning `let`, output or replica (S-1582);
        // `sample_tick()` of a slower tick too (S-1210). Before it, the work
        // of this stage in it ([`super::hoist::work`]).
        if let Some(h) = f.info.hoist_of(e).filter(|&h| f.info.hoist(h).stage < f.now.stage) {
            let v = super::hoist::hoist_field(lw, cx, h, span)?;
            super::hoist::record(lw, h, span, false)?;
            let mut stmts = Vec::new();
            super::hoist::walk(lw, cx, e, &mut stmts)?;
            return Ok(Some(after(stmts, v)));
        }
        // The time of the root its caller passes to the function (§11.4,
        // S-1129 (1)), at every stage.
        if f.sample_tick_calls.contains(&e) {
            let t = f.now.time.first().cloned();
            return t.map(Some).ok_or_else(|| internal(span, "`sample_tick()` in a function with no time"));
        }
        let Some(&id) = f.info.node_of.get(&e) else {
            // A modifier of a chain is the output of its head (§11.9).
            let Some(&receiver) = f.info.modifiers.get(&e) else { return Ok(None) };
            return lower_expr(lw, cx, receiver).map(Some);
        };
        let state = f.now.scopes.last().ok_or_else(|| internal(span, "node outside a state scope"))?.state.clone();
        (f.now.stage, f.info, id, state)
    };
    let name = &info.node(id).path;
    // A node is read in the function of the stage the plan gives it, a
    // `par` where its body is.
    let outside = || internal(span, format!("`{name}` evaluated outside the function of its tick"));
    let mut stmts = Vec::new();
    let value = match &info.node(id).kind {
        PlanKind::Prev { .. } | PlanKind::Delay { .. } | PlanKind::Vdelay { .. } => {
            let n = info.node(id);
            let arg = n.kind.stored().filter(|_| info.node_stage(id) == Some(stage)).ok_or_else(outside)?;
            // At the end of the stage, done where the delay is written.
            if !cx.flow.as_ref().expect("flow context").now.saving {
                super::hoist::walk(lw, cx, arg, &mut stmts)?;
                saved_reads(lw, cx, &mut stmts, &info.node(id).saved, (name, info.node(id).owner))?;
            }
            // Of a chain, read by the ops of its entry (§11.10).
            if !n.chained_delay() {
                delay_value(lw, cx, &mut stmts, &state, id)?
            } else {
                let v = super::chain::entry(lw, cx, &mut stmts, id, &state)?;
                super::chain::opened(lw, cx, &mut stmts, id)?;
                v.ok_or_else(|| internal(span, format!("`{name}` read of an entry of no value")))?
            }
        }
        PlanKind::Instance { .. } => {
            let v = instance(lw, cx, &mut stmts, id, false)?.ok_or_else(outside)?;
            return Ok(Some(after(stmts, v)));
        }
        PlanKind::Par { body, .. } => {
            let ty = lw.core_ty(cx.info.expr_types[&e], &[], span)?;
            Replicas::build(lw, cx, (id, &state, span, ty), |lw, cx| lower_expr(lw, cx, *body))?
        }
    };
    // Memoise in a temporary: later references (end-of-tick stores) read the
    // same value.
    let result = if matches!(value.kind, ExprKind::Local(_)) {
        value
    } else {
        let tmp = cx.temp(name, value.ty);
        stmts.push(stmt(span, StmtKind::Let(tmp, value)));
        local_expr(cx, tmp, span)
    };
    cx.flow.as_mut().unwrap().now.expr_override.insert(e, result.clone());
    let ty = result.ty;
    Ok(Some(Expr::new(ty, span, ExprKind::Block(Block { stmts, value: Some(Box::new(result)) }))))
}

/// The field to build a single binding in, if any. A `par` lowered here
/// must memoise the same place (field or local) as the binding.
pub(crate) fn made_in(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (pat, init): (onsa_syntax::ast::PatId, ExprId),
    v: &mut Expr,
) -> R<Option<Expr>> {
    let bind = matches!(cx.ast.pat(pat).kind, onsa_syntax::ast::PatKind::Bind(_));
    let (Some(f), Some(&l), true) = (cx.flow.as_mut(), cx.info.pat_locals.get(&pat), bind) else { return Ok(None) };
    let dst = f.let_field(lw, l, v)?;
    build_in(&mut f.now, init, v, LocalId(l.0), dst.as_ref());
    Ok(dst)
}

/// `{ …; let t = build …; t }` ([`lower_flow_expr`]): make the `Build`
/// in the binding without a copy (§12.7, R-565).
fn build_in(now: &mut StageCx, init: ExprId, v: &mut Expr, l: LocalId, dst: Option<&Expr>) {
    let ExprKind::Block(b) = &mut v.kind else { return };
    let (Some(Expr { kind: ExprKind::Local(t), span, ty }), Some(Stmt { kind: StmtKind::Let(u, x), .. })) =
        (b.value.as_deref(), b.stmts.last())
    else {
        return;
    };
    let memo = now.expr_override.get(&init).is_some_and(|m| matches!(m.kind, ExprKind::Local(m) if m == *t));
    if !memo || u != t || !matches!(x.kind, ExprKind::Build { .. }) {
        return;
    }
    now.expr_override.insert(init, dst.cloned().unwrap_or_else(|| Expr::new(*ty, *span, ExprKind::Local(l))));
    if let Some(Stmt { kind: StmtKind::Let(_, x), .. }) = b.stmts.pop() {
        b.value = Some(Box::new(x));
    }
}

/// The work of the instance `id` in the function of the stage (§11.3,
/// S-1233), lowered where it is first reached, once: its arguments and its
/// conditions, then its `init`, its `ctl` or the ops of its entry
/// ([`super::chain::entry`]); then its value, of one read in the function
/// (of a chain that deals, the array of its outermost boundary that deals,
/// §11.9). `early`: in the first argument of a delay, whose store reads the
/// value at the end of the stage.
pub(super) fn instance(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    out: &mut Vec<Stmt>,
    id: NodeId,
    early: bool,
) -> R<Option<Expr>> {
    let now = &cx.flow.as_ref().expect("flow context").now;
    if let Some(v) = now.done.get(&id) {
        return Ok(v.clone());
    }
    let info = cx.flow.as_ref().expect("flow context").info;
    let (n, span) = (info.node(id), cx.ast.expr(info.node(id).expr).span);
    if info.gone(id) {
        if matches!(now.stage, ClockStage::Init | ClockStage::Param) {
            return Ok(None);
        }
        let ty = lw.core_ty(cx.info.expr_types[&n.expr], &[], span)?;
        let kind = ExprKind::Panic { msg: lw.msg("unreachable"), origin: PanicOrigin::Untaken, shown: Vec::new() };
        return Ok(Some(Expr::new(ty, span, kind)));
    }
    let (stage, state) = super::branches::here(cx, span)?;
    let value = match stage {
        // Of a part whose branch is never taken, none (§11.5, S-1555): its arguments neither.
        ClockStage::Init | ClockStage::Param => {
            let mut own = Vec::new();
            super::phases::own_stage(lw, cx, &mut own, id, &state)?;
            super::never::wrap(lw, cx, n.expr, own, out)?;
            None
        }
        ClockStage::Event(_) | ClockStage::Tick(_) => {
            let made = super::chain::entry(lw, cx, out, id, &state)?;
            let source = cx.flow.as_ref().expect("flow context").now.source.clone();
            match n.read {
                _ if info.node_stage(id) != Some(stage) => None,
                // The event, whose stage alone reads the call that gives it (§11.11).
                _ if source.is_some() => source,
                Read::Array(b) => Some(super::chain::dealt(lw, cx, out, id, &state, b, span)?),
                // Read where the stage of its callee that makes the output runs (S-1088).
                Read::Run => {
                    Some(made.ok_or_else(|| internal(span, format!("`{}` read of an entry of no value", n.path)))?)
                }
            }
        }
    };
    let value = match value {
        Some(v) if early => Some(keep(cx, out, (&n.path, n.owner), v, &mut lw.m.tys)?),
        Some(v) if !matches!(v.kind, ExprKind::Local(_)) => {
            let tmp = cx.temp(&n.path, v.ty);
            out.push(stmt(span, StmtKind::Let(tmp, v)));
            Some(local_expr(cx, tmp, span))
        }
        v => v,
    };
    cx.flow.as_mut().unwrap().now.done.insert(id, value.clone());
    Ok(value)
}

/// The work of the stage where the delay `id` is written and not read (§11.3,
/// S-1233): that in its first argument, its `d` and, in `init`, its `init`
/// (S-1242); of one in the first argument of a delay, read by the store of
/// that at the end of the stage, the conditions of its chain (S-1241). At
/// the end, one walked (`StageCx::walked`), which its own store does not walk.
pub(super) fn delay_work(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, id: NodeId) -> R<()> {
    let now = &cx.flow.as_ref().expect("flow context").now;
    let (info, stage, saving) = (cx.flow.as_ref().expect("flow context").info, now.stage, now.saving);
    let n = info.node(id);
    if let Some(arg) = n.kind.stored() {
        if saving {
            cx.flow.as_mut().expect("flow context").now.walked.insert(id);
        }
        super::hoist::walk(lw, cx, arg, out)?;
        if info.node_stage(id) == Some(stage) {
            saved_reads(lw, cx, out, &n.saved, (&n.path, n.owner))?;
        }
    }
    if let PlanKind::Vdelay { d, split, .. } = n.kind {
        if split == VdelaySplit::Keep(stage) && info.late.contains(&d) == saving {
            let span = cx.ast.expr(n.expr).span;
            let state = super::branches::here(cx, span)?.1;
            let (k, f) = split_distance(lw, cx, out, n)?;
            for (part, value) in [(Part::K, k), (Part::F, f)] {
                assign(out, &sfield(lw, info, &state, FieldOf::Node(id, part), span)?, value)?;
            }
        } else {
            super::hoist::walk(lw, cx, d, out)?;
        }
    }
    if stage == ClockStage::Init {
        super::phases::init_delay(lw, cx, out, id)?;
    }
    if saving || !n.chained_delay() {
        return Ok(());
    }
    // Its entry of a stage of a condition slower than it, or the conditions alone.
    if info.node_stage(id) != Some(stage) {
        if cx.flow.as_mut().unwrap().now.done.insert(id, None).is_none() {
            let state = super::branches::here(cx, cx.ast.expr(n.expr).span)?.1;
            super::chain::entry(lw, cx, out, id, &state)?;
        }
        return Ok(());
    }
    let read = super::chain::ports_read(lw, cx, id)?;
    for (at, cond) in (0u32..).zip(&n.chain).filter_map(|(at, m)| Some((at, m.cond?))) {
        // One its entry of another stage reads.
        if !read.contains(&Port::Cond(at)) {
            super::hoist::walk(lw, cx, cond, out)?;
            continue;
        }
        let v = lower_expr(lw, cx, cond)?;
        let v = keep(cx, out, (&n.path, n.owner), v, &mut lw.m.tys)?;
        cx.flow.as_mut().unwrap().now.expr_override.insert(cond, v);
    }
    super::chain::opened(lw, cx, out, id)
}

/// The reads `saved` of events in what the end of the stage evaluates, of the
/// delay or the hoisted part `of` by its path and its owner (S-1240, S-1249,
/// [`PlanNode::saved`]), as values of this place, after the work in it: each
/// once, where it is first reached, under no condition (a read of a field); of
/// a part in a `par` inside `of`, of each replica, in a loop over them.
pub(super) fn saved_reads(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    out: &mut Vec<Stmt>,
    saved: &[ExprId],
    of: (&str, Owner),
) -> R<()> {
    for &e in saved {
        if cx.flow.as_ref().expect("flow context").now.expr_override.contains_key(&e) {
            continue;
        }
        let info = cx.flow.as_ref().expect("flow context").info;
        let owner = info.hoist_of(e).map_or(of.1, |h| info.hoist(h).owner);
        let pars = info.around(owner).into_iter().skip(info.around(of.1).len()).collect::<Vec<_>>();
        let v = saved_read(lw, cx, out, e, &pars, (of.0, owner))?;
        cx.flow.as_mut().unwrap().now.expr_override.insert(e, v);
    }
    Ok(())
}

/// The read `e` of [`saved_reads`] in the `par`s `pars` (the outermost
/// first) of the scope it is lowered in, each a loop of its replicas.
fn saved_read(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    out: &mut Vec<Stmt>,
    e: ExprId,
    pars: &[NodeId],
    of: (&str, Owner),
) -> R<Expr> {
    let span = cx.ast.expr(e).span;
    let Some((&p, inner)) = pars.split_first() else {
        let v = lower_expr(lw, cx, e)?;
        return keep(cx, out, of, v, &mut lw.m.tys);
    };
    let state = super::branches::here(cx, span)?.1;
    Replicas::scoped(lw, cx, (p, &state, span), out, |lw, cx, _, _, body| saved_read(lw, cx, body, e, inner, of))
}

/// `v`, made in the scope of `owner` for `name`, as a value the end of the
/// stage reads: a `let` ([`super::chain::hold`]); in a `par`, whose loop ends
/// before, or under the conditions of a branch (§11.5), whose block ends
/// before, the element of the replica of a local of the function.
fn keep(cx: &mut FnCx, out: &mut Vec<Stmt>, (name, owner): (&str, Owner), v: Expr, tys: &mut Types) -> R<Expr> {
    let f = cx.flow.as_ref().expect("flow context");
    let pars = f.info.around(owner);
    if pars.is_empty() && f.now.guards != Some(true) {
        return Ok(super::chain::hold(cx, out, v, name));
    }
    headed(cx, out, (name, &pars), v, tys)
}

/// The value `v` of the condition, the scrutinee or the guard `c` of a
/// choice that holds the work of a part (§11.5) in the work of a stage, which
/// its lowering at the end of the stage reads, not evaluated again (§11.3:
/// the choice is made once where it is written): a local of the head of the
/// function, of each replica of the `par`s around `c`.
pub(super) fn chosen_once(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, c: ExprId, v: Expr) -> R<Expr> {
    let f = cx.flow.as_ref().expect("flow context");
    // A let built in its own field by let_field already lasts through
    // the end of this stage, including in each replica (R-709).
    let v = if let Some(&onsa_sema::body::Target::Local(l)) = cx.info.targets.get(&c)
        && f.info.own_stage(l) == Some(f.now.stage)
        && f.info.kept_field(l) == Some(FieldOf::Let(l))
        && f.now.local_override.contains_key(&l.0)
    {
        v
    } else {
        let pars = f.info.around(f.info.par_around(cx.ast, c));
        headed(cx, out, ("__chosen", &pars), v, &mut lw.m.tys)?
    };
    cx.flow.as_mut().expect("flow context").now.expr_override.insert(c, v.clone());
    Ok(v)
}

/// The delay store runs after the binding's block, in a separate
/// loop over the same replicas (§11.2–3).
pub(crate) fn save_inner(lw: &mut Lowerer, cx: &mut FnCx, l: &onsa_sema::flow::FlowLet, out: &mut Vec<Stmt>) -> R<()> {
    let f = cx.flow.as_ref().expect("flow context");
    let (info, stage) = (f.info, f.now.stage);
    for &id in &l.locals {
        if let Some(pars) = info.saved_pars(id, stage) {
            let now = &cx.flow.as_ref().unwrap().now;
            let x = now.local_override.get(&id.0).cloned().unwrap_or_else(|| local_expr(cx, LocalId(id.0), l.span));
            let v = headed(cx, out, ("let", pars), x, &mut lw.m.tys)?;
            cx.flow.as_mut().unwrap().now.saved.insert(id.0, v);
        }
    }
    Ok(())
}

/// [`keep`] in a local of the head of the function.
fn headed(cx: &mut FnCx, out: &mut Vec<Stmt>, (name, pars): (&str, &[NodeId]), v: Expr, tys: &mut Types) -> R<Expr> {
    let mut head = Vec::new();
    let place = replicas_place(cx, &mut head, (&format!("__early.{name}"), v.ty), pars, v.span, tys)?;
    cx.flow.as_mut().unwrap().now.heads.append(&mut head);
    assign(out, &place, v)?;
    Ok(place)
}

/// The value of the delay `id` in the scope of the state `s` (§11.4): the field of
/// `prev`, `buf[w]` of `delay`, the read side of `vdelay` ([`vdelay_read`]).
pub(super) fn delay_value(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, s: &Expr, id: NodeId) -> R<Expr> {
    let info = cx.flow.as_ref().expect("flow context").info;
    let span = cx.ast.expr(info.node(id).expr).span;
    let at = |p| FieldOf::Node(id, p);
    match &info.node(id).kind {
        PlanKind::Prev { .. } => sfield(lw, info, s, at(Part::Own), span),
        PlanKind::Delay { .. } => {
            let buf = sfield(lw, info, s, at(Part::Buf), span)?;
            index(buf, sfield(lw, info, s, at(Part::W), span)?, &lw.m.tys)
        }
        PlanKind::Vdelay { split, .. } => vdelay_read(lw, cx, out, s, id, *split, span),
        PlanKind::Instance { .. } | PlanKind::Par { .. } => Err(internal(span, "the value of no delay")),
    }
}

/// The same §11.4 operations in a constant initializer, at init/param or at the read.
pub(super) fn split_distance(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    stmts: &mut Vec<Stmt>,
    node: &PlanNode,
) -> R<(Expr, Expr)> {
    let (name, span) = (&node.path, cx.ast.expr(node.expr).span);
    let PlanKind::Vdelay { d, max, ty, .. } = node.kind else { return Err(internal(span, "no variable delay")) };
    let t = lw.core_ty(ty, &[], span)?;
    let TyKind::Float(kind) = *lw.m.tys.kind(t) else { return Err(internal(span, "vdelay on a non-float")) };
    let mut let_ = |cx: &mut FnCx, n: &str, v: Expr| -> Expr {
        let l = cx.temp(&format!("{name}.{n}"), v.ty);
        stmts.push(stmt(span, StmtKind::Let(l, v)));
        local_expr(cx, l, span)
    };
    let d_e = lower_expr(lw, cx, d)?;
    let d_e = let_(cx, "d", d_e);
    let one = float_lit(t, 1.0, span, &lw.m.tys)?;
    let maxf = float_lit(t, max as f64, span, &lw.m.tys)?;
    // dc = if d >= 1.0 { if d <= MAX { d } else { MAX } } else { 1.0 }   (NaN -> 1.0)
    let inner = Expr::new(
        t,
        span,
        ExprKind::IfExpr {
            cond: Box::new(cmp(CmpOp::Le, d_e.clone(), maxf.clone())),
            then: Block { stmts: Vec::new(), value: Some(Box::new(d_e.clone())) },
            else_: Block { stmts: Vec::new(), value: Some(Box::new(maxf)) },
        },
    );
    let dc = Expr::new(
        t,
        span,
        ExprKind::IfExpr {
            cond: Box::new(cmp(CmpOp::Ge, d_e.clone(), one.clone())),
            then: Block { stmts: Vec::new(), value: Some(Box::new(inner)) },
            else_: Block { stmts: Vec::new(), value: Some(Box::new(one.clone())) },
        },
    );
    let dc = let_(cx, "dc", dc);
    // k = U32.trunc(dc)
    let k = Expr::new(
        Types::U32,
        span,
        ExprKind::Prim {
            prim: Prim::TruncToInt { from: kind, to: IntKind::U32, sat: false },
            args: vec![borrow(dc.clone())],
        },
    );
    let k = let_(cx, "k", k);
    // f = dc - T.from(k)
    let kf = Expr::new(
        t,
        span,
        ExprKind::Prim { prim: Prim::IntToFloat { from: IntKind::U32, to: kind }, args: vec![borrow(k.clone())] },
    );
    let f = let_(cx, "f", checked_binary(BinOp::Sub, dc, kf));
    Ok((k, f))
}

/// The read side of `vdelay` (§11.4), in the fixed operation order.
fn vdelay_read(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    stmts: &mut Vec<Stmt>,
    state: &Expr,
    id: NodeId,
    split: VdelaySplit,
    span: Span,
) -> R<Expr> {
    let info = cx.flow.as_ref().expect("flow context").info;
    let node = info.node(id);
    let name = &node.path;
    let (k, f) = match split {
        VdelaySplit::Read => split_distance(lw, cx, stmts, node)?,
        VdelaySplit::Keep(_) => {
            let get = |p| sfield(lw, info, state, FieldOf::Node(id, p), span);
            (get(Part::K)?, get(Part::F)?)
        }
        VdelaySplit::Const => super::constants::distance(lw, cx, node.expr, span)?,
    };
    let one = float_lit(f.ty, 1.0, span, &lw.m.tys)?;
    let len = ring_len(&node.kind, span)?;
    let mut let_ = |cx: &mut FnCx, n: &str, v: Expr| -> Expr {
        let l = cx.temp(&format!("{name}.{n}"), v.ty);
        stmts.push(stmt(span, StmtKind::Let(l, v)));
        local_expr(cx, l, span)
    };
    let buf = sfield(lw, info, state, FieldOf::Node(id, Part::Buf), span)?;
    let w = sfield(lw, info, state, FieldOf::Node(id, Part::W), span)?;
    // a = buf[(w + L - k) % L]; b = buf[(w + L - k - 1) % L]
    // w < L and 1 <= k <= L - 1 give wlk >= 1 and w + L <= 2L - 1, which fits U32 for L <= 2^31.
    let offset = |op, lhs: Expr, rhs| {
        let span = lhs.span;
        if len <= 1 << 31 { wrapping_binary(op, lhs, rhs, span) } else { checked_binary(op, lhs, rhs) }
    };
    let wlk = offset(BinOp::Sub, offset(BinOp::Add, w, u32_lit(span, len)), k);
    let wlk = let_(cx, "wlk", wlk);
    let a = index(buf.clone(), checked_binary(BinOp::Rem, wlk.clone(), u32_lit(span, len)), &lw.m.tys)?;
    let a = let_(cx, "a", a);
    let b = index(
        buf,
        checked_binary(BinOp::Rem, offset(BinOp::Sub, wlk, u32_lit(span, 1)), u32_lit(span, len)),
        &lw.m.tys,
    )?;
    let b = let_(cx, "b", b);
    // y = ((1.0 - f) * a) + (f * b)
    let y = checked_binary(
        BinOp::Add,
        checked_binary(BinOp::Mul, checked_binary(BinOp::Sub, one, f.clone()), a),
        checked_binary(BinOp::Mul, f, b),
    );
    Ok(y)
}
