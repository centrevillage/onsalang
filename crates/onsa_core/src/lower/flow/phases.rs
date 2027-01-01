//! The phase functions of a flow (§11.4): `init`, `reset`, `ctl`, `tick`
//! and those of the slower ticks, each with the work of its nodes, and the
//! driver of the slower ticks ([`drive`]).

use super::*;
use crate::effects::steady;
use onsa_sema::flow::EventFrom;

/// `init([cfg], sample_rate) -> State`.
pub(super) fn gen_init<'b>(lw: &mut Lowerer<'b>, shape: &FlowShape, info: &'b FlowInfo, fns: &FlowFns) -> R<()> {
    let state_ty = lw.ty(TyKind::Struct(shape.state_ty));
    let mut g = Gen::new(lw, shape, info, ClockStage::Init, state_ty)?;
    let args = if shape.id.is_decl() {
        g.bind_member(lw, shape, FlowFn::Init)?
    } else {
        let mut args = Vec::new();
        if let Some(ty) = fns.config {
            args.push(g.param(FlowTy::Config.param_name().unwrap(), Mode::Borrow, lw.ty(TyKind::Struct(ty))));
        }
        args.push(g.param("sr", Mode::Borrow, Types::float(FloatKind::F32)));
        args
    };
    let [cfg @ .., sr] = &args[..] else {
        return Err(internal(g.span, "`init` with another number of parameters"));
    };
    // The local of the result, written field by field, with no `let`
    // (`ResultBy::Fields`, D-03). Probe values start unreadable (S-1524).
    let s = g.temp("s", state_ty);
    let span = g.span;
    g.flow().push_scope(s.clone());
    if let Some(probes) = lw.probes.get(&shape.state_ty) {
        for (signal, pair) in &probes.signals.clone() {
            let Ok((value, mark, _)) = *pair else { continue };
            let flag = field(lw, s.clone(), mark)?;
            assign(&mut g.stmts, &flag, crate::lower::derived::default_value(lw, flag.ty, span)?)?;
            if signal.stage.is_none() && info.signal_replicas(signal.local).is_empty() {
                let v = lw
                    .clock_locals
                    .get(&(shape.id.flow, signal.local.0))
                    .ok_or_else(|| internal(signal.span, "constant signal without a clock value"))?;
                g.write_probe(lw, &s, (value, mark), v.clone())?;
            }
        }
        // A constant can depend on fewer indices than its probe path.
        // Guarded constants are recorded where the statement is reached.
        for k in info.konsts.iter().filter_map(|c| c.binding) {
            let l = info.let_at(k);
            if info.replica_of_let(k).is_none() || info.guarded_constant(l.init) {
                continue;
            }
            let mut body = Vec::new();
            g.cx.flow.as_ref().unwrap().store_let(lw, &g.cx, l, span, &mut body)?;
            if !body.is_empty() {
                for p in info.around(Owner::Let(k as u32)).into_iter().rev() {
                    let inner = std::mem::take(&mut body);
                    Replicas::all(info, p, l.span)?.each(&mut body, span, inner);
                }
                g.stmts.extend(body);
            }
        }
    }
    g.flow().now.sample_rate = sr.clone();
    if info.stored(Kept::SampleRate) {
        let f = sfield(lw, info, &s, FieldOf::SampleRate, span)?;
        assign(&mut g.stmts, &f, sr.clone())?;
    }
    restart(lw, &mut g.cx, &mut g.stmts, &s)?;
    let flags = &mut |lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, id, s: &Expr| {
        node_flags(lw, cx, out, id, s)?;
        // Not initialized before an `init` under the conditions of a branch, which `reset` reads.
        match initialized(lw, cx, id, s)? {
            Some(f) => assign(out, &f, lit(Types::BOOL, f.span, Lit::Bool(false))),
            None => Ok(()),
        }
    };
    each_node(lw, &mut g.cx, &mut g.stmts, info.phase_nodes(None), &s, flags)?;
    if let [cfg] = cfg {
        g.inputs_from(lw, shape, info, cfg, &s)?;
    }
    g.state_overrides(lw, info, &s)?;
    g.stage_lets(lw, info, &s)?;
    end(lw, &mut g, info, &s)?;
    let poisoned = sfield(lw, info, &s, FieldOf::Poisoned, span)?;
    assign(&mut g.stmts, &poisoned, lit(Types::BOOL, span, Lit::Bool(false)))?;
    // S-27: the last store of `init`; a panic before it leaves the instance uninitialized.
    let initialized = sfield(lw, info, &s, FieldOf::Initialized, span)?;
    assign(&mut g.stmts, &initialized, lit(Types::BOOL, span, Lit::Bool(true)))?;
    // The state given (`owns::taken`): of a flow, it is Affine (§4.6), its
    // facts not read before its fields are known (`set_state_fields`).
    g.finish(lw, fns.init, state_ty, false, Some(crate::owns::taken(s, false)));
    Ok(())
}

/// The plan of the flow `cx` lowers.
fn plan<'b>(cx: &FnCx<'b>) -> &'b FlowInfo {
    cx.flow.as_ref().expect("flow context").info
}

/// The work of a phase function on one node, in the scope of the state
/// given ([`each_node`]).
type NodeWork<'f> = dyn FnMut(&mut Lowerer, &mut FnCx, &mut Vec<Stmt>, NodeId, &Expr) -> R<()> + 'f;

/// The stage of the function `cx` lowers.
fn stage(cx: &FnCx) -> ClockStage {
    cx.flow.as_ref().expect("flow context").now.stage
}

/// The work `f` of each of the nodes in source order, in
/// the scope of `state`; after the work of a `par` that holds state, its
/// children in a loop of its replicas, each in the scope of its element of
/// the state, if they have any.
fn each_node(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    out: &mut Vec<Stmt>,
    ids: &[NodeId],
    state: &Expr,
    f: &mut NodeWork,
) -> R<()> {
    let info = plan(cx);
    for &id in ids {
        if info.gone(id) {
            continue;
        }
        let n = info.node(id);
        let span = cx.ast.expr(n.expr).span;
        f(lw, cx, out, id, state)?;
        let PlanKind::Par { state: true, .. } = &n.kind else { continue };
        Replicas::scoped(lw, cx, (id, state, span), out, |lw, cx, _, elem, body| {
            each_node(lw, cx, body, info.phase_nodes(Some(id)), elem, f)
        })?;
    }
    Ok(())
}

/// The initialisation of the delay `id` (§11.4) where it is written, or at
/// the end of `init` of one of `FlowInfo::late`.
pub(super) fn init_delay(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, id: NodeId) -> R<()> {
    let info = plan(cx);
    let n = info.node(id);
    let (span, name, at) = (cx.ast.expr(n.expr).span, &n.path, |p| FieldOf::Node(id, p));
    let state = &super::branches::here(cx, span)?.1;
    let late = |i: &InitArg| matches!(i, InitArg::Init(e) if info.late.contains(e));
    match &n.kind {
        PlanKind::Prev { init, .. } | PlanKind::Delay { init, .. } | PlanKind::Vdelay { init, .. }
            if late(init) != cx.flow.as_ref().expect("flow context").now.saving => {}
        PlanKind::Prev { init, ty, .. } | PlanKind::Delay { init, ty, .. } | PlanKind::Vdelay { init, ty, .. } => {
            let t = lw.core_ty(*ty, &[], span)?;
            let mut v = init_value(lw, cx, init, t, span, lower_expr)?;
            if info.field(at(Part::Init)).is_some() {
                let saved = sfield(lw, info, state, at(Part::Init), span)?;
                if matches!(n.kind, PlanKind::Delay { .. }) && lw.m.tys.is_aggregate(t) {
                    // Build once in the field kept for reset, then fill the ring from it.
                    assign(out, &saved, v)?;
                    v = saved;
                } else {
                    v = init_named(cx, v, out, name, &mut lw.m);
                    assign(out, &saved, v.clone())?;
                }
            }
            if matches!(n.kind, PlanKind::Prev { .. }) {
                return assign(out, &sfield(lw, info, state, at(Part::Own), span)?, v);
            }
            let len = ring_len(&n.kind, span)?;
            let buf = sfield(lw, info, state, at(Part::Buf), span)?;
            let fill = Expr::new(buf.ty, span, ExprKind::Repeat { elem: Box::new(v), n: len });
            assign(out, &buf, fill)?;
            assign(out, &sfield(lw, info, state, at(Part::W), span)?, u32_lit(span, 0))?;
        }
        PlanKind::Instance { .. } | PlanKind::Par { .. } => return Err(internal(span, "the `init` of no delay")),
    }
    Ok(())
}

/// The value `v` of the `init` of the delay `name`, read more than once:
/// named ([`materialize`]), but a literal or a constant (`steady`), which
/// each read gives the same.
fn init_named(cx: &mut FnCx, v: Expr, out: &mut Vec<Stmt>, name: &str, m: &mut Module) -> Expr {
    if steady(&v) { v } else { materialize(cx, v, out, &format!("{name}.init"), m) }
}

/// The `init` or the `ctl` of the instance `id` in the function of that
/// stage (§11.4), with the `Config` or the `Params` of its arguments.
pub(super) fn own_stage(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, id: NodeId, state: &Expr) -> R<()> {
    let info = plan(cx);
    let n = info.node(id);
    let span = cx.ast.expr(n.expr).span;
    let PlanKind::Instance { callee, .. } = n.kind else { return Err(internal(span, "a stage of no instance")) };
    // W7-21 U1: a chain of a callee with no table (in error) has no entries.
    // A chain of an instance (`PlanNode::chained_delay` is of a delay).
    if !n.chain.is_empty() && n.entries.is_empty() {
        return Err(internal(span, "a chain of an instance with no entries"));
    }
    let sub = lw.ensure_flow(callee)?;
    let fields = super::chain::inputs_of(lw, cx, out, id, state)?;
    let st = sfield(lw, info, state, FieldOf::Node(id, Part::Own), span)?;
    let fields: Vec<_> = (0..).zip(fields).collect();
    let arg = |lw: &mut Lowerer, ty| Expr::new(lw.ty(TyKind::Struct(ty)), span, ExprKind::Struct { ty, fields });
    if stage(cx) == ClockStage::Param {
        let mut args = vec![inout(st)];
        args.extend(sub.params.map(|ty| borrow(arg(lw, ty))));
        expr_stmt(out, call(sub.ctl, Types::UNIT, span, args));
        return Ok(());
    }
    let sr = super::child_rate(&cx.flow.as_ref().expect("flow context").now.sample_rate, n, span, &lw.m.tys)?;
    let mut args = Vec::new();
    args.extend(sub.config.map(|ty| borrow(arg(lw, ty))));
    args.push(borrow(sr));
    let c = call(sub.init, lw.ty(TyKind::Struct(sub.state)), span, args);
    assign(out, &st, c)
}

/// The time of `init` and `reset` in the state `s` (§11.6, §11.9): the
/// counter of the phase and `_tick_hi` at 0, the one place that
/// writes it, then the fields written at a tick and read at a faster stage
/// at `T.default()` ([`defaults`]).
fn restart(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, s: &Expr) -> R<()> {
    let (info, span) = (plan(cx), s.span);
    if info.counts_time() {
        assign(out, &sfield(lw, info, s, FieldOf::Tick, span)?, u32_lit(span, 0))?;
    }
    if info.wide() {
        assign(out, &sfield(lw, info, s, FieldOf::TickHi, span)?, u32_lit(span, 0))?;
    }
    defaults(lw, cx, out, &info.fields, s, Keep::Hard)
}

/// The fields of `fields` of the struct `state` that start at
/// `T.default()` (§11.3, [`FlowInfo::starts_default`]) or the subset a
/// `reset_if~` sets back ([`FlowInfo::resets_default`]), set to it,
/// written so and not left to the zeroed state (a hand-written `Default`),
/// and those of the replicas of a `par` among them in a loop of them
/// (`FlowInfo::starts_default_in`).
fn defaults(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, fields: &[Field], state: &Expr, k: Keep) -> R<()> {
    let (info, span) = (plan(cx), state.span);
    let writes = match k {
        Keep::Hard => FlowInfo::starts_default,
        Keep::Kept => FlowInfo::resets_default,
    };
    for f in fields {
        if writes(info, f.of) {
            let place = sfield(lw, info, state, f.of, span)?;
            let v = crate::lower::derived::default_value(lw, place.ty, span)?;
            assign(out, &place, v)?;
        }
        let FieldOf::Node(id, Part::Own) = f.of else { continue };
        let PlanKind::Par { fields: inner, .. } = &info.node(id).kind else { continue };
        if !info.starts_default_in(id) {
            continue;
        }
        Replicas::scoped(lw, cx, (id, state, span), out, |lw, cx, _, elem, body| {
            defaults(lw, cx, body, inner, elem, k)
        })?;
    }
    Ok(())
}

/// `reset(inout s)`.
pub(super) fn gen_reset<'b>(lw: &mut Lowerer<'b>, shape: &FlowShape, info: &'b FlowInfo, fns: &FlowFns) -> R<()> {
    let mut g = Gen::new(lw, shape, info, ClockStage::Init, Types::UNIT)?;
    let span = g.span;
    let s = g.param("s", Mode::Inout, lw.ty(TyKind::Struct(fns.state)));
    g.flow().push_scope(s.clone());
    restart(lw, &mut g.cx, &mut g.stmts, &s)?;
    let work = &mut |lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, id, s: &Expr| {
        reset_node(lw, cx, out, id, s, Keep::Hard)
    };
    each_node(lw, &mut g.cx, &mut g.stmts, info.phase_nodes(None), &s, work)?;
    let poisoned = sfield(lw, info, &s, FieldOf::Poisoned, span)?;
    assign(&mut g.stmts, &poisoned, lit(Types::BOOL, span, Lit::Bool(false)))?;
    g.finish(lw, fns.reset, Types::UNIT, true, None);
    Ok(())
}

/// What a reset of an instance keeps (§11.9, §11.10): nothing (`reset`), or
/// its counters, slow values, arrays being dealt and the conditions and
/// counts of its guards (`reset_if~`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Keep {
    Hard,
    Kept,
}

/// `<flow>.__reset_kept(inout s)` of the flow `flow` (§11.10), made once when
/// a `.reset_if~` of an instance of it is first lowered: the fields of
/// [`FlowInfo::resets_default`] at `T.default()` and each node back to
/// its start ([`reset_node`] that keeps), of an instance its own (made
/// first, a tree of calls with no loop, E0817). No counter, no `_poisoned`.
pub(super) fn ensure_reset_kept(lw: &mut Lowerer, flow: FlowId, span: Span) -> R<FnId> {
    let fns = lw.ensure_flow(flow)?;
    if let Some(f) = fns.reset_kept {
        return Ok(f);
    }
    let a: &onsa_sema::Analysis = lw.a;
    let info = a.plan(flow).ok_or_else(|| internal(span, "an instance of no checked flow"))?;
    let at = a.def(flow.flow).span;
    let f = super::push_fn(lw, super::generated_name(&lw.plan_name(flow), "reset_kept"), true, at);
    lw.flow_fns.get_mut(&flow).ok_or_else(|| internal(at, "missing flow functions"))?.reset_kept = Some(f);
    let row =
        lw.m.flows.iter_mut().find(|m| m.fns.flow == flow).ok_or_else(|| internal(at, "missing flow metadata"))?;
    row.fns.reset_kept = Some(f);
    let mut g = Gen::of(lw, (flow.flow, at), info, ClockStage::Init, Types::UNIT)?;
    let s = g.param("s", Mode::Inout, lw.ty(TyKind::Struct(fns.state)));
    g.flow().push_scope(s.clone());
    defaults(lw, &mut g.cx, &mut g.stmts, &info.fields, &s, Keep::Kept)?;
    let work = &mut |lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, id, s: &Expr| {
        reset_node(lw, cx, out, id, s, Keep::Kept)
    };
    each_node(lw, &mut g.cx, &mut g.stmts, info.phase_nodes(None), &s, work)?;
    g.finish(lw, f, Types::UNIT, true, None);
    Ok(f)
}

/// A node back to its value after `init` (§11.4), from the copy of its
/// `init` value the state `s` keeps; of an instance by `k` ([`Keep`]), and
/// of `reset` the condition and the count of each guard of its chain.
pub(super) fn reset_node(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, id: NodeId, s: &Expr, k: Keep) -> R<()> {
    let info = plan(cx);
    let n = info.node(id);
    let (span, at) = (cx.ast.expr(n.expr).span, |p| FieldOf::Node(id, p));
    match &n.kind {
        PlanKind::Prev { init, ty, .. } => {
            let t = lw.core_ty(*ty, &[], span)?;
            let v = init_value(lw, cx, init, t, span, |lw, _, _| sfield(lw, info, s, at(Part::Init), span))?;
            assign(out, &sfield(lw, info, s, at(Part::Own), span)?, v)?;
        }
        PlanKind::Delay { init, ty, .. } | PlanKind::Vdelay { init, ty, .. } => {
            let t = lw.core_ty(*ty, &[], span)?;
            let len = ring_len(&n.kind, span)?;
            let v = init_value(lw, cx, init, t, span, |lw, _, _| sfield(lw, info, s, at(Part::Init), span))?;
            let buf = sfield(lw, info, s, at(Part::Buf), span)?;
            let fill = Expr::new(buf.ty, span, ExprKind::Repeat { elem: Box::new(v), n: len });
            assign(out, &buf, fill)?;
            assign(out, &sfield(lw, info, s, at(Part::W), span)?, u32_lit(span, 0))?;
        }
        PlanKind::Instance { callee, .. } => {
            let st = sfield(lw, info, s, at(Part::Own), span)?;
            let f = match k {
                Keep::Kept => ensure_reset_kept(lw, *callee, span)?,
                Keep::Hard => lw.ensure_flow(*callee)?.reset,
            };
            let (mut reset, mut done) = (Vec::new(), Vec::new());
            expr_stmt(&mut reset, call(f, Types::UNIT, span, vec![inout(st)]));
            match initialized(lw, cx, id, s)? {
                // Of the state an `init` under the conditions of a branch made (§11.5).
                Some(i) => {
                    done.push(stmt(span, StmtKind::If(i, Block { stmts: reset, value: None }, Block::default())))
                }
                None => done.append(&mut reset),
            }
            // Of a part whose branch is never taken, none (S-1555): its `init` never ran.
            super::never::wrap(lw, cx, n.expr, done, out)?;
        }
        PlanKind::Par { .. } => {}
    }
    match k {
        Keep::Hard => node_flags(lw, cx, out, id, s),
        Keep::Kept => Ok(()),
    }
}

/// The flags of the node `id` in the state `s` at their start, which `init`
/// and `reset` write (§11.9, not `reset_if~`): the condition and the count of
/// each guard of its chain, and its flags of a late reset. Not `_ran`, which
/// the entry of each tick writes first (`FlowInfo::init_by`).
fn node_flags(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, id: NodeId, s: &Expr) -> R<()> {
    let info = plan(cx);
    let n = info.node(id);
    let (span, at) = (cx.ast.expr(n.expr).span, |p| FieldOf::Node(id, p));
    for g in 0..n.guards.len() as u32 {
        for (part, v) in [(Part::On(g), lit(Types::BOOL, span, Lit::Bool(false))), (Part::Count(g), u32_lit(span, 0))] {
            if info.field_at(at(part)).is_some() {
                assign(out, &sfield(lw, info, s, at(part), span)?, v)?;
            }
        }
    }
    // Up after a panic between its place and its store (S-1250).
    for part in n.late_flags() {
        assign(out, &sfield(lw, info, s, at(part), span)?, lit(Types::BOOL, span, Lit::Bool(false)))?;
    }
    Ok(())
}

/// The `_initialized` of the state of the instance `id` in `s` (S-27), of
/// one whose `init` runs under the conditions of a branch (§11.5,
/// `FlowInfo::part_at`): written `false` at `init` before it, and read
/// by `reset` and `reset_if~`. None of another node.
fn initialized(lw: &mut Lowerer, cx: &mut FnCx, id: NodeId, s: &Expr) -> R<Option<Expr>> {
    let info = plan(cx);
    let n = info.node(id);
    let PlanKind::Instance { callee, .. } = n.kind else { return Ok(None) };
    if !info.part_at(cx.ast, n.expr, ClockStage::Init) {
        return Ok(None);
    }
    let span = cx.ast.expr(n.expr).span;
    lw.ensure_flow(callee)?;
    let sub = lw.a.plan(callee).ok_or_else(|| internal(span, "an instance of no checked flow"))?;
    let st = sfield(lw, info, s, FieldOf::Node(id, Part::Own), span)?;
    sfield(lw, sub, &st, FieldOf::Initialized, span).map(Some)
}

/// `ctl(inout s, [p: Params])`.
pub(super) fn gen_ctl<'b>(lw: &mut Lowerer<'b>, shape: &FlowShape, info: &'b FlowInfo, fns: &FlowFns) -> R<()> {
    let mut g = Gen::new(lw, shape, info, ClockStage::Param, Types::UNIT)?;
    let s = g.param("s", Mode::Inout, lw.ty(TyKind::Struct(shape.state_ty)));
    let p = fns.params.map(|ty| g.param("p", Mode::Borrow, lw.ty(TyKind::Struct(ty))));
    g.flow().push_scope(s.clone());
    if let Some(p) = p {
        g.inputs_from(lw, shape, info, &p, &s)?;
    }
    g.state_overrides(lw, info, &s)?;
    g.stage_lets(lw, info, &s)?;
    end(lw, &mut g, info, &s)?;
    g.finish(lw, fns.ctl, Types::UNIT, true, None);
    Ok(())
}

/// The function of the stage `stage` (§11.4, §11.9): `tick(inout s, [t],
/// <Sig inputs>)` of the `sample` of the body, `tick_<N>(inout s, [t],
/// <its inputs>)` of a slower one, `ev_<k>(inout s, [t], [<its replica>],
/// <its event>)` of a source of events (§11.11), which [`drive`] or a caller
/// ([`super::chain::entry`]) calls through [`call_stage`]; the words of the
/// time `t`, `t_hi` of a stage that takes them (`FlowInfo::time_words`).
/// In order (§11.3, S-1233): its inputs the state keeps stored, its `let`s
/// and its work in the others ([`Gen::stage_lets`]), the output of the stage
/// that makes it (`FlowInfo::out_stage`), the stores of its nodes ([`end`]),
/// and last in `tick` the counter of the phase advanced when it is
/// the grid of the slower stages (`FlowInfo::counter`). Its value is the
/// output, or what the stage it ticks gave of it (`FlowInfo::gives`, of a
/// tick that gives several an array of them, `FlowInfo::burst`).
pub(super) fn gen_stage<'b>(
    lw: &mut Lowerer<'b>,
    shape: &FlowShape,
    info: &'b FlowInfo,
    fns: &FlowFns,
    stage: ClockStage,
) -> R<()> {
    let span = shape.span;
    let fid = fns.stage_fn(stage).ok_or_else(|| internal(span, format!("no function of the stage {stage:?}")))?;
    let makes_out = info.out_stage == Some(stage);
    let gives = info.gives(stage) && !makes_out;
    // Several of a tick, which runs the stage of an `.up~` (an event ticks a stage once).
    let many = Some(info.burst).filter(|&n| gives && n > 1 && !matches!(stage, ClockStage::Event(_)));
    let out_ty = match many {
        Some(n) => lw.ty(TyKind::Array(shape.out_val, n)),
        None if makes_out || gives => shape.out_val,
        None => Types::UNIT,
    };
    let mut g = Gen::new(lw, shape, info, stage, out_ty)?;
    let s = g.param("s", Mode::Inout, lw.ty(TyKind::Struct(shape.state_ty)));
    for name in ["t", "t_hi"].into_iter().take(info.time_words(stage)) {
        let t = g.param(name, Mode::Borrow, Types::U32);
        g.flow().now.time.push(t);
    }
    let inputs: Vec<&Input> = shape.inputs.iter().filter(|i| i.stage == stage).collect();
    for i in &inputs {
        g.param_local(LocalId(i.local.0), Mode::Borrow);
    }
    if let ClockStage::Event(src) = stage
        && let Some(EventFrom::Call(id)) = info.event(src).map(|p| p.from)
    {
        let t = g.cx.info.expr_types.get(&info.node(id).expr).copied();
        let t = t.ok_or_else(|| internal(span, "an event of no type"))?;
        let t = lw.core_ty(t, &[], span)?;
        for (p, (var, ..)) in around(info, info.node(id).owner, span)? {
            g.param_local(LocalId(var.0), Mode::Borrow);
            g.flow().now.pinned.push(p);
        }
        let v = g.param("ev", Mode::Borrow, t);
        g.flow().now.source = Some(v);
    }
    g.flow().events = fns.events.clone();
    g.flow().push_scope(s.clone());
    // S-1213: an input at `sample / N` is the argument of its tick,
    // kept until the next (an argument of a tickless clock too).
    for i in inputs {
        let v = local_expr(&g.cx, LocalId(i.local.0), i.decl.span);
        g.store(lw, info, &s, i.local, i.decl.span, v)?;
    }
    g.state_overrides(lw, info, &s)?;
    let mut out = None;
    if gives {
        let TyKind::Enum(ty) = *lw.m.tys.kind(shape.out_val) else {
            return Err(internal(span, "an event given out in no `Option`"));
        };
        let none = ExprKind::Variant { ty, tag: super::event_option(lw.a, span)?.exit, fields: Vec::new() };
        let mut none = Expr::new(shape.out_val, span, none);
        if let Some(n) = many {
            none = Expr::new(out_ty, span, ExprKind::Repeat { elem: Box::new(none), n });
        }
        let gave = g.let_("__out", none);
        let next = many.map(|_| g.let_("__n", u32_lit(span, 0)));
        g.flow().now.gave = Some(super::Gave { out: gave.clone(), next });
        out = Some(gave);
    }
    g.stage_lets(lw, info, &s)?;
    if makes_out {
        let output = info.output.ok_or_else(|| internal(span, "flow without an output expression"))?;
        let v = lower_expr(lw, &mut g.cx, output)?;
        let v = of_type(v, out_ty, &lw.m.tys)?;
        // Materialised before the stores so a `prev` inside the output reads first (§11.4).
        out = Some(g.let_("__out", v));
    }
    end(lw, &mut g, info, &s)?;
    if stage == ClockStage::SAMPLE && info.counter() == Counter::Tick {
        let t = sfield(lw, info, &s, FieldOf::Tick, span)?;
        assign(&mut g.stmts, &t, wrap_add(t.clone(), span))?;
    }
    g.finish(lw, fid, out_ty, true, out);
    Ok(())
}

/// The end of the stage (§11.3, §11.4): the stores and what of the stage is
/// evaluated with them ([`store_node`]); then the head of the function.
fn end<'b>(lw: &mut Lowerer<'b>, g: &mut Gen<'b>, info: &'b FlowInfo, s: &Expr) -> R<()> {
    g.flow().now.saving = true;
    each_node(lw, &mut g.cx, &mut g.stmts, info.phase_nodes(None), s, &mut store_node)?;
    let heads = std::mem::take(&mut g.flow().now.heads);
    g.stmts.splice(0..0, heads);
    Ok(())
}

/// A run of the stage `x` of a flow whose plan is `g` (§11.9, S-1088):
/// its function `f` of the result `ret` on `state`, with the words of the
/// time it takes cut from `time` (made in `lets`) and its inputs of that
/// stage, lowered.
pub(super) struct StageRun<'g> {
    pub g: &'g FlowInfo,
    pub f: FnId,
    pub ret: CTy,
    pub x: ClockStage,
    pub state: Expr,
    pub time: Vec<Expr>,
    pub lets: Vec<Stmt>,
    pub inputs: Vec<Expr>,
}

/// The call of the run `r`, after its `lets`: the one place that calls
/// the function of a stage of a flow, of `process` ([`drive`]) and of a
/// caller ([`super::chain::entry`]); the time cut to the words its stage
/// takes (`FlowInfo::time_words`).
pub(super) fn call_stage(r: StageRun, span: Span) -> R<Expr> {
    let time = r.time.get(..r.g.time_words(r.x)).ok_or_else(|| internal(span, "a stage of more time"))?;
    let time = time.iter().cloned().map(borrow);
    let args = [inout(r.state)].into_iter().chain(time).chain(r.inputs.into_iter().map(borrow)).collect();
    Ok(after(r.lets, call(r.f, r.ret, span, args)))
}

/// Phase of the counter within a power-of-two period (§11.9).
pub(super) fn phase(c: Expr, n: u32, span: Span) -> Expr {
    checked_binary(BinOp::BitAnd, c, u32_lit(span, n - 1))
}

/// The statements of each stage of `runs` (slowest first, S-578, S-1079),
/// each run when the counter `c` is at the ticks of its stage, a multiple
/// of its N, so the first frame runs it and the tick does not depend on how
/// the host splits the frames (§11.9). The one drive of the stages of a
/// part: of `process` (`c` the counter of the phase of its state, a run of
/// [`call_stage`] of each stage; the runs j of an `.up~`, `c` the j, and
/// the grid of a `when~` of W7-10 too). The stage of `sample` runs at each.
/// Return the shortest slow period, if any, for the sample loop of `process`.
pub(super) fn drive(runs: Vec<(ClockStage, Vec<Stmt>)>, c: &Expr, span: Span, out: &mut Vec<Stmt>) -> R<Option<u32>> {
    let mut shortest = None;
    for (stage, run) in runs {
        if stage == ClockStage::SAMPLE {
            out.extend(run);
            continue;
        }
        let n = match stage {
            ClockStage::Tick(k) => k.made_n().and_then(|n| u32::try_from(n).ok()),
            ClockStage::Init | ClockStage::Param | ClockStage::Event(_) => None,
        };
        let n = n.ok_or_else(|| internal(span, format!("no counter of the tick {stage:?}")))?;
        shortest = Some(shortest.map_or(n, |k: u32| k.min(n)));
        let low = phase(c.clone(), n, span);
        let due = cmp(CmpOp::Eq, low, u32_lit(span, 0));
        out.push(stmt(span, StmtKind::If(due, Block { stmts: run, value: None }, Block::default())));
    }
    Ok(shortest)
}

/// The time of the outermost advanced after its `tick` (§11.4, S-1217,
/// S-1211): the counter of the time alone ([`Counter::Process`]), then
/// `_tick_hi` when `_tick` goes round. The one place of it.
pub(super) fn advance(lw: &Lowerer, info: &FlowInfo, s: &Expr, span: Span, out: &mut Vec<Stmt>) -> R<()> {
    let t = || sfield(lw, info, s, FieldOf::Tick, span);
    if info.counter() == Counter::Process {
        assign(out, &t()?, wrap_add(t()?, span))?;
    }
    if info.wide() {
        let (hi, mut carry) = (sfield(lw, info, s, FieldOf::TickHi, span)?, Vec::new());
        assign(&mut carry, &hi, wrap_add(hi.clone(), span))?;
        let round = cmp(CmpOp::Eq, t()?, u32_lit(span, 0));
        out.push(stmt(span, StmtKind::If(round, Block { stmts: carry, value: None }, Block::default())));
    }
    Ok(())
}

/// `x +% 1` of a `U32`.
pub(super) fn wrap_add(x: Expr, span: Span) -> Expr {
    wrapping_binary(BinOp::Add, x, u32_lit(span, 1), span)
}

/// The end-of-tick store of a node (§11.4) in node order (S-1126, S-1154):
/// `prev` saves its argument, `delay` / `vdelay` write the argument at `w`
/// and advance; a `par` that stores stores its replicas in a loop of its
/// own at its place in the order ([`each_node`]). Of a delay of another
/// stage, the work of this one in its first argument that reads a `^name`
/// (`FlowInfo::late`, S-1244), but of one the walk of a delay around it did
/// (`StageCx::walked`), which the order below puts before (R-595).
///
/// They are the second phase of §11.4 (read all, then store all) with no
/// temporaries of their own: each node is read once where it is lowered
/// (memoised), a node of the body before all the stores, and a node first
/// lowered here (in the first argument of a delay) in the store of the
/// nearest delay around it, which the order (preorder, the outer first)
/// puts before the node's own store. So no read sees a store of this tick.
/// A change of the order of the stores (W7-06, W7-09) keeps that: the read
/// of a node first lowered here comes before its store.
fn store_node(lw: &mut Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, id: NodeId, state: &Expr) -> R<()> {
    let info = plan(cx);
    let n = info.node(id);
    let Some(arg) = n.kind.stored() else { return Ok(()) };
    if info.node_stage(id) != Some(stage(cx)) {
        let walked = cx.flow.as_ref().expect("flow context").now.walked.contains(&id);
        return if info.late.is_empty() || walked { Ok(()) } else { super::hoist::walk(lw, cx, arg, out) };
    }
    let (span, at) = (cx.ast.expr(n.expr).span, |p| FieldOf::Node(id, p));
    let ring = match n.kind {
        PlanKind::Prev { .. } => None,
        PlanKind::Delay { .. } | PlanKind::Vdelay { .. } => Some(ring_len(&n.kind, span)?),
        PlanKind::Instance { .. } | PlanKind::Par { .. } => return Err(internal(span, "a store of no delay")),
    };
    // Evaluated while a guard stops it too (§11.10), stored of a tick it ran (its `_ran`).
    let ran = n.runs_guarded().then(|| sfield(lw, info, state, at(Part::Ran), span)).transpose()?;
    let v = lower_expr(lw, cx, arg)?;
    // Of a place whose index may panic, its check here, once, the store reading the name (R-558).
    let v = match ran {
        Some(_) => materialize(cx, v, out, "__store", &mut lw.m),
        None => v,
    };
    let mut store = Vec::new();
    match ring {
        None => assign(&mut store, &sfield(lw, info, state, at(Part::Own), span)?, v)?,
        Some(len) => {
            let buf = sfield(lw, info, state, at(Part::Buf), span)?;
            let w = sfield(lw, info, state, at(Part::W), span)?;
            assign(&mut store, &index(buf, w.clone(), &lw.m.tys)?, v)?;
            // From zero and always below len (V-26), so w + 1 fits U32.
            let next = if len.is_power_of_two() {
                checked_binary(BinOp::Rem, wrap_add(w.clone(), w.span), u32_lit(span, len))
            } else {
                let pos = cx.temp("__w", Types::U32);
                store.push(stmt(span, StmtKind::Let(pos, w.clone())));
                let pos = local_expr(cx, pos, span);
                let cond = Box::new(cmp(CmpOp::Lt, pos.clone(), u32_lit(span, len - 1)));
                // The min proves the new bound even without branch facts.
                let args = vec![borrow(pos), borrow(u32_lit(span, len - 2))];
                let min = Expr::new(Types::U32, span, ExprKind::Prim { prim: Prim::IntMin(IntKind::U32), args });
                let value = |v| Block { stmts: Vec::new(), value: Some(Box::new(v)) };
                let then = value(wrap_add(min, span));
                Expr::new(Types::U32, span, ExprKind::IfExpr { cond, then, else_: value(u32_lit(span, 0)) })
            };
            assign(&mut store, &w, next)?;
        }
    }
    match ran {
        Some(ran) => out.push(stmt(span, StmtKind::If(ran, Block { stmts: store, value: None }, Block::default()))),
        None => out.extend(store),
    }
    super::chain::stored(lw, cx, out, id, state)
}
