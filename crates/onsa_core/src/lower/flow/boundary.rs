//! The boundary functions of a flow (§11.6, §11.7): `process`,
//! `process_inplace`, `render` and `params_default`.

use super::*;

/// Channel `k` of a `Span` (only 0) / planar `[Span; N]` parameter, and the
/// number of its channels.
fn channel(e: &Expr, k: u32, span: Span, tys: &Types) -> R<(Expr, u32)> {
    match *tys.kind(e.ty) {
        TyKind::Span(_) => Ok((e.clone(), 1)),
        TyKind::Array(_, n) if tys.is_planar(e.ty) => Ok((index(e.clone(), u32_lit(span, k), tys)?, n)),
        _ => Err(internal(span, "length of a non-span")),
    }
}

fn len_of(s: Expr, span: Span) -> Expr {
    Expr::new(Types::U32, span, ExprKind::Prim { prim: Prim::Len, args: vec![borrow(s)] })
}

/// Length of a `Span` / planar `[Span; N]` parameter (the first channel).
fn span_len(e: &Expr, span: Span, tys: &Types) -> R<Expr> {
    Ok(len_of(channel(e, 0, span, tys)?.0, span))
}

/// The length of every channel of a `Span` / planar `[Span; N]` parameter
/// (R-22: the length check of `process` compares all of them).
fn channel_lens(e: &Expr, span: Span, tys: &Types) -> R<Vec<Expr>> {
    let (_, n) = channel(e, 0, span, tys)?;
    (0..n).map(|k| Ok(len_of(channel(e, k, span, tys)?.0, span))).collect()
}

/// The signals of a parameter of `process` (§11.6): the fields of an `In`
/// or an `Out` in their order (that of the inputs and the outputs), or the
/// one `Span` / planar `[Span; N]` itself.
fn signals(lw: &Lowerer, group: &Expr) -> R<Vec<Expr>> {
    match *lw.m.tys.kind(group.ty) {
        TyKind::Struct(id) => (0..lw.struct_fields(id).len() as u32).map(|k| field(lw, group.clone(), k)).collect(),
        _ => Ok(vec![group.clone()]),
    }
}

/// `process` of a flow with no port of a derived clock ([`FlowFns::process`]).
fn process_of(fns: &FlowFns, span: Span) -> R<FnId> {
    fns.process.ok_or_else(|| internal(span, "a flow with no `process`"))
}

/// The types of the parameters of `process`, made by [`gen_process`].
fn process_types(lw: &Lowerer, process: FnId) -> Vec<CTy> {
    lw.m.fn_(process).params.iter().map(|p| p.ty).collect()
}

fn read(e: &Expr, part: EventPart, ty: CTy) -> Expr {
    Expr::new(ty, e.span, ExprKind::EventRead(Box::new(e.clone()), part))
}

fn reject(lw: &mut Lowerer, bad: Expr, message: &str) -> Stmt {
    let (span, msg) = (bad.span, lw.msg(message));
    let panic = ExprKind::Panic { msg, origin: PanicOrigin::Panic, shown: Vec::new() };
    let stmts = vec![stmt(span, StmtKind::Expr(Expr::new(Types::UNIT, span, panic)))];
    stmt(span, StmtKind::If(bad, Block { stmts, value: None }, Block::default()))
}

fn wide(x: Expr) -> Expr {
    Expr::new(Types::int(IntKind::U64), x.span, ExprKind::Cast(Box::new(x)))
}

/// §14.2: A <= 2^24 (S-1089), both lengths U32.
fn capacity(info: &FlowInfo, frames: Expr, events: Option<&Expr>) -> Expr {
    let span = frames.span;
    let a = wide(u32_lit(span, info.out_per_frame));
    let n = checked_binary(BinOp::Mul, a, wide(frames));
    match events {
        Some(es) => checked_binary(BinOp::Add, n, wide(len_of(es.clone(), span))),
        None => n,
    }
}

/// All checks in the Onsa entry, before even ctl. The host guarantees these (§14.2).
fn admits(
    lw: &mut Lowerer,
    g: &mut Gen,
    info: &FlowInfo,
    frames: Expr,
    events: Option<&Expr>,
    inputs: u32,
    output: &Expr,
) -> R<()> {
    let span = g.span;
    if let Some(es) = events {
        let last = g.let_("last", u32_lit(span, 0));
        let k = g.cx.temp("k", Types::U32);
        let e = index_as(es.clone(), local_expr(&g.cx, k, span), Bounds::Known, &lw.m.tys)?;
        let pos = read(&e, EventPart::Pos, Types::U32);
        let tag = read(&e, EventPart::Input, Types::U32);
        let mut stmts = vec![];
        for bad in [
            cmp(CmpOp::Ge, pos.clone(), frames.clone()),
            cmp(CmpOp::Lt, pos.clone(), last.clone()),
            cmp(CmpOp::Ge, tag, u32_lit(span, inputs)),
        ] {
            stmts.push(reject(lw, bad, "invalid event list"));
        }
        assign(&mut stmts, &last, pos)?;
        let body = Block { stmts, value: None };
        g.stmts.push(stmt(span, StmtKind::for_excluded(k, u32_lit(span, 0), len_of(es.clone(), span), body)));
    }
    if info.emit.is_some() {
        let bad = cmp(CmpOp::Gt, capacity(info, frames, events), wide(len_of(output.clone(), span)));
        g.stmts.push(reject(lw, bad, "event output too small"));
    }
    Ok(())
}

/// The one stage that emits returns an Option or an array of them. Only
/// present values take a slot. The bound checked at entry covers all runs.
fn emit(lw: &Lowerer, cx: &mut FnCx, out: &mut Vec<Stmt>, dst: (&Expr, &Expr), pos: &Expr, value: Expr) -> R<()> {
    let ((output, count), span) = (dst, pos.span);
    let value = super::chain::hold(cx, out, value, "given");
    if let TyKind::Array(_, n) = *lw.m.tys.kind(value.ty) {
        let i = cx.temp("j", Types::U32);
        let one = index_as(value, local_expr(cx, i, span), Bounds::Known, &lw.m.tys)?;
        let mut body = Block::default();
        emit(lw, cx, &mut body.stmts, dst, pos, one)?;
        out.push(stmt(span, StmtKind::for_excluded(i, u32_lit(span, 0), u32_lit(span, n), body)));
        return Ok(());
    }
    let some = event_option(lw.a, span)?.keep;
    let v = payload(lw, value.clone(), some, 0)?;
    let place = index_as(output.clone(), count.clone(), Bounds::Known, &lw.m.tys)?;
    let mut arm = Block::default();
    let item = match *lw.m.tys.kind(place.ty) {
        TyKind::Struct(ty) => {
            let mut fields = vec![(0, pos.clone())];
            if v.ty != Types::UNIT {
                fields.push((1, event_value(lw, v)?));
            }
            ExprKind::Struct { ty, fields }
        }
        _ => ExprKind::Tuple(vec![pos.clone(), v]),
    };
    assign(&mut arm.stmts, &place, Expr::new(place.ty, span, item))?;
    assign(&mut arm.stmts, count, phases::wrap_add(count.clone(), span))?;
    let switch =
        ExprKind::Switch { scrutinee: Box::new(value), arms: vec![(some, arm)], default: Some(Block::default()) };
    expr_stmt(out, Expr::new(Types::UNIT, span, switch));
    Ok(())
}

fn stage_stmt(
    lw: &Lowerer,
    cx: &mut FnCx,
    out: &mut Vec<Stmt>,
    dst: Option<(&Expr, &Expr)>,
    pos: &Expr,
    run: StageRun,
) -> R<()> {
    let dst = dst.filter(|_| run.g.emit == Some(run.x));
    let call = call_stage(run, pos.span)?;
    if let Some(dst) = dst {
        return emit(lw, cx, out, dst, pos, call);
    }
    expr_stmt(out, call);
    Ok(())
}

/// Run one range ending just before each event, then the tail (k == len).
/// Equal positions give empty ranges, preserving the list order (§11.11).
fn segments(
    lw: &mut Lowerer,
    g: &mut Gen,
    shape: &FlowShape,
    fns: &FlowFns,
    events: &Expr,
    dst: Option<(&Expr, &Expr)>,
    samples: (LocalId, Expr, Block),
) -> R<()> {
    let (i, frames, body) = samples;
    let (span, info) = (g.span, g.flow().info);
    let s = local_expr(&g.cx, g.params[0].local, span);
    let start = g.let_("start", u32_lit(span, 0));
    let len = g.let_("events_len", len_of(events.clone(), span));
    let k = g.cx.temp("k", Types::U32);
    let idx = local_expr(&g.cx, k, span);
    let e = index_as(events.clone(), idx.clone(), Bounds::Known, &lw.m.tys)?;
    let mut outer = Block::default();
    let more = cmp(CmpOp::Lt, idx, len.clone());
    let end = g.cx.temp("end", Types::U32);
    let pos = read(&e, EventPart::Pos, Types::U32);
    let choose = ExprKind::IfExpr {
        cond: Box::new(more.clone()),
        then: Block { stmts: vec![], value: Some(Box::new(pos)) },
        else_: Block { stmts: vec![], value: Some(Box::new(frames)) },
    };
    outer.stmts.push(stmt(span, StmtKind::Let(end, Expr::new(Types::U32, span, choose))));
    let end = local_expr(&g.cx, end, span);
    outer.stmts.extend(sample_loop(lw, g, fns, dst, Some(&start), &end, (i, body))?);
    let mut dispatch = Block::default();
    let tag = read(&e, EventPart::Input, Types::U32);
    for (at, num, input) in shape.flow.event_inputs() {
        let x = shape.inputs[at].stage;
        let f = fns.stage_fn(x).ok_or_else(|| internal(span, "missing event stage"))?;
        let ret = lw.m.fn_(f).ret;
        let ty = lw.core_ty(input.ty, &[], input.span)?;
        let v = read(&e, EventPart::Value(num), lw.m.event_storage(ty));
        let v = match *lw.m.tys.kind(ty) {
            TyKind::Struct(id) if v.ty != ty => Expr::new(ty, span, ExprKind::Struct { ty: id, fields: vec![(0, v)] }),
            _ => v,
        };
        let mut arm = Block::default();
        let mut time = Vec::new();
        for of in [FieldOf::Tick, FieldOf::TickHi].into_iter().take(info.time_words(x)) {
            let t = sfield(lw, info, &s, of, span)?;
            time.push(super::chain::hold(&mut g.cx, &mut arm.stmts, t, "t"));
        }
        let run = StageRun { g: info, f, ret, x, state: s.clone(), time, lets: vec![], inputs: vec![v] };
        stage_stmt(lw, &mut g.cx, &mut arm.stmts, dst, &end, run)?;
        let test = cmp(CmpOp::Eq, tag.clone(), u32_lit(span, num));
        dispatch.stmts.push(stmt(span, StmtKind::If(test, arm, Block::default())));
    }
    outer.stmts.push(stmt(span, StmtKind::If(more, dispatch, Block::default())));
    let range = StmtKind::ForRange { local: k, lo: u32_lit(span, 0), hi: len, body: outer, inclusive: true };
    g.stmts.push(stmt(span, range));
    Ok(())
}

/// §11.6. Only event boundaries have a separate unchecked body for §14.2.
pub(super) fn gen_process<'b>(
    lw: &mut Lowerer<'b>,
    shape: &FlowShape,
    info: &'b FlowInfo,
    fns: &FlowFns,
    sig_inputs: &[SigInput],
) -> R<(Option<ProcessView>, ProcessView)> {
    if matches!(info.emit, Some(ClockStage::Tick(_))) && info.burst > info.out_per_frame {
        return Err(internal(shape.span, "event burst exceeds the capacity per frame"));
    }
    let views = process(lw, shape, info, fns, sig_inputs, process_of(fns, shape.span)?)?;
    if let Some(body) = fns.process_body {
        process(lw, shape, info, fns, sig_inputs, body)?;
    }
    if let Some(o) = fns.c_output {
        process(lw, shape, info, fns, sig_inputs, o.body)?;
    }
    Ok(views)
}

fn read_time(lw: &Lowerer, g: &mut Gen, s: &Expr, body: &mut Vec<Stmt>) -> R<Vec<Expr>> {
    let (span, info) = (g.span, g.flow().info);
    // The time of the root (§11.4, S-1129 (1)): the counter of the phase, copied before the calls that move it.
    let mut time = Vec::new();
    let words = [("t", FieldOf::Tick), ("t_hi", FieldOf::TickHi)];
    for (name, of) in words.into_iter().take(info.most_time_words()) {
        let t = g.cx.temp(name, Types::U32);
        body.push(stmt(span, StmtKind::Let(t, sfield(lw, info, s, of, span)?)));
        time.push(local_expr(&g.cx, t, span));
    }
    Ok(time)
}

/// One sample interval, ending at the next event or the end of the block.
/// With slow stages, `start` is a local advanced here to `end`. In particular
/// an empty interval runs no stage, even at a multiple of every period.
fn sample_loop(
    lw: &Lowerer,
    g: &mut Gen,
    fns: &FlowFns,
    dst: Option<(&Expr, &Expr)>,
    segment: Option<&Expr>,
    end: &Expr,
    (i, body): (LocalId, Block),
) -> R<Vec<Stmt>> {
    let span = g.span;
    let samples = |lo, hi| stmt(span, StmtKind::for_excluded(i, lo, hi, body));
    let zero = u32_lit(span, 0);
    if fns.stages.is_empty() {
        let mut stmts = vec![samples(segment.cloned().unwrap_or(zero), end.clone())];
        if let Some(start) = segment {
            assign(&mut stmts, start, end.clone())?;
        }
        return Ok(stmts);
    }
    let start = segment.cloned().unwrap_or_else(|| g.let_("start", zero));

    let info = g.flow().info;
    let s = local_expr(&g.cx, g.params[0].local, span);
    let tick = sfield(lw, info, &s, FieldOf::Tick, span)?;
    let mut outer = Block::default();
    let time = read_time(lw, g, &s, &mut outer.stmts)?;
    let mut due = Vec::new();
    for &(x, f) in &fns.stages {
        let (state, time, ret) = (s.clone(), time.clone(), lw.m.fn_(f).ret);
        let run = StageRun { g: info, f, ret, x, state, time, lets: Vec::new(), inputs: Vec::new() };
        let mut stmts = Vec::new();
        stage_stmt(lw, &mut g.cx, &mut stmts, dst, &start, run)?;
        due.push((x, stmts));
    }
    let n = drive(due, &tick, span, &mut outer.stmts)?.ok_or_else(|| internal(span, "slow stages without a period"))?;

    // §11.9: every period is a power of two, hence a multiple of n, even
    // across a wrap of _tick. No slow stage is due strictly inside the run.
    // 1 <= run <= end - start, so the U32 arithmetic cannot wrap and the
    // loop advances without exceeding the upper bound of the sample indices.
    let phase = phases::phase(tick, n, span);
    let until = wrapping_binary(BinOp::Sub, u32_lit(span, n), phase, span);
    let rest = wrapping_binary(BinOp::Sub, end.clone(), start.clone(), span);
    let args = vec![borrow(until), borrow(rest)];
    let run = Expr::new(Types::U32, span, ExprKind::Prim { prim: Prim::IntMin(IntKind::U32), args });
    let stop = wrapping_binary(BinOp::Add, start.clone(), run, span);
    let stop = super::chain::hold(&mut g.cx, &mut outer.stmts, stop, "stop");
    outer.stmts.push(samples(start.clone(), stop.clone()));
    assign(&mut outer.stmts, &start, stop)?;
    Ok(vec![stmt(span, StmtKind::While(cmp(CmpOp::Lt, start, end.clone()), outer))])
}

fn process<'b>(
    lw: &mut Lowerer<'b>,
    shape: &FlowShape,
    info: &'b FlowInfo,
    fns: &FlowFns,
    sig_inputs: &[SigInput],
    fid: FnId,
) -> R<(Option<ProcessView>, ProcessView)> {
    let gives = info.emit.is_some();
    let ret = if gives { Types::U32 } else { Types::UNIT };
    let mut g = Gen::new(lw, shape, info, ClockStage::SAMPLE, ret)?;
    let span = g.span;
    // The public element has its own C layout, in particular no unit field.
    let ps = if let Some(o) = fns.c_output.filter(|o| o.body == fid) {
        let elem = lw.ty(TyKind::Struct(o.element));
        let output = lw.ty(TyKind::Span(elem));
        let body = lw.m.fn_(process_of(fns, span)?);
        let mut ps = Vec::new();
        for (i, p) in body.params.iter().enumerate() {
            let ty = if i + 1 == body.params.len() { output } else { p.ty };
            ps.push(g.param(&body.locals[p.local.0 as usize].name, p.mode, ty));
        }
        ps
    } else {
        g.bind_member(lw, shape, FlowFn::Process)?
    };
    let [s, middle @ .., output] = ps.as_slice() else {
        return Err(internal(span, "`process` without state or output"));
    };
    let (params, middle) = middle.split_at(usize::from(fns.params.is_some()));
    let (events, source) = middle.split_at(usize::from(!fns.constructors.is_empty()));
    let events = events.first();
    // Of a flow with no `sample` input, `source` is the `frames` of an event output (S-1407).
    let input = source.first().filter(|_| !sig_inputs.is_empty());
    let ins = input.map(|i| signals(lw, i)).transpose()?.unwrap_or_default();
    let outs = signals(lw, output)?;
    if ins.len() != sig_inputs.len() || outs.len() != shape.outputs.len() {
        return Err(internal(span, "`process` with another number of signals than the flow"));
    }
    let view = |p: &Param, signals: &[Expr]| ProcessView {
        mode: p.mode,
        ty: p.ty,
        signals: signals.iter().map(|e| e.ty).collect(),
    };
    let last = g.params.len() - 1;
    let views = (input.map(|_| view(&g.params[last - 1], &ins)), view(&g.params[last], &outs));
    // The fields of an `In` are read once, before the loop, as a `Span`
    // parameter is; those of an `Out` are written at their places.
    let in_struct = views.0.as_ref().and_then(|v| v.struct_ty(&lw.m.tys));
    let ins = if in_struct.is_some() {
        ins.into_iter()
            .zip(sig_inputs)
            .map(|(e, (n, _))| {
                let input = g.let_(n, e);
                let ExprKind::Local(l) = input.kind else { unreachable!() };
                g.cx.locals[l.0 as usize].written = true;
                input
            })
            .collect()
    } else {
        ins
    };
    // Event spans have their own lengths (§11.6). Only an event output without
    // sample inputs has an explicit frame count (S-1407).
    let mut lens = Vec::new();
    for sp in ins.iter().chain(outs.iter().filter(|_| !gives)) {
        lens.extend(channel_lens(sp, span, &lw.m.tys)?);
    }
    let mut lens = lens.into_iter();
    let first =
        lens.next().or_else(|| source.first().cloned()).ok_or_else(|| internal(span, "flow without channels"))?;
    let len = g.let_("len", first);
    if Some(fid) == fns.process {
        for other in lens {
            g.stmts.push(reject(lw, cmp(CmpOp::Ne, other, len.clone()), "span lengths differ"));
        }
        if let Some(body) = fns.process_body {
            admits(lw, &mut g, info, len, events, fns.constructors.len() as u32, output)?;
            let args = g.params.iter().zip(&ps).map(|(p, x)| Arg { mode: p.mode, expr: x.clone() }).collect();
            let run = call(body, ret, span, args);
            g.finish(lw, fid, ret, true, Some(run));
            return Ok(views);
        }
    }
    let count = gives.then(|| g.let_("n", u32_lit(span, 0)));
    let dst = count.as_ref().map(|n| (output, n));
    let mut args = vec![inout(s.clone())];
    args.extend(params.iter().cloned().map(borrow));
    expr_stmt(&mut g.stmts, call(fns.ctl, Types::UNIT, span, args));
    // Sample loop: run the slower ticks due, read every input, tick, write every output. Its indices
    // are known in range (S-196): `i` is below the length every channel was
    // compared to, a channel `c` below the `N` of its type.
    let at = |base: &Expr, c: u32, tys: &Types| index_as(base.clone(), u32_lit(span, c), Bounds::Known, tys);
    let i = g.cx.temp("i", Types::U32);
    let i_e = local_expr(&g.cx, i, span);
    let mut body = Vec::new();
    let time = read_time(lw, &mut g, s, &mut body)?;
    let mut inputs = Vec::new();
    for (sp, &(ref name, ty)) in ins.into_iter().zip(sig_inputs) {
        let v = match *lw.m.tys.kind(ty) {
            TyKind::Array(_, n) => {
                let mut items = Vec::new();
                for c in 0..n {
                    items.push(index_as(at(&sp, c, &lw.m.tys)?, i_e.clone(), Bounds::Known, &lw.m.tys)?);
                }
                Expr::new(ty, span, ExprKind::Array(items))
            }
            _ => index_as(sp, i_e.clone(), Bounds::Known, &lw.m.tys)?,
        };
        let l = g.cx.temp(name, ty);
        g.cx.locals[l.0 as usize].written = true;
        body.push(stmt(span, StmtKind::Let(l, v)));
        inputs.push(local_expr(&g.cx, l, span));
    }
    let (x, tick_ty, lets) = (ClockStage::SAMPLE, lw.m.fn_(fns.tick).ret, Vec::new());
    let v = call_stage(StageRun { g: info, f: fns.tick, ret: tick_ty, x, state: s.clone(), time, lets, inputs }, span)?;
    let vl = g.cx.temp("v", tick_ty);
    body.push(stmt(span, StmtKind::Let(vl, v)));
    super::phases::advance(lw, info, s, span, &mut body)?;
    let v_e = local_expr(&g.cx, vl, span);
    if let Some(dst) = dst.filter(|_| info.emit == Some(x)) {
        emit(lw, &mut g.cx, &mut body, dst, &i_e, v_e.clone())?;
    }
    for (k, (sp, (_, _, planar))) in outs.into_iter().filter(|_| !gives).zip(&shape.outputs).enumerate() {
        let val = if shape.out_is_struct { field(lw, v_e.clone(), k as u32)? } else { v_e.clone() };
        match planar {
            Some(n) => {
                for c in 0..*n {
                    let target = index_as(at(&sp, c, &lw.m.tys)?, i_e.clone(), Bounds::Known, &lw.m.tys)?;
                    assign(&mut body, &target, at(&val, c, &lw.m.tys)?)?;
                }
            }
            None => assign(&mut body, &index_as(sp, i_e.clone(), Bounds::Known, &lw.m.tys)?, val)?,
        }
    }
    let body = Block { stmts: body, value: None };
    if let Some(events) = events {
        segments(lw, &mut g, shape, fns, events, dst, (i, len, body))?;
    } else {
        let samples = sample_loop(lw, &mut g, fns, dst, None, &len, (i, body))?;
        g.stmts.extend(samples);
    }
    g.finish(lw, fid, ret, true, count);
    Ok(views)
}

/// `process_inplace(inout s, [params], [events], inout output)`: `process` with the
/// input made of the signals of `output` in their order (§11.6: they pair
/// up by type, S-197, S-220).
pub(super) fn gen_process_inplace<'b>(
    lw: &mut Lowerer<'b>,
    shape: &FlowShape,
    info: &'b FlowInfo,
    fns: &FlowFns,
) -> R<()> {
    let Some(fid) = fns.process_inplace else { return Ok(()) };
    let mut g = Gen::new(lw, shape, info, ClockStage::SAMPLE, Types::UNIT)?;
    let span = g.span;
    let [s, params @ .., output] = &g.bind_member(lw, shape, FlowFn::ProcessInplace)?[..] else {
        return Err(internal(span, "`process_inplace` with another number of parameters"));
    };
    let outs = signals(lw, output)?;
    let unpaired = || internal(span, "`process_inplace` whose output does not pair up with the input");
    let process = process_of(fns, span)?;
    let input = match process_types(lw, process).as_slice() {
        &[_, .., t, _] => match (lw.m.tys.kind(t), outs.as_slice()) {
            (&TyKind::Struct(id), _) => {
                if lw.struct_fields(id).iter().map(|&(_, t)| t).ne(outs.iter().map(|e| e.ty)) {
                    return Err(unpaired());
                }
                Expr::new(t, span, ExprKind::Struct { ty: id, fields: (0..).zip(outs).collect() })
            }
            (_, [one]) if one.ty == t => one.clone(),
            _ => return Err(unpaired()),
        },
        _ => return Err(unpaired()),
    };
    let mut args = vec![inout(s.clone())];
    args.extend(params.iter().cloned().map(borrow));
    args.extend([borrow(input), inout(output.clone())]);
    expr_stmt(&mut g.stmts, call(process, Types::UNIT, span, args));
    g.finish(lw, fid, Types::UNIT, true, None);
    Ok(())
}

/// `render([cfg], [params], [events], [input], [frames], sample_rate) -> Rendered`
/// (interpreter only): `process` on zeroed `Buf`s, whose views it makes.
pub(super) fn gen_render<'b>(lw: &mut Lowerer<'b>, shape: &FlowShape, info: &'b FlowInfo, fns: &FlowFns) -> R<()> {
    let out_ty = lw.ty(TyKind::Struct(shape.out_ty));
    let mut g = Gen::new(lw, shape, info, ClockStage::SAMPLE, out_ty)?;
    let span = g.span;
    // Before `sample_rate` is `input` (views), or the `U32` `frames` of a flow with no `sample` input, as the
    // signature the types stage made reads (§11.6).
    let [prefix @ .., source, sample_rate] = &g.bind_member(lw, shape, FlowFn::Render)?[..] else {
        return Err(internal(span, "`render` with another number of parameters"));
    };
    let (cfg, params) = prefix.split_at(usize::from(fns.config.is_some()));
    let init = cfg.iter().chain([sample_rate]).cloned().map(borrow).collect();
    let state_ty = lw.ty(TyKind::Struct(shape.state_ty));
    let st = g.let_("s", call(fns.init, state_ty, span, init));
    let input = (source.ty != Types::U32).then_some(source);
    let n = match input {
        Some(i) => {
            let first = signals(lw, i)?.into_iter().next();
            span_len(&first.ok_or_else(|| internal(span, "an `In` with no field"))?, span, &lw.m.tys)?
        }
        None => source.clone(),
    };
    let n = g.let_("n", n);
    let mut args = vec![inout(st)];
    args.extend(params.iter().cloned().map(borrow));
    // S-1411: panic if the event capacity cannot be a U32;
    // keep only the prefix actually written by process.
    let n = if info.emit.is_some() {
        args.push(borrow(source.clone()));
        let events = params.get(usize::from(fns.params.is_some()));
        let cap = capacity(info, n, events);
        let ty = lw.ty(TyKind::Tuple(vec![Types::BOOL, Types::U32].into()));
        let prim = Prim::NarrowParts { from: IntKind::U64, to: IntKind::U32 };
        let parts = g.let_("capacity", Expr::new(ty, span, ExprKind::Prim { prim, args: vec![borrow(cap)] }));
        let bad = Expr::new(Types::BOOL, span, ExprKind::Unary(UnOp::Not, Box::new(field(lw, parts.clone(), 0)?)));
        g.stmts.push(reject(lw, bad, "event capacity exceeds U32"));
        field(lw, parts, 1)?
    } else {
        args.extend(input.cloned().map(borrow));
        n
    };
    let mut out_fields = Vec::new();
    let mut temporary = None;
    let mut views = Vec::new();
    for &(ref name, elem, planar) in &shape.outputs {
        let buf_ty = lw.ty(TyKind::Buf(elem));
        let zeroed = |n: Expr| Expr::new(buf_ty, span, ExprKind::Prim { prim: Prim::BufZeroed, args: vec![borrow(n)] });
        let v = match planar {
            Some(c) => {
                let items = (0..c).map(|_| zeroed(n.clone())).collect();
                Expr::new(lw.ty(TyKind::Array(buf_ty, c)), span, ExprKind::Array(items))
            }
            None => zeroed(n.clone()),
        };
        let buf = g.let_(name, v);
        // The views of the `Buf`s this function makes (of no expression of
        // the source, so of no record of the types stage).
        let view = match planar {
            Some(c) => {
                let mut items = Vec::new();
                for k in 0..c {
                    let one = index(buf.clone(), u32_lit(span, k), &lw.m.tys)?;
                    items.push(span_of(lw, &mut g.cx, one, Mode::Inout)?);
                }
                let view = lw.ty(TyKind::Span(elem));
                Expr::new(lw.ty(TyKind::Array(view, c)), span, ExprKind::Array(items))
            }
            None => span_of(lw, &mut g.cx, buf.clone(), Mode::Inout)?,
        };
        views.push(view);
        if info.emit.is_some() {
            temporary = Some(buf);
        } else {
            let copy = lw.m.copy(buf.ty);
            out_fields.push(crate::owns::taken(buf, copy));
        }
    }
    let process = process_of(fns, span)?;
    let output = match process_types(lw, process).last().map(|&t| (t, lw.m.tys.kind(t))) {
        Some((t, &TyKind::Struct(id))) => {
            Expr::new(t, span, ExprKind::Struct { ty: id, fields: (0..).zip(views).collect() })
        }
        _ => views.pop().filter(|_| views.is_empty()).ok_or_else(|| internal(span, "outputs of no `Out`"))?,
    };
    if let Some(temp) = temporary {
        args.push(inout(output.clone()));
        let used = g.let_("used", call(process, Types::U32, span, args));
        let size = vec![borrow(used.clone())];
        let buf = g.let_("prefix", Expr::new(temp.ty, span, ExprKind::Prim { prim: Prim::BufZeroed, args: size }));
        let dst = span_of(lw, &mut g.cx, buf.clone(), Mode::Inout)?;
        let args = vec![borrow(output.clone()), borrow(u32_lit(span, 0)), borrow(used)];
        let src = Expr::new(output.ty, span, ExprKind::Prim { prim: Prim::Slice, args });
        let copy = ExprKind::Prim { prim: Prim::CopyFrom, args: vec![inout(dst), borrow(src)] };
        expr_stmt(&mut g.stmts, Expr::new(Types::UNIT, span, copy));
        g.stmts.extend(super::super::drop::drop_stmt(lw, place_of(&temp)?, temp.ty, DropWhen::Sure, span)?);
        out_fields.push(crate::owns::taken(buf, false));
    } else {
        args.push(inout(output));
        expr_stmt(&mut g.stmts, call(process, Types::UNIT, span, args));
    }
    let out = Expr::new(out_ty, span, ExprKind::Struct { ty: shape.out_ty, fields: (0..).zip(out_fields).collect() });
    let render = fns.render.ok_or_else(|| internal(span, "a flow with no `render`"))?;
    g.finish(lw, render, out_ty, false, Some(out));
    Ok(())
}

/// `params_default() -> Params` from the `@param` and `@host` defaults (§11.7), of the
/// type of each `param` input.
pub(super) fn gen_params_default<'b>(
    lw: &mut Lowerer<'b>,
    shape: &FlowShape,
    info: &'b FlowInfo,
    fns: &FlowFns,
    defaults: Option<Vec<(CTy, &ParamInputMeta<Params>)>>,
) -> R<()> {
    let (Some(fid), Some(defaults)) = (fns.params_default, defaults) else { return Ok(()) };
    let params = fns.params.ok_or_else(|| internal(shape.span, "`params_default` without `Params`"))?;
    let ty = lw.ty(TyKind::Struct(params));
    let g = Gen::new(lw, shape, info, ClockStage::Init, ty)?;
    let span = g.span;
    let mut fields = Vec::new();
    for (t, d) in defaults {
        let value = match d {
            ParamInputMeta::Param(p) => ExprKind::Const(p.default_id()),
            ParamInputMeta::Host(k) => ExprKind::Lit(match k.default() {
                crate::ParamNumber::Float(x) => Lit::F64(x),
                crate::ParamNumber::Int(x) => Lit::Int(x),
                crate::ParamNumber::Bool(x) => Lit::Bool(x),
            }),
        };
        fields.push(Expr::new(t, span, value));
    }
    let v = Expr::new(ty, span, ExprKind::Struct { ty: params, fields: (0..).zip(fields).collect() });
    g.finish(lw, fid, ty, false, Some(v));
    Ok(())
}
