//! The generated functions of a flow: the small helpers and the builder of
//! one generated function ([`Gen`]).

use super::*;
use crate::walk::{
    ChildMut, Eval, PartMut, Role, Scope, block_children_mut, expr_children_mut, place_children_mut, stmt_children_mut,
};
use onsa_sema::flow::FlowLet;

// ---------------------------------------------------------------- small helpers

/// The field of `state` that holds `of`, at the place the plan gives it
/// (S-06; the Core struct has the plan's fields in their order). One the
/// plan has not is an internal error.
pub(super) fn sfield(lw: &Lowerer, info: &FlowInfo, state: &Expr, of: FieldOf, span: Span) -> R<Expr> {
    let at = info.field_at(of).ok_or_else(|| internal(span, format!("no state field of {of:?}")))?;
    field(lw, state.clone(), at)
}

/// A node's `init` value: a shared constant, the default of its type
/// (§11.4, made again at `reset`: it has no effect), or what `of` gives of
/// the `Init`-rate expression (lowered in `init`; `reset` reads the stored
/// copy).
pub(super) fn init_value(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    init: &InitArg,
    ty: CTy,
    span: Span,
    of: impl FnOnce(&mut Lowerer, &mut FnCx, ExprId) -> R<Expr>,
) -> R<Expr> {
    match init {
        InitArg::Const(e) => super::constants::read(lw, cx, *e, span)?
            .ok_or_else(|| internal(span, "a delay without its initial constant")),
        InitArg::Default => crate::lower::derived::default_value(lw, ty, span),
        InitArg::Init(e) => of(lw, cx, *e),
    }
}

/// The Core type of a value of the clock `c` and the value type `ty` in a
/// flow body: `[ty; N]` of a burst of the caller (§11.9,
/// [`Clock::burst_len`]), else `ty`. The one place of it: the locals, the
/// expressions and the arguments of a port of a burst.
pub(crate) fn burst_ty(c: Option<Clock>, ty: CTy, tys: &mut Types) -> CTy {
    match c.and_then(Clock::burst_len) {
        Some(n) => tys.intern(TyKind::Array(ty, n)),
        None => ty,
    }
}

/// The value `v` of the argument `arg` of a port at the clock `port` in
/// the frame of the call: of a port of a burst and an argument at a clock
/// of none (of `param`, `init`, a constant), its N copies, each element the
/// value read (§11.9, S-1214 (3)); else `v`. The one place of it: the
/// inputs of a head and the rings of a chain.
pub(super) fn spread(cx: &FnCx, arg: ExprId, port: Clock, v: Expr, tys: &mut Types) -> Expr {
    let clocks = &cx.flow.as_ref().expect("flow context").info.clocks;
    match (port.burst_len(), clocks.exprs.get(&arg).copied().and_then(Clock::burst_len)) {
        (Some(n), None) => {
            Expr::new(burst_ty(Some(port), v.ty, tys), v.span, ExprKind::Repeat { elem: Box::new(v), n })
        }
        _ => v,
    }
}

/// The length of the ring of a `delay~` (`N`) or a `vdelay~` (`MAX + 1`,
/// §11.4). Even saturated the latter ring exceeds the byte limit (E0409).
pub(super) fn ring_len(kind: &PlanKind, span: Span) -> R<u32> {
    match kind {
        PlanKind::Delay { n, .. } => Ok(*n),
        PlanKind::Vdelay { max, .. } => Ok(max.saturating_add(1)),
        _ => Err(internal(span, "the ring of no delay")),
    }
}

/// The replicas of a `par` (§11.5): its variable, its first value and
/// their number as the plan gives them, read in this one place. The loop
/// over them is of the variable ([`Replicas::ends`]), and the index of the
/// replica of the iteration is the variable less the first
/// ([`var_index`]). Of one the function is of a replica of
/// ([`StageCx::pinned`]), that replica alone, with no loop.
pub(super) struct Replicas {
    var: onsa_sema::LocalId,
    from: u32,
    count: u32,
    pinned: bool,
}

impl FlowLowerCx<'_> {
    /// A kept aggregate read again in its own stage would outlive the
    /// store to its field, preventing local storage reuse (§12.4, R-709).
    /// Make it there from the start. The initializer is already lowered,
    /// so the override applies only to subsequent reads in this scope.
    pub(super) fn let_field(&mut self, lw: &mut Lowerer, l: onsa_sema::LocalId, v: &Expr) -> R<Option<Expr>> {
        let stage = self.now.stage;
        if !matches!(stage, ClockStage::Init | ClockStage::Param)
            || !lw.m.tys.is_aggregate(v.ty)
            || !self.info.read_at.get(&l).is_some_and(|reads| reads.contains(&stage))
            || self.info.kept_field(l) != Some(FieldOf::Let(l))
            || !lw.m.copy(v.ty)
        {
            return Ok(None);
        }
        let state = &self.now.scopes.last().expect("flow state").state;
        let dst = sfield(lw, self.info, state, FieldOf::Let(l), v.span)?;
        self.now.local_override.insert(l.0, dst.clone());
        Ok(Some(dst))
    }

    pub(crate) fn store_let(&self, lw: &Lowerer, cx: &FnCx, l: &FlowLet, mark_at: Span, out: &mut Vec<Stmt>) -> R<()> {
        let state = &self.now.scopes[0].state;
        let span = l.span;
        for &v in &l.locals {
            let made = self.now.local_override.get(&v.0);
            if !lw.probes.is_empty()
                && let TyKind::Struct(id) = lw.m.tys.kind(state.ty)
                && let Some(&(value, mark)) = lw.probes.get(id).and_then(|p| p.fields.get(&v))
            {
                let mut dst = field(lw, state.clone(), value)?;
                let mut marked = field(lw, state.clone(), mark)?;
                for p in self.info.signal_replicas(v) {
                    let (var, from, _) = range(self.info, p, span)?;
                    let i = var_index(cx, var, from, span);
                    dst = index(dst, i.clone(), &lw.m.tys)?;
                    marked = index(marked, i, &lw.m.tys)?;
                }
                let probe = match lw.clock_locals.get(&(cx.def, v.0)) {
                    Some(c) => super::constants::local(lw, cx, c.clone())?,
                    None => made.cloned().unwrap_or_else(|| local_expr(cx, LocalId(v.0), span)),
                };
                assign(out, &dst, probe)?;
                assign(out, &marked, lit(Types::BOOL, mark_at, Lit::Bool(true)))?;
            }
            if made.is_none() {
                let scope = self.now.scopes.last().expect("flow state");
                store_field(lw, self.info, &scope.state, v, span, local_expr(cx, LocalId(v.0), span), out)?;
            }
        }
        Ok(())
    }
}

fn store_field(
    lw: &Lowerer,
    info: &FlowInfo,
    s: &Expr,
    l: onsa_sema::LocalId,
    span: Span,
    v: Expr,
    out: &mut Vec<Stmt>,
) -> R<()> {
    if let Some(of) = info.kept_field(l) {
        assign(out, &sfield(lw, info, s, of, span)?, v)?;
    }
    Ok(())
}

/// The variable of a `par`, its first value and the number of its replicas.
type Range = (onsa_sema::LocalId, u32, u32);

/// The [`Range`] of the `par` `id`.
pub(super) fn range(info: &FlowInfo, id: NodeId, span: Span) -> R<Range> {
    match info.node(id).kind {
        PlanKind::Par { var, from, count, .. } => Ok((var, from, count)),
        _ => Err(internal(span, "the replicas of no `par`")),
    }
}

/// The `par`s around `owner` (§11.11), the outermost first, each with its
/// [`range`]: the variables the stage of an event of a call there takes,
/// which its caller gives it, and their values (`FlowFns::ranges`, V-37).
pub(super) fn around(info: &FlowInfo, owner: Owner, span: Span) -> R<Vec<(NodeId, Range)>> {
    info.around(owner).into_iter().map(|p| Ok((p, range(info, p, span)?))).collect()
}

/// The replicas of the `par` `id`, and the state of the one of the
/// iteration in `state` (or it, of none).
fn replicas(lw: &Lowerer, cx: &FnCx, id: NodeId, state: &Expr, span: Span) -> R<(Replicas, Expr)> {
    let f = cx.flow.as_ref().expect("flow context");
    let (info, pinned) = (f.info, f.now.pinned.contains(&id));
    let r = Replicas { pinned, ..Replicas::all(info, id, span)? };
    let own = FieldOf::Node(id, Part::Own);
    let elem = match info.field_at(own) {
        Some(_) => index(sfield(lw, info, state, own, span)?, r.index(cx, span), &lw.m.tys)?,
        None => state.clone(),
    };
    Ok((r, elem))
}

/// The place of a replica in a local `name` at the head of the function,
/// `Unset` in `out` (V-27: each replica writes its element before it reads
/// it), of an element `ty` for each of the replicas of `pars` (the outermost
/// first) that is not pinned.
pub(super) fn replicas_place(
    cx: &mut FnCx,
    out: &mut Vec<Stmt>,
    (name, ty): (&str, CTy),
    pars: &[NodeId],
    span: Span,
    tys: &mut Types,
) -> R<Expr> {
    let f = cx.flow.as_ref().expect("flow context");
    let pars = pars.iter().filter(|p| !f.now.pinned.contains(p));
    let each = pars.map(|&p| range(f.info, p, span)).collect::<R<Vec<_>>>()?;
    let ty = each.iter().rev().fold(ty, |t, &(_, _, n)| tys.intern(TyKind::Array(t, n)));
    let l = cx.temp(name, ty);
    out.push(stmt(span, StmtKind::Let(l, Expr::new(ty, span, ExprKind::Unset))));
    let mut place = local_expr(cx, l, span);
    for (var, from, _) in each {
        place = index(place, var_index(cx, var, from, span), tys)?;
    }
    Ok(place)
}

/// The index of the replica of the variable `var` of a `par` from `from`:
/// the variable, of a `from` of 0, else `var -% from`, which does not wrap
/// and the stage of the bounds proves below their number (§9.2): the
/// variable is at least `from` in a loop over them ([`Replicas::each`]), and
/// pinned, a parameter of the values its callers give (V-37).
pub(super) fn var_index(cx: &FnCx, var: onsa_sema::LocalId, from: u32, span: Span) -> Expr {
    let id = match &cx.clock_bindings {
        Some(ids) => ids[&var.0],
        None => LocalId(var.0),
    };
    let v = local_expr(cx, id, span);
    if from == 0 {
        return v;
    }
    wrapping_binary(BinOp::Sub, v, u32_lit(span, from), span)
}

/// Each read of `from` in `c` a read of `to`: the variable of a `par` in
/// the body of the `Build` of its value, which writes it nowhere (V-28),
/// nor has a loop of its replicas (each of the iteration of one).
fn read_as(c: ChildMut<'_>, (from, to): (LocalId, LocalId)) {
    let each = &mut |c| read_as(c, (from, to));
    match c {
        ChildMut::Expr(x, ..) => {
            if let ExprKind::Local(l) = &mut x.kind {
                *l = if *l == from { to } else { *l };
            }
            expr_children_mut(x, each);
        }
        ChildMut::Block(b, ..) => block_children_mut(b, Role::Read, &mut |p| match p {
            PartMut::Stmt(s) => stmt_children_mut(s, each),
            PartMut::Value(v, _) => each(ChildMut::Expr(v, Eval::Always, Role::Read)),
        }),
        ChildMut::Place(p, role) => {
            if let Place::Local(l) = p {
                *l = if *l == from { to } else { *l };
            }
            place_children_mut(p, role, each);
        }
    }
}

impl Replicas {
    pub(super) fn all(info: &FlowInfo, id: NodeId, span: Span) -> R<Self> {
        let (var, from, count) = range(info, id, span)?;
        Ok(Self { var, from, count, pinned: false })
    }

    /// The one way the work of the body of the `par` `id` is lowered of each
    /// of its replicas, including first-replica writes to outer scopes
    /// (§11.3, §11.5, S-1582): `body` of
    /// the element of the replica of the iteration, in its scope, into the
    /// statements of a loop over them ([`Replicas::each`]), none when it
    /// makes none (the value of a `par`, [`Replicas::build`]). The scope is
    /// popped whether `body` fails or not.
    pub(super) fn scoped<T>(
        lw: &mut Lowerer,
        cx: &mut FnCx,
        (id, state, span): (NodeId, &Expr, Span),
        out: &mut Vec<Stmt>,
        body: impl FnOnce(&mut Lowerer, &mut FnCx, &Replicas, &Expr, &mut Vec<Stmt>) -> R<T>,
    ) -> R<T> {
        let (r, elem) = replicas(lw, cx, id, state, span)?;
        let mut stmts = Vec::new();
        let v = Self::in_replica(lw, cx, id, &elem, |lw, cx| body(lw, cx, &r, &elem, &mut stmts))?;
        if !stmts.is_empty() {
            r.each(out, span, stmts);
        }
        Ok(v)
    }

    /// The value of type `ty` of the `par` `id` in the scope of `state`
    /// (§11.5, §12.7): a `Build` (V-36) of an element of each replica, the
    /// value `body` gives in the scope of the replica of the element, its
    /// work before it. The variable `i` of the `par` is read there as a
    /// local `__i` of its own ([`read_as`]), which the loops of its replicas
    /// out of it define not: the variable of the `Build`, of a `from` of 0,
    /// else that `+% from`. The index of the replica is [`var_index`] of it
    /// still. Of a replica pinned no value of a `par` is read (E0815).
    pub(super) fn build(
        lw: &mut Lowerer,
        cx: &mut FnCx,
        (id, state, span, ty): (NodeId, &Expr, Span, CTy),
        body: impl FnOnce(&mut Lowerer, &mut FnCx) -> R<Expr>,
    ) -> R<Expr> {
        let (r, elem) = replicas(lw, cx, id, state, span)?;
        if r.pinned {
            return Err(internal(span, "the value of a `par` of a replica pinned (E0815)"));
        }
        let i = LocalId(r.var.0);
        let own = cx.temp(&format!("__{}", cx.locals[i.0 as usize].name), Types::U32);
        let (var, mut stmts) = (if r.from == 0 { own } else { cx.temp("__k", Types::U32) }, Vec::new());
        if var != own {
            let k = wrapping_binary(BinOp::Add, local_expr(cx, var, span), u32_lit(span, r.from), span);
            stmts.push(stmt(span, StmtKind::Let(own, k)));
        }
        let v = Self::in_replica(lw, cx, id, &elem, body)?;
        let mut body = Block { stmts, value: Some(Box::new(v)) };
        read_as(ChildMut::Block(&mut body, Scope::Opens, Eval::Loop), (i, own));
        Ok(Expr::new(ty, span, ExprKind::Build { var, n: r.count, body, call: false }))
    }

    fn in_replica<T>(
        lw: &mut Lowerer,
        cx: &mut FnCx,
        id: NodeId,
        elem: &Expr,
        body: impl FnOnce(&mut Lowerer, &mut FnCx) -> R<T>,
    ) -> R<T> {
        let f = cx.flow.as_mut().expect("flow context");
        let fields = f.info.fields_of(Owner::Par(id));
        for field in fields {
            if let FieldOf::Let(l) = field.of
                && f.info.from_state(Kept::Local(l), f.now.stage)
            {
                let v = sfield(lw, f.info, elem, field.of, elem.span)?;
                f.now.local_override.insert(l.0, v);
            }
        }
        f.push_scope(elem.clone());
        let done = body(lw, cx);
        let now = &mut cx.flow.as_mut().expect("flow context").now;
        now.scopes.pop();
        for field in fields {
            if let FieldOf::Let(l) = field.of {
                now.local_override.remove(&l.0);
            }
        }
        done
    }

    /// The index of the replica of the iteration ([`var_index`]).
    pub(super) fn index(&self, cx: &FnCx, span: Span) -> Expr {
        var_index(cx, self.var, self.from, span)
    }

    /// The range of the loop over them, the one place of it: `from..<from +
    /// count` when that end fits in `U32`, else `from..=from + count - 1`
    /// (a last of `U32`'s maximum, S-257), so no end past the last is made.
    /// Its end, and whether it is closed.
    fn ends(&self) -> (u32, bool) {
        match self.from.checked_add(self.count) {
            Some(end) => (end, false),
            // Past `U32`, so `count` is not 0.
            None => (self.from.wrapping_add(self.count.wrapping_sub(1)), true),
        }
    }

    /// The body `stmts` in a loop over them, of the variable of the `par`,
    /// into `out`; of the one of the function, as it is.
    pub(super) fn each(&self, out: &mut Vec<Stmt>, span: Span, mut stmts: Vec<Stmt>) {
        if self.pinned {
            return out.append(&mut stmts);
        }
        let (local, (hi, inclusive)) = (LocalId(self.var.0), self.ends());
        let (lo, hi, body) = (u32_lit(span, self.from), u32_lit(span, hi), Block { stmts, value: None });
        out.push(stmt(span, StmtKind::ForRange { local, lo, hi, body, inclusive }));
    }
}

// ---------------------------------------------------------------- generated functions

/// A generated function under construction.
pub(super) struct Gen<'b> {
    pub(super) cx: FnCx<'b>,
    pub(super) params: Vec<Param>,
    pub(super) stmts: Vec<Stmt>,
    pub(super) span: Span,
}

impl<'b> Gen<'b> {
    pub(super) fn new(
        lw: &mut Lowerer<'b>,
        shape: &FlowShape,
        info: &'b FlowInfo,
        stage: ClockStage,
        ret: CTy,
    ) -> R<Gen<'b>> {
        Gen::of(lw, (shape.id.flow, shape.span), info, stage, ret)
    }

    /// [`Gen::new`] of the flow `def` declared at `span`, with no shape.
    pub(super) fn of(
        lw: &mut Lowerer<'b>,
        (def, span): (DefId, Span),
        info: &'b FlowInfo,
        stage: ClockStage,
        ret: CTy,
    ) -> R<Gen<'b>> {
        let mut cx = FnCx::new(lw, def, Vec::new(), &info.body, Ret::Made(ret))?;
        for (l, &c) in info.clocks.locals.iter() {
            let local = cx.locals.get_mut(l.0 as usize).ok_or_else(|| internal(span, "a clock of no local"))?;
            local.ty = burst_ty(Some(c), local.ty, &mut lw.m.tys);
        }
        cx.flow = Some(FlowLowerCx {
            info,
            sample_rate_calls: info.sample_rate_calls.iter().copied().collect(),
            sample_tick_calls: info.sample_tick_calls.iter().copied().collect(),
            events: Vec::new(),
            now: StageCx {
                stage,
                local_override: HashMap::new(),
                saved: HashMap::new(),
                expr_override: HashMap::new(),
                done: HashMap::new(),
                saving: false,
                walked: HashSet::new(),
                guards: None,
                heads: Vec::new(),
                sample_rate: lit(Types::float(FloatKind::F32), span, Lit::F32(0.0)),
                source: None,
                pinned: Vec::new(),
                gave: None,
                time: Vec::new(),
                scopes: Vec::new(),
            },
        });
        Ok(Gen { cx, params: Vec::new(), stmts: Vec::new(), span })
    }

    pub(super) fn flow(&mut self) -> &mut FlowLowerCx<'b> {
        self.cx.flow.as_mut().expect("flow context")
    }

    pub(super) fn param(&mut self, name: &str, mode: Mode, ty: CTy) -> Expr {
        let l = self.cx.temp(name, ty);
        self.params.push(Param { local: l, mode, ty });
        local_expr(&self.cx, l, self.span)
    }

    /// Bind a sema local as a parameter (its Core local already exists).
    pub(super) fn param_local(&mut self, l: LocalId, mode: Mode) {
        let ty = self.cx.locals[l.0 as usize].ty;
        self.params.push(Param { local: l, mode, ty });
    }

    /// Parameters as declared by sema for a member (§11.6), as expressions
    /// in their order.
    pub(super) fn bind_member(&mut self, lw: &mut Lowerer, shape: &FlowShape, f: FlowFn) -> R<Vec<Expr>> {
        let d = generated_fn(lw.a, &shape.flow, f).ok_or_else(|| internal(self.span, format!("flow without {f:?}")))?;
        let DefKind::Fn(f) = &lw.a.def(d).kind else { return Err(internal(self.span, "member is not a function")) };
        f.params.iter().map(|p| Ok(self.param(&p.name, core_mode(p.mode), lw.core_ty(p.ty, &[], p.span)?))).collect()
    }

    pub(super) fn temp(&mut self, name: &str, ty: CTy) -> Expr {
        let l = self.cx.temp(name, ty);
        local_expr(&self.cx, l, self.span)
    }

    pub(super) fn let_(&mut self, name: &str, value: Expr) -> Expr {
        let l = self.cx.temp(name, value.ty);
        self.stmts.push(stmt(self.span, StmtKind::Let(l, value)));
        local_expr(&self.cx, l, self.span)
    }

    /// The inputs of the stage of the function, read from `from` (`cfg` of
    /// `init`, `p` of `ctl`) at their places; those the state keeps are
    /// also stored.
    pub(super) fn inputs_from(
        &mut self,
        lw: &mut Lowerer,
        shape: &FlowShape,
        info: &FlowInfo,
        from: &Expr,
        state: &Expr,
    ) -> R<()> {
        let stage = self.flow().now.stage;
        for i in shape.inputs.iter().filter(|i| i.stage == stage) {
            let v = field(lw, from.clone(), i.at)?;
            self.flow().now.local_override.insert(i.local.0, v.clone());
            self.store(lw, info, state, i.local, i.decl.span, v)?;
        }
        Ok(())
    }

    /// Keep the planned value and, independently, the last computed value
    /// for audition. Neither store changes where a later read gets its value.
    pub(super) fn store(
        &mut self,
        lw: &Lowerer,
        info: &FlowInfo,
        state: &Expr,
        local: onsa_sema::LocalId,
        span: Span,
        v: Expr,
    ) -> R<()> {
        if !lw.probes.is_empty()
            && let TyKind::Struct(id) = lw.m.tys.kind(state.ty)
            && let Some(&pair) = lw.probes.get(id).and_then(|p| p.fields.get(&local))
        {
            self.write_probe(lw, state, pair, v.clone())?;
        }
        store_field(lw, info, state, local, span, v, &mut self.stmts)
    }

    pub(super) fn write_probe(&mut self, lw: &Lowerer, state: &Expr, (value, mark): (u32, u32), v: Expr) -> R<()> {
        assign(&mut self.stmts, &field(lw, state.clone(), value)?, v)?;
        assign(&mut self.stmts, &field(lw, state.clone(), mark)?, lit(Types::BOOL, self.span, Lit::Bool(true)))
    }

    /// Overrides for the locals this phase reads from the state, and for
    /// `sample_rate()` (S-05, [`FlowInfo::from_state`]).
    pub(super) fn state_overrides(&mut self, lw: &mut Lowerer, info: &FlowInfo, state: &Expr) -> R<()> {
        let stage = self.flow().now.stage;
        for of in info.fields.iter().map(|f| f.of) {
            if let FieldOf::Input(l) | FieldOf::Let(l) = of
                && info.from_state(Kept::Local(l), stage)
            {
                let f = sfield(lw, info, state, of, self.span)?;
                self.flow().now.local_override.insert(l.0, f);
            }
        }
        if info.from_state(Kept::SampleRate, stage) {
            let f = sfield(lw, info, state, FieldOf::SampleRate, self.span)?;
            self.flow().now.sample_rate = f;
        }
        Ok(())
    }

    /// The `let`s of the stage of this phase in order, those the state
    /// keeps also stored, and the work of this stage in the others and in
    /// the output last, at their places (§11.3, S-1233; [`super::hoist::work`]):
    /// in each that holds some (`FlowInfo::work_in`).
    pub(super) fn stage_lets(&mut self, lw: &mut Lowerer, info: &FlowInfo, state: &Expr) -> R<()> {
        let stage = self.flow().now.stage;
        for (k, l) in info.direct_lets() {
            if l.stage.stage().map(|at| info.run_stage(at)) != Some(stage) {
                if info.work_in(k, stage) {
                    super::hoist::work(lw, &mut self.cx, info, l.init, stage, state, &mut self.stmts)?;
                }
                continue;
            }
            let v = lower_expr(lw, &mut self.cx, l.init)?;
            bind_let(lw, &mut self.cx, (l.pat, l.init), (v, None), &mut self.stmts)?;
            let flow = self.cx.flow.as_ref().expect("flow context");
            flow.store_let(lw, &self.cx, l, self.span, &mut self.stmts)?;
        }
        if let Some(out) = info.output.filter(|_| info.work_in(info.output_index(), stage)) {
            super::hoist::work(lw, &mut self.cx, info, out, stage, state, &mut self.stmts)?;
        }
        Ok(())
    }

    pub(super) fn finish(self, lw: &mut Lowerer, fid: FnId, ret: CTy, rt: bool, value: Option<Expr>) {
        let body = Block { stmts: self.stmts, value: value.map(Box::new) };
        lw.fill_fn(fid, self.params, ret, rt, self.cx.locals, Some(body));
    }
}
