//! Lowering of function bodies: expressions (T3-3).

use super::*;

// ---------------------------------------------------------------- expressions

/// `e` lowered, its value taken where sema says so ([`consumed`]), and
/// converted where the types stage recorded a tail at a view (§5.3,
/// [`onsa_sema::body::View`]): the one place of the conversions.
pub(crate) fn lower_expr(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId) -> R<Expr> {
    Ok(lower_taken(lw, cx, e, true)?.0)
}

/// The head `e` of a `let` that takes a value apart, of a `match`, a `for`
/// or a `?`, its parentheses and its `move` let go: a place stays one, not
/// taken, whose parts the bindings and the tests read (W8-04). The head is
/// lowered once, and these alone copy it: no `Move` is made twice. With
/// it, what sema records its consumption does (none of a value made): the
/// owned bindings move the parts they take, or copy them of a `Dup`; of a
/// path taken out of a value made (`drops::take_out`), none: it is one.
pub(super) fn lower_head(lw: &mut Lowerer, cx: &mut FnCx, mut e: ExprId) -> R<(Expr, Option<Outcome>)> {
    let mut how = cx.info.outcomes.get(&e).copied();
    while let AK::Move(inner) = cx.expr(e).kind {
        e = inner;
        how = how.or(cx.info.outcomes.get(&e).copied());
    }
    let (x, made) = lower_taken(lw, cx, e, false)?;
    Ok((x, how.filter(|_| !made)))
}

/// The head `x` of the owned `for` or `match` whose head is `head` as
/// written, of what its consumption does (`how`): where sema records that
/// a place it overlaps is written while it is open (R-548, §5.4, §7,
/// `BodyInfo::rewritten`), in the body of the `for` or a guard, or in an
/// arm's body of a value not Copy at the instance (whose rest no binding
/// takes is read after), taken once, `let name = take(p, how)` (a copy of
/// a Copy one, else its `Move` or `Dup`), and read of that local, which
/// sema has no record of; else as it is.
pub(super) fn kept_head(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    head: ExprId,
    (x, how): (Expr, Option<Outcome>),
    out: &mut Vec<Stmt>,
    name: &str,
) -> (Expr, Option<Outcome>) {
    let rewritten = cx.info.rewritten.get(&head).is_some_and(|r| r.again || r.arm && !lw.m.copy(x.ty));
    if !rewritten {
        return (x, how);
    }
    let Some(p) = x.as_place() else { return (x, how) };
    let (ty, span) = (x.ty, x.span);
    let t = cx.temp(name, ty);
    out.push(stmt(span, StmtKind::Let(t, take(&mut lw.m, x, Some(p), how))));
    (local_expr(cx, t, span), None)
}

/// The value `x`, of the place `p` (none: no place), taken as its
/// consumption `how` says (W8-04, the one map of it, D-15): of a place of a
/// type not Copy as made (of an instance of a generic too, so a Copy one
/// reads: decision 1, 3), a move (`Move`, `Release`, or of a head no record:
/// a value made) is a `Move`, a copy a `Dup`; a path taken out (`TakeOut`)
/// that `drops::take_out` let be (its root of no kind of drop at the
/// instance) is read, as a `Move` of a path is refused on the base of an
/// index by V-11; so is a value of no place: its tails are taken in it.
pub(super) fn take(m: &mut Module, x: Expr, p: Option<Place>, how: Option<Outcome>) -> Expr {
    let kind = match (p, how) {
        (Some(_), how) if read_out(how) => return x,
        (None, _) => return x,
        (Some(_), _) if m.copy(x.ty) => return x,
        (Some(p), Some(Outcome::Dup)) => ExprKind::Dup(p),
        (Some(p), _) => ExprKind::Move(p),
    };
    Expr::new(x.ty, x.span, kind)
}

/// Whether a place consumed as `how` is read, not taken ([`take`]): a
/// path taken out (`TakeOut`).
pub(super) fn read_out(how: Option<Outcome>) -> bool {
    matches!(how, Some(Outcome::TakeOut))
}

/// [`lower_expr`], its value taken when `take`: the temporaries it ends
/// dropped after it, and it named when it is one (`drops::end`,
/// `drops::name`, W8-04 U4-2), before it is converted to a view; a path
/// taken out of a value made, its rest dropped (`drops::take_out`), and
/// whether it is.
fn lower_taken(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId, take: bool) -> R<(Expr, bool)> {
    let (hole, held) = (Hole::Expr(cx.module, e), cx.held.len());
    let x = if lw.holes.contains(&hole) {
        // An expression that uses an unsupported feature (S-67): a fresh
        // local of its type stands for it, so lowering reaches the next one.
        // The Core is dropped (`lower_with`).
        let span = cx.expr(e).span;
        let ty = lw.core_ty(cx.value_ty(e)?, &cx.args, span)?;
        cx.placeholder = true;
        let l = cx.temp("__unsupported", ty);
        local_expr(cx, l, span)
    } else {
        lower_expr_at(lw, cx, e).map_err(|f| at_hole(f, hole))?
    };
    let (x, made) = super::super::drops::take_out(lw, cx, e, x)?;
    let x = if take { consumed(lw, cx, e, x) } else { x };
    let x = super::super::drops::end(lw, cx, held, e, x)?;
    let x = super::super::drops::name(lw, cx, e, x);
    let x = match cx.info.views.get(&e) {
        Some(v) if v.tail => {
            let to = lw.core_ty(v.to, &cx.args, x.span)?;
            super::call::coerce(lw, cx, x, to, core_mode(v.mode))?
        }
        _ => x,
    };
    Ok((x, made))
}

/// `x`, the lowered `e`, where sema records what a consumption of it does
/// (`BodyInfo::outcomes`, W8-04), taken so ([`take`]). Core reads no
/// position (D-15).
fn consumed(lw: &mut Lowerer, cx: &FnCx, e: ExprId, x: Expr) -> Expr {
    let Some(&o) = cx.info.outcomes.get(&e) else { return x };
    let p = x.as_place();
    take(&mut lw.m, x, p, Some(o))
}

fn lower_expr_at(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId) -> R<Expr> {
    let span = cx.expr(e).span;
    // A choice can read an earlier constant inside its subject (a block's tail).
    if cx.clock_bindings.is_some()
        && let Some(v) = flow::constants::read(lw, cx, e, span)?
    {
        return Ok(v);
    }
    // Flow bodies (T3-5): stateful nodes, `sample_rate()` and `par` are
    // lowered by the flow lowering, not by the rules below.
    if cx.flow.is_some()
        && let Some(v) = super::flow::lower_flow_expr(lw, cx, e)?
    {
        return Ok(v);
    }
    let clock = cx.flow.as_ref().and_then(|f| f.info.clocks.exprs.get(&e).copied());
    let at = match cx.expr(e).kind {
        AK::Par { .. } | AK::Repeat { .. } => lw.instance_at(&cx.args).unwrap_or(span),
        _ => span,
    };
    let ty = lw.core_ty(cx.value_ty(e)?, &cx.args, at)?;
    let ty = super::flow::burst_ty(clock, ty, &mut lw.m.tys);
    // Resolved names first (locals, consts, variants, builtin constants).
    if let Some(t) = cx.info.targets.get(&e).cloned()
        && !matches!(cx.expr(e).kind, AK::Call { .. })
    {
        return lower_target_value(lw, cx, e, t, ty);
    }
    let kind = match &cx.expr(e).kind {
        AK::Lit(l) => match l {
            ALit::Int { value, .. } => ExprKind::Lit(Lit::Int(*value as i128)),
            ALit::Float { text } => match *lw.m.tys.kind(ty) {
                TyKind::Float(k) => ExprKind::Lit(float_text(text, k, span)?),
                _ => return Err(internal(span, "float literal type")),
            },
            ALit::Char(c) => ExprKind::Lit(Lit::Char(*c)),
            ALit::Bool(b) => ExprKind::Lit(Lit::Bool(*b)),
            ALit::Str(s) => match *lw.m.tys.kind(ty) {
                TyKind::Struct(id) => crate::lower::fixed_str::value(lw, cx, s, id, span)?,
                // A `Str` stopped the unit at the type, above.
                _ => return Err(internal(span, "a string literal of a type of no `FixedStr`")),
            },
        },
        AK::Path(_) => return Err(internal(span, "unresolved path")),
        AK::Hole => return Err(internal(span, "typed hole")),
        // Lowering runs only on a package without diagnostics, and a failed
        // item has a syntax diagnostic (S-59).
        AK::Error => onsa_diag::internal::bug(Some(span), "lowering met a body a syntax error left unread"),
        // The type arguments after a name (`None::[I32]`, `id::[U8]`, §4.5):
        // the types stage decided its type and its target, at the name.
        AK::Move(inner) | AK::TypeArgs { base: inner, .. } => return lower_expr(lw, cx, *inner),
        AK::Tuple(elems) if elems.is_empty() => ExprKind::Lit(Lit::Unit),
        AK::Tuple(elems) | AK::Array(elems) => {
            let (mut w, mut out) = (Waiting::new(lw, cx, e, elems)?, Vec::new());
            for &y in elems {
                let x = lower_expr(lw, cx, y)?;
                out.push(w.put(lw, cx, (y, x), Slot::Own));
            }
            let tuple = matches!(cx.expr(e).kind, AK::Tuple(_));
            let kind = if tuple { ExprKind::Tuple(out) } else { ExprKind::Array(out) };
            return Ok(w.finish(cx, Expr::new(ty, span, kind)));
        }
        AK::Repeat { elem, .. } => {
            let TyKind::Array(_, n) = *lw.m.tys.kind(ty) else { return Err(internal(span, "repeat type")) };
            ExprKind::Repeat { elem: Box::new(lower_expr(lw, cx, *elem)?), n }
        }
        AK::Struct { fields, .. } => {
            let TyKind::Struct(id) = *lw.m.tys.kind(ty) else { return Err(internal(span, "struct literal type")) };
            // In the order written (§3.5), then the fields the last `...`
            // fills, in the order of the declaration.
            let n = lw.struct_fields(id).len();
            let (mut out, mut written) = (Vec::with_capacity(n), vec![false; n]);
            let values: Vec<ExprId> = fields.iter().map(|f| f.1).collect();
            let mut w = Waiting::new(lw, cx, e, &values)?;
            for (name, v) in fields {
                let k = lw.struct_fields(id).iter().position(|(m, _)| *m == name.name);
                let k = k.ok_or_else(|| internal(name.span, format!("no field `{}`", name.name)))?;
                written[k] = true;
                let x = lower_expr(lw, cx, *v)?;
                out.push((k as u32, w.put(lw, cx, (*v, x), Slot::Own)));
            }
            for k in (0..n).filter(|&k| !written[k]) {
                let name = lw.struct_fields(id)[k].0.clone();
                out.push((k as u32, crate::lower::derived::filled_field(lw, id, &name, span)?));
            }
            return Ok(w.finish(cx, Expr::new(ty, span, ExprKind::Struct { ty: id, fields: out })));
        }
        AK::Block(b) => {
            let blk = lower_block(lw, cx, b, ty)?;
            if ty == Types::UNIT && blk.stmts.is_empty() { ExprKind::Lit(Lit::Unit) } else { ExprKind::Block(blk) }
        }
        AK::If { cond, then, else_, .. } => {
            let c = lower_expr(lw, cx, *cond)?;
            let t = fit_value(lower_block_expr(lw, cx, *then)?, ty, &lw.m.tys)?;
            let el = match else_ {
                Some(el) => fit_value(lower_block_expr(lw, cx, *el)?, ty, &lw.m.tys)?,
                None => Block::default(),
            };
            if ty == Types::UNIT {
                let s = stmt(span, StmtKind::If(c, drop_value(t), drop_value(el)));
                ExprKind::Block(Block { stmts: vec![s], value: None })
            } else {
                ExprKind::IfExpr { cond: Box::new(c), then: t, else_: el }
            }
        }
        AK::Match { scrutinee, arms, .. } => return lower_match(lw, cx, e, *scrutinee, arms, ty),
        AK::Closure { .. } => return super::closure::closure_value(lw, cx, e, ty, span),
        // `e at k` is the value of `e` (§11.3): the clock is the flow
        // lowering's, from the rates of sema.
        AK::At { expr: inner, .. } => return lower_expr(lw, cx, *inner),
        // `^y` has the `Target::Local` of `y`, lowered above.
        AK::Feedback(_) => return Err(internal(span, "a feedback reference without its local")),
        // The checks stop them (E0200 `EffectHandlers`, `Unsafe`).
        AK::Handle { .. } | AK::Unsafe(_) => return Err(internal(span, "a handler or an `unsafe` block checked")),
        // A `par` outside a flow body (§7).
        AK::Par { var, body, .. } => return lower_par(lw, cx, e, (var.span, *body), ty),
        &AK::Binary { op, op_span, lhs, rhs } => return lower_binary(lw, cx, e, (op, op_span), lhs, rhs, ty),
        AK::Cast { expr: inner, .. } => {
            let x = lower_expr(lw, cx, *inner)?;
            if x.ty == ty {
                return Ok(x);
            }
            ExprKind::Cast(Box::new(x))
        }
        AK::Unary { op, expr: inner } => {
            let x = lower_expr(lw, cx, *inner)?;
            match op {
                // A negative literal is a literal (`-128` fits `I8`; no run-time negation).
                // Sema decided which `-` belong to a literal (§4.7, S-227); every other
                // `-` negates a value and panics at `MIN` (`-(I32.MIN)`, `-(-2147483648)`, R-03).
                AUnOp::Neg if cx.info.neg_literals.contains(&e) => match &x.kind {
                    ExprKind::Lit(Lit::Int(v)) => ExprKind::Lit(Lit::Int(-v)),
                    ExprKind::Lit(Lit::F32(v)) => ExprKind::Lit(Lit::F32(-v)),
                    ExprKind::Lit(Lit::F64(v)) => ExprKind::Lit(Lit::F64(-v)),
                    _ => return Err(internal(span, "a negative literal whose operand did not lower to a literal")),
                },
                AUnOp::Neg => ExprKind::Unary(UnOp::Neg, Box::new(x)),
                AUnOp::Not => ExprKind::Unary(UnOp::Not, Box::new(x)),
            }
        }
        AK::Call { callee, args, .. } => return lower_call(lw, cx, e, *callee, args, ty),
        AK::Field { base, name } => {
            let b = lower_expr(lw, cx, *base)?;
            return inside(lw, cx, b, |lw, _, b| field_by_name(lw, b, &name.name, span));
        }
        AK::TupleIndex { base, index, .. } => {
            let b = lower_expr(lw, cx, *base)?;
            return inside(lw, cx, b, |lw, _, b| field(lw, b, *index));
        }
        AK::Index { base, index: i } => {
            let b = lower_expr(lw, cx, *base)?;
            let i = lower_expr(lw, cx, *i)?;
            // The whole `xs[i]`, not its base: the position of its panic
            // (§18.1, S-233).
            return inside(lw, cx, b, |lw, _, b| {
                let mut x = index(b, i, &lw.m.tys)?;
                x.span = span;
                Ok(x)
            });
        }
        AK::Try(inner) => return lower_try(lw, cx, e, *inner, ty, span),
        AK::Range(_) => return Err(internal(span, "range outside a loop head")),
    };
    Ok(Expr::new(ty, span, kind))
}

fn lower_target_value(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId, t: Target, ty: CTy) -> R<Expr> {
    let span = cx.expr(e).span;
    if let Target::Local(l) = t
        && let Some((root, path)) = cx.flow.as_ref().and_then(|f| f.info.aliases.get(&l))
    {
        use onsa_sema::flow::Proj;
        let mut value = lower_expr(lw, cx, *root)?;
        for step in path {
            value = match step {
                Proj::Field(name) => field_by_name(lw, value, name, span)?,
                Proj::Elem(i) => field(lw, value, *i)?,
                _ => return Err(internal(span, "a non-field step in a clock alias")),
            };
        }
        return Ok(value);
    }
    if let Target::Local(l) = t
        // At a stage an arm still binds its own locals, including in its guard.
        && (cx.clock_bindings.is_some()
            || cx.flow.is_some() && cx.info.locals[l.0 as usize].kind != onsa_sema::body::LocalKind::MatchBind)
    {
        if let Some(v) = lw.clock_locals.get(&(cx.def, l.0)) {
            return flow::constants::local(lw, cx, Expr { span, ..v.clone() });
        }
        if let Some(ids) = &cx.clock_bindings {
            let id = ids.get(&l.0).ok_or_else(|| internal(span, "unbound local in a clock initializer"))?;
            return Ok(local_expr(cx, *id, span));
        }
    }
    if let Target::Local(l) = t
        && let Some(f) = &cx.flow
        && let Some(v) = f.now.local_override.get(&l.0)
    {
        return Ok(v.clone());
    }
    if let Target::Local(l) = t
        && let Some(v) = cx.guarded.get(&l.0).and_then(|g| g.read.as_ref())
    {
        return Ok(v.clone());
    }
    let kind = match t {
        Target::Local(l) => ExprKind::Local(LocalId(l.0)),
        Target::ConstParam(i) => match cx.args.get(i as usize) {
            Some(GenericArg::Const(n)) => ExprKind::Lit(Lit::Int(*n as i128)),
            _ => return Err(internal(span, "unbound const parameter")),
        },
        Target::Const { def, of, inst } => {
            let (def, gargs) = lw.instance_target(def, of, inst, cx, span)?;
            ExprKind::Const(lw.const_id(def, gargs, span)?)
        }
        Target::Variant { index, .. } => match *lw.m.tys.kind(ty) {
            TyKind::Enum(id) => ExprKind::Variant { ty: id, tag: index, fields: Vec::new() },
            // Of a payload, a function value (§4.4).
            _ => return super::call::ctor_value(lw, index, ty, span),
        },
        Target::Fn { def, of, inst } => return super::call::fn_value(lw, cx, (def, of, inst), ty, span),
        // `panic` is no value: sema's E0308 stops `let f = panic`.
        Target::Panic | Target::Method { .. } | Target::Value => {
            return Err(internal(span, "call target on a non-call"));
        }
    };
    Ok(Expr::new(ty, span, kind))
}

fn lower_binary(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    e: ExprId,
    (op, op_span): (ABinOp, Span),
    lhs: ExprId,
    rhs: ExprId,
    ty: CTy,
) -> R<Expr> {
    let sp = cx.expr(e).span;
    let l = lower_expr(lw, cx, lhs)?;
    // The right operand of `&&` and `||` is a scope a backend opens.
    let r = match op.group() {
        OpGroup::And | OpGroup::Or => cx.scoped(|cx| lower_expr(lw, cx, rhs))?,
        _ => lower_expr(lw, cx, rhs)?,
    };
    // One arm for each operator in the two inner matches, without a `_`, so
    // that a new one must say.
    let not_in_group = || internal(op_span, "an operator out of its group");
    let out = match op.group() {
        OpGroup::And | OpGroup::Or => {
            let lop = if op.group() == OpGroup::And { LogicOp::And } else { LogicOp::Or };
            Expr::new(Types::BOOL, sp, ExprKind::Logic { op: lop, lhs: Box::new(l), rhs: Box::new(r) })
        }
        OpGroup::Comparison => comparison(lw, (op, op_span), l, r, sp)?,
        OpGroup::Additive | OpGroup::Multiplicative | OpGroup::Remainder | OpGroup::Bitwise => {
            let (bop, overflow) = match op {
                ABinOp::Add => (BinOp::Add, Overflow::Checked),
                ABinOp::Sub => (BinOp::Sub, Overflow::Checked),
                ABinOp::Mul => (BinOp::Mul, Overflow::Checked),
                ABinOp::Div => (BinOp::Div, Overflow::Checked),
                ABinOp::Rem => (BinOp::Rem, Overflow::Checked),
                ABinOp::WrapAdd => (BinOp::Add, Overflow::Wrap),
                ABinOp::WrapSub => (BinOp::Sub, Overflow::Wrap),
                ABinOp::WrapMul => (BinOp::Mul, Overflow::Wrap),
                ABinOp::SatAdd => (BinOp::Add, Overflow::Sat),
                ABinOp::SatSub => (BinOp::Sub, Overflow::Sat),
                ABinOp::SatMul => (BinOp::Mul, Overflow::Sat),
                ABinOp::BitAnd => (BinOp::BitAnd, Overflow::Checked),
                ABinOp::BitOr => (BinOp::BitOr, Overflow::Checked),
                ABinOp::BitXor => (BinOp::BitXor, Overflow::Checked),
                ABinOp::Shl => (BinOp::Shl, Overflow::Checked),
                ABinOp::Shr => (BinOp::Shr, Overflow::Checked),
                ABinOp::Eq
                | ABinOp::Ne
                | ABinOp::Lt
                | ABinOp::Le
                | ABinOp::Gt
                | ABinOp::Ge
                | ABinOp::And
                | ABinOp::Or => return Err(not_in_group()),
            };
            let t = l.ty;
            if let TyKind::Float(k) = *lw.m.tys.kind(t)
                && bop == BinOp::Rem
            {
                Expr::new(
                    t,
                    sp,
                    ExprKind::Prim {
                        prim: Prim::Math(MathFn::Fmod, k),
                        args: vec![Arg { mode: Mode::Borrow, expr: l }, Arg { mode: Mode::Borrow, expr: r }],
                    },
                )
            } else {
                Expr::new(t, sp, ExprKind::Binary { op: bop, overflow, lhs: Box::new(l), rhs: Box::new(r) })
            }
        }
    };
    if out.ty != ty {
        return Err(internal(sp, "binary operator type"));
    }
    Ok(out)
}

/// The comparison `op` of the lowered operands `l` and `r` (§3.1), at `sp`:
/// the one form of a comparison, of the binary operator and of an `assert`
/// that shows its values (S-1261, D-15).
pub(super) fn comparison(lw: &mut Lowerer, (op, op_span): (ABinOp, Span), l: Expr, r: Expr, sp: Span) -> R<Expr> {
    let not_in_group = || internal(op_span, "an operator out of its group");
    let cop = match op {
        ABinOp::Eq => CmpOp::Eq,
        ABinOp::Ne => CmpOp::Ne,
        ABinOp::Lt => CmpOp::Lt,
        ABinOp::Le => CmpOp::Le,
        ABinOp::Gt => CmpOp::Gt,
        ABinOp::Ge => CmpOp::Ge,
        ABinOp::Add
        | ABinOp::Sub
        | ABinOp::Mul
        | ABinOp::Div
        | ABinOp::Rem
        | ABinOp::WrapAdd
        | ABinOp::WrapSub
        | ABinOp::WrapMul
        | ABinOp::SatAdd
        | ABinOp::SatSub
        | ABinOp::SatMul
        | ABinOp::And
        | ABinOp::Or
        | ABinOp::BitAnd
        | ABinOp::BitOr
        | ABinOp::BitXor
        | ABinOp::Shl
        | ABinOp::Shr => return Err(not_in_group()),
    };
    if super::eq::compared_directly(l.ty, &lw.m.tys) {
        super::eq::compare(cop, l, r, sp)
    } else if matches!(cop, CmpOp::Eq | CmpOp::Ne) {
        let call = super::eq::eq_expr(lw, l, r, sp, op_span)?;
        Ok(if cop == CmpOp::Eq { call } else { Expr::new(Types::BOOL, sp, ExprKind::Unary(UnOp::Not, Box::new(call))) })
    } else {
        let o = super::ord::ord_expr(lw, l, r, sp, op_span)?;
        super::ord::ordering(cop, o, sp)
    }
}

/// The `par` `e` outside a flow body (§7), of the type `ty` and the index
/// declared at `var`: `build __i < N { let i = __i +% a; body }`, as
/// `array.from_fn` (no `+%` of an `a` of 0; it does not overflow, as both
/// bounds must fit in `U32`). `N` is of the instance's type. Its copies are made in order.
fn lower_par(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId, (var, body): (Span, ExprId), ty: CTy) -> R<Expr> {
    let span = cx.expr(e).span;
    let (&TyKind::Array(elem, n), Some(&(lo, hi))) = (lw.m.tys.kind(ty), cx.info.pars.get(&e)) else {
        return Err(internal(span, "a `par` the check did not record"));
    };
    let at = lw.instance_at(&cx.args).unwrap_or(span);
    let from = lw.const_value(lo, &cx.args, at)?;
    // Even an end cancelled out of the count must fit (§7).
    lw.const_value(hi, &cx.args, at)?;
    let (i, l) = (cx.temp("__i", Types::U32), cx.local_by_span(var)?);
    let l = if cx.clock_bindings.is_some() {
        let id = cx.temp(&cx.info.locals[l.0 as usize].name, Types::U32);
        cx.clock_bindings.as_mut().unwrap().insert(l.0, id);
        id
    } else {
        l
    };
    let mut index = local_expr(cx, i, span);
    if from != 0 {
        index = wrapping_binary(BinOp::Add, index, u32_lit(span, from), span);
    }
    let blk = lower_block_expr(lw, cx, body)?;
    let stmts = std::iter::once(stmt(span, StmtKind::Let(l, index))).chain(blk.stmts).collect();
    // A body of `()` has none (`scope_block`): its value is `()`.
    let value = match blk.value {
        Some(v) => *v,
        None if elem == Types::UNIT => Expr::new(elem, span, ExprKind::Lit(Lit::Unit)),
        None => return Err(internal(span, "a `par` without a value")),
    };
    let body = Block { stmts, value: Some(Box::new(value)) };
    Ok(Expr::new(ty, span, ExprKind::Build { var: i, n, body, call: false }))
}

fn lower_try(lw: &mut Lowerer, cx: &mut FnCx, e: ExprId, inner: ExprId, ty: CTy, span: Span) -> R<Expr> {
    let (v, how) = lower_head(lw, cx, inner)?;
    // `?` leaves the innermost function (S-192), as `return` does: not one
    // `from_fn` expands (N1, `BodyInfo::exits`).
    if cx.inline_depth > 0 {
        return Err(internal(span, "a `?` in an anonymous function `array.from_fn` expands"));
    }
    let TyKind::Enum(id) = *lw.m.tys.kind(v.ty) else { return Err(internal(span, "`?` on a non-enum")) };
    let Some(&TryArms { keep, exit }) = cx.info.tries.get(&e) else {
        return Err(internal(span, "a `?` the check did not record"));
    };
    let TyKind::Enum(ret_id) = *lw.m.tys.kind(cx.ret) else {
        return Err(internal(span, "`?` in a function without Option / Result"));
    };
    let mut stmts = Vec::new();
    let tmp = materialize(cx, v, &mut stmts, "__try", &mut lw.m);
    // `exit` returns itself, with its elements; `keep` gives its element.
    // The operand is consumed (§5.2): each, of a type not Copy, is taken
    // from its place (W8-04), copied of an operand copied.
    let n = lw.enum_variants(id)[exit as usize].1.len() as u32;
    let part = |lw: &mut Lowerer, tag: u32, i: u32| {
        let x = payload(lw, tmp.clone(), tag, i)?;
        let p = tmp.as_place().map(|p| Place::Payload(Box::new(p), tag, i));
        Ok(take(&mut lw.m, x, p, how))
    };
    let fields = (0..n).map(|i| part(lw, exit, i)).collect::<R<Vec<_>>>()?;
    let early = Expr::new(cx.ret, span, ExprKind::Variant { ty: ret_id, tag: exit, fields });
    // Of the arm that leaves alone, what the exit leaves dropped first.
    let mut bad = Vec::new();
    let early = super::super::drops::exit(lw, cx, (span, false), Some(early), &mut bad)?;
    bad.push(stmt(span, StmtKind::Return(early)));
    let bad_block = Block { stmts: bad, value: None };
    let good_block = Block { stmts: Vec::new(), value: Some(Box::new(part(lw, keep, 0)?)) };
    let mut arms = vec![(keep, good_block), (exit, bad_block)];
    arms.sort_by_key(|(t, _)| *t);
    let sw = Expr::new(ty, span, ExprKind::Switch { scrutinee: Box::new(tmp), arms, default: None });
    Ok(after(stmts, sw))
}
