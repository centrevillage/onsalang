//! Lowering of function bodies: calls and the `target fn`s of std (T3-3).

use super::*;
use crate::lower::wrap::Wrapped;

// ---------------------------------------------------------------- calls

/// Lower call arguments against parameter types: an argument passed as a
/// view (§5.3) is converted at its tails ([`lower_expr`]), and named where
/// a value waits at the call (`w`).
fn lower_args(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    args: &[ast::Arg],
    params: &[(Mode, CTy)],
    w: &mut Waiting,
) -> R<Vec<Arg>> {
    let mut out = Vec::new();
    for (a, &(pm, pt)) in args.iter().zip(params) {
        let e = of_type(lower_expr(lw, cx, a.expr)?, pt, &lw.m.tys)?;
        out.push(Arg { mode: pm, expr: w.put(lw, cx, (a.expr, e), Slot::of(pm)) });
    }
    Ok(out)
}

/// The operands of the call `e` of `callee`: its receiver, if a method's,
/// and its arguments (a value called is of no kind of drop).
fn operands(cx: &FnCx, callee: ExprId, args: &[ast::Arg]) -> Vec<ExprId> {
    onsa_sema::receiver(cx.ast, callee).into_iter().chain(args.iter().map(|a| a.expr)).collect()
}

/// `e` where a value of `want` goes and no view is recorded (an argument,
/// the input of an instance, the output of a flow, the value of a merge of
/// a `fn!`, [`fit_value`]): of that type, as the types stage checked it,
/// but a `fn` value (a named one, a literal) where a `fn!` goes (§8.1 rule
/// 4), a closure of no environment, the one conversion of it. A `panic`
/// there is of the type of the merge already (sema types it so).
pub(crate) fn of_type(e: Expr, want: CTy, tys: &Types) -> R<Expr> {
    match (tys.kind(want), tys.kind(e.ty)) {
        _ if e.ty == want => Ok(e),
        (TyKind::Closure(a), TyKind::FnPtr(b)) if a == b => {
            Ok(Expr::new(want, e.span, ExprKind::AsClosure(Box::new(e))))
        }
        _ => Err(internal(e.span, "a value of another type than where it goes, with no view recorded")),
    }
}

/// The block `b` of a merge of the type `want` (an arm of an `if` or a
/// `match`, the tail of a block): of a `fn!`, its value converted
/// ([`of_type`]), else as it is. Every merge calls it of its own type, as
/// sema records an arm of the type of the merge where one is expected and
/// of its own where none is (a callee), so a value is converted once.
pub(super) fn fit_value(mut b: Block, want: CTy, tys: &Types) -> R<Block> {
    if matches!(tys.kind(want), TyKind::Closure(_))
        && let Some(v) = b.value.take()
    {
        b.value = Some(Box::new(of_type(*v, want, tys)?));
    }
    Ok(b)
}

pub(super) fn coerce(lw: &mut Lowerer, cx: &mut FnCx, e: Expr, want: CTy, mode: Mode) -> R<Expr> {
    if e.ty == want {
        return Ok(e);
    }
    let span = e.span;
    match (lw.m.tys.kind(want), lw.m.tys.kind(e.ty)) {
        (TyKind::Span(_), TyKind::Array(..) | TyKind::Buf(_)) => span_of(lw, cx, e, mode),
        // A `FixedStr[N]` at a `Span[U8]`: its used part (§4.2).
        (TyKind::Span(_), TyKind::Struct(_)) => crate::lower::fixed_str::view(lw, cx, e),
        (&TyKind::Array(elem, n), &TyKind::Array(_, m)) if lw.m.tys.is_planar(want) && n == m => {
            // Planar: an array of arrays / Bufs (a literal is converted by its elements, S-196),
            // a value that is no place bound to a temporary first. A place
            // with an index is named once, so its indices and checks are
            // evaluated once (R-433), written through when the argument is
            // `inout` (`{ alias inout r = ws[i][j]; [span(r[0]), span(r[1])] }`);
            // an `inout` argument is a place.
            let mut stmts = Vec::new();
            let base = match e.as_place() {
                Some(p) if mode != Mode::Move && p.indexed() => {
                    let r = cx.alias("__planar", e.ty, mode == Mode::Inout);
                    stmts.push(stmt(span, StmtKind::Alias(r, p)));
                    local_expr(cx, r, span)
                }
                None if mode == Mode::Inout => return Err(internal(span, "inout planar argument of no place")),
                _ => materialize(cx, e, &mut stmts, "__planar", &mut lw.m),
            };
            let mut out = Vec::new();
            for i in 0..n {
                let el = index(base.clone(), u32_lit(span, i), &lw.m.tys)?;
                out.push(coerce(lw, cx, el, elem, mode)?);
            }
            Ok(after(stmts, Expr::new(want, span, ExprKind::Array(out))))
        }
        // A view the types stage recorded: of these types alone.
        _ => Err(internal(
            span,
            format!(
                "cannot convert `{}` to `{}`",
                crate::dump::type_name(&lw.m, e.ty),
                crate::dump::type_name(&lw.m, want)
            ),
        )),
    }
}

/// The view of the sequence `e`, its base held as a place by [`inside`] (a
/// block whose value is a place, a fork of places named once by a `__base`).
pub(crate) fn span_of(lw: &mut Lowerer, cx: &mut FnCx, e: Expr, mode: Mode) -> R<Expr> {
    inside(lw, cx, e, |lw, cx, e| view_of(lw, cx, e, mode))
}

fn view_of(lw: &mut Lowerer, cx: &mut FnCx, e: Expr, mode: Mode) -> R<Expr> {
    let span = e.span;
    let elem = match *lw.m.tys.kind(e.ty) {
        TyKind::Array(t, _) | TyKind::Buf(t) => t,
        TyKind::Span(_) => return Ok(e),
        _ => return Err(internal(span, "span of a non-sequence")),
    };
    let view = lw.ty(TyKind::Span(elem));
    let base = if e.as_place().is_some() {
        e
    } else if mode == Mode::Inout {
        return Err(internal(span, "inout span of a temporary"));
    } else if e.const_chain() {
        // Read in the constant's storage, as C reads it (R-530): its
        // indices evaluated and checked once, here, as a `let` of it would.
        e
    } else {
        // A temporary: bind it so the span has a place to point at. A
        // value of places it reads owns nothing (`owns::let_kind`, W8-04).
        let mut e = e;
        let copy = lw.m.copy(e.ty);
        let kind = crate::owns::let_kind(&mut e, copy, &mut |ty| cx.temp("__owned", ty));
        let t = cx.temp("__arr", e.ty);
        cx.locals[t.0 as usize].kind = kind;
        let let_ = stmt(span, StmtKind::Let(t, e));
        let local = local_expr(cx, t, span);
        let sp = Expr::new(view, span, ExprKind::SpanOf(Box::new(local)));
        return Ok(Expr::new(sp.ty, span, ExprKind::Block(Block { stmts: vec![let_], value: Some(Box::new(sp)) })));
    };
    Ok(Expr::new(view, span, ExprKind::SpanOf(Box::new(base))))
}

pub(super) fn lower_call(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    e: ExprId,
    callee: ExprId,
    args: &[ast::Arg],
    ty: CTy,
) -> R<Expr> {
    let span = cx.expr(e).span;
    let Some(target) = cx.info.targets.get(&e).cloned() else { return Err(internal(span, "call without a target")) };
    let mut w = Waiting::new(lw, cx, e, &operands(cx, callee, args))?;
    match target {
        Target::Fn { def, of, inst } => {
            if let Some(value) = no_decl_default(lw, cx, def, of, span)? {
                return value;
            }
            let (def, gargs) = lw.instance_target(def, of, inst, cx, span)?;
            let d = lw.a.def(def).clone();
            let DefKind::Fn(f) = &d.kind else { return Err(internal(span, "call to a non-fn")) };
            if f.target {
                return lower_target_call(lw, cx, e, (def, f), &gargs, (None, w), args, ty);
            }
            let call = item_call(lw, (def, gargs), (ty, span), |lw, gargs| {
                let params = sig_params(lw, f, gargs, span)?;
                lower_args(lw, cx, args, &params, &mut w)
            })?;
            Ok(w.finish(cx, call))
        }
        Target::Method { def, of, inst } => {
            let (def, gargs) = lw.instance_target(def, of, inst, cx, span)?;
            let d = lw.a.def(def).clone();
            let DefKind::Fn(f) = &d.kind else { return Err(internal(span, "method target")) };
            let Some(base) = onsa_sema::receiver(cx.ast, callee) else {
                return Err(internal(span, "method call shape"));
            };
            // An array or a `Buf` receiver of a member of `Span[T]` is
            // converted as the types stage recorded it (§5.3).
            let self_mode = core_mode(f.self_mode.unwrap_or(ast::Mode::Borrow));
            let recv = lower_expr(lw, cx, base)?;
            let recv = w.put(lw, cx, (base, recv), Slot::of(self_mode));
            if f.target {
                return lower_target_call(lw, cx, e, (def, f), &gargs, (Some((recv, self_mode)), w), args, ty);
            }
            let params = sig_params(lw, f, &gargs, span)?;
            let mut cargs = vec![Arg { mode: self_mode, expr: recv }];
            cargs.extend(lower_args(lw, cx, args, &params, &mut w)?);
            let fid = lw.fn_id(def, gargs, span)?;
            Ok(w.finish(cx, Expr::new(ty, span, ExprKind::Call { callee: Callee::Fn(fid), args: cargs })))
        }
        Target::Variant { index, .. } => {
            let TyKind::Enum(id) = *lw.m.tys.kind(ty) else { return Err(internal(span, "variant call type")) };
            let fields = lw.enum_variants(id)[index as usize].1.clone();
            // A payload is owned by the value made.
            let params: Vec<(Mode, CTy)> = fields.into_iter().map(|t| (Mode::Move, t)).collect();
            let cargs = lower_args(lw, cx, args, &params, &mut w)?;
            let fields = cargs.into_iter().map(|a| a.expr).collect();
            Ok(w.finish(cx, Expr::new(ty, span, ExprKind::Variant { ty: id, tag: index, fields })))
        }
        Target::Panic => {
            let text = args.first().and_then(|a| cx.ast.panic_message(a));
            let Some(text) = text else { return Err(internal(span, "panic without its message")) };
            let msg = lw.msg(&text);
            Ok(Expr::new(ty, span, ExprKind::Panic { msg, origin: PanicOrigin::Panic, shown: Vec::new() }))
        }
        Target::Value => lower_value_call(lw, cx, (callee, args), w, ty, span),
        _ => Err(internal(span, "call target")),
    }
}

/// The call of the instance `(def, gargs)` of a function item, of the
/// type `ty`, of the arguments `args` lowers: of a `target` declaration
/// its primitive, else its function, the implicit arguments put in. Of a
/// call written and of one `array.from_fn` makes (D-15). `args` lowers after
/// the implicit arguments, whose empty types are thus numbered before the
/// types it makes (of a `const` before the flow; the test
/// `the_implicit_parameters_of_a_call_are_made_before_its_arguments`).
fn item_call(
    lw: &mut Lowerer,
    (def, gargs): (DefId, Vec<GenericArg>),
    (ty, span): (CTy, Span),
    args: impl FnOnce(&mut Lowerer, &[GenericArg]) -> R<Vec<Arg>>,
) -> R<Expr> {
    if let Some(row) = lw.a.prims.get(&def).copied() {
        let args = args(lw, &gargs)?;
        return Ok(Expr::new(ty, span, ExprKind::Prim { prim: row_prim(lw, def, row, &gargs, span)?, args }));
    }
    let implicit = super::super::flow::implicit_params(lw, def, span)?;
    let mut args = args(lw, &gargs)?;
    with_implicit(lw, &mut args, &implicit, span);
    Ok(Expr::new(ty, span, ExprKind::Call { callee: Callee::Fn(lw.fn_id(def, gargs, span)?), args }))
}

/// `T.default` at a number, `Bool` or a type with no declaration (`of`):
/// the default of Core, the one place of it (§6.3), of a call and of a
/// value ([`fn_value`]).
fn no_decl_default(lw: &mut Lowerer, cx: &FnCx, def: DefId, of: Option<TyId>, span: Span) -> R<Option<R<Expr>>> {
    let Some(of) = of.map(|t| lw.core_ty(t, &cx.args, span)).transpose()? else { return Ok(None) };
    match lw.a.def(def).name == onsa_sema::def::DerivedFn::Default.name() {
        true => Ok(derived::structural_default(lw, of, span)),
        false => Ok(None),
    }
}

/// The arguments `args` of a member a flow generates with the empty values
/// of its parameters in Core alone (`implicit_params`), at their places.
fn with_implicit(lw: &mut Lowerer, args: &mut Vec<Arg>, implicit: &[(usize, &str, TypeId)], span: Span) {
    for &(at, _, id) in implicit {
        let empty = Expr::new(lw.ty(TyKind::Struct(id)), span, ExprKind::Struct { ty: id, fields: Vec::new() });
        args.insert(at, Arg { mode: Mode::Borrow, expr: empty });
    }
}

/// The value of the function a name `(def, of, inst)` resolves to (§5.3),
/// of the type `ty`: its instance (`FnRef`), or the wrapper of one whose
/// Core signature is not the type or that has no body ([`Wrapped`]).
pub(super) fn fn_value(
    lw: &mut Lowerer,
    cx: &FnCx,
    (def, of, inst): (DefId, Option<TyId>, Option<InstId>),
    ty: CTy,
    span: Span,
) -> R<Expr> {
    let value = |g| Expr::new(ty, span, ExprKind::FnRef(g));
    if let Some(v) = no_decl_default(lw, cx, def, of, span)? {
        let v = v?;
        return Ok(value(lw.wrapper(Wrapped::Default(v.ty), ty, span, |_, _, _| Ok(v))?));
    }
    let (def, gargs) = lw.instance_target(def, of, inst, cx, span)?;
    if matches!(&lw.a.def(def).kind, DefKind::Fn(f) if f.target) {
        return Ok(value(target_value(lw, def, &gargs, ty, span)?));
    }
    let implicit = super::super::flow::implicit_params(lw, def, span)?;
    let g = lw.fn_id(def, gargs, span)?;
    if implicit.is_empty() {
        return Ok(value(g));
    }
    let w = lw.wrapper(Wrapped::Implicit(g), ty, span, |lw, mut args, ret| {
        with_implicit(lw, &mut args, &implicit, span);
        Ok(Expr::new(ret, span, ExprKind::Call { callee: Callee::Fn(g), args }))
    })?;
    Ok(value(w))
}

/// A variant of a payload as a value (§4.4), of the type `ty`: the wrapper
/// whose body makes it of its arguments, which it takes (`move`).
pub(super) fn ctor_value(lw: &mut Lowerer, tag: u32, ty: CTy, span: Span) -> R<Expr> {
    let g = lw.wrapper(Wrapped::Ctor(ty, tag), ty, span, |lw, args, ret| {
        let TyKind::Enum(id) = *lw.m.tys.kind(ret) else { return Err(internal(span, "a variant value of no enum")) };
        let fields = args.into_iter().map(|a| a.expr).collect();
        Ok(Expr::new(ret, span, ExprKind::Variant { ty: id, tag, fields }))
    })?;
    Ok(Expr::new(ty, span, ExprKind::FnRef(g)))
}

/// The value of the `target` declaration `def` of std at `gargs` (§6.1), of
/// the type `ty`: the wrapper whose body is its primitive, one of each
/// primitive and type, at the declaration.
fn target_value(lw: &mut Lowerer, def: DefId, gargs: &[GenericArg], ty: CTy, span: Span) -> R<FnId> {
    let Some(&row) = lw.a.prims.get(&def) else {
        return Err(internal(span, "a `target` declaration without a row"));
    };
    // S-1304: the panic of the value is at the declaration (its `.(` in
    // `calls`), a wrapper being of no place it is put at; `assert_near` panics at its
    // call (§11.8), `array.from_fn` is expanded where it is called, and the
    // `std.test` ones have no primitive to run until M5.
    if matches!(row, PrimRow::AssertNear | PrimRow::FromFn | PrimRow::Pending(_)) {
        let name = format!("std.{}", lw.a.qualified_name(def));
        return Err(unsupported(span, Feature::TargetFnValues, &[&name]));
    }
    let TyKind::FnPtr(sig) = lw.m.tys.kind(ty) else { return Err(internal(span, "a value of no function type")) };
    let prim = target_prim(lw, (def, row), gargs, sig.ret, span)?;
    let at = lw.a.def(def).span;
    let body = |_: &mut Lowerer, args, ret| Ok(Expr::new(ret, at, ExprKind::Prim { prim: prim.clone(), args }));
    lw.wrapper(Wrapped::Prim(prim.clone(), ty), ty, at, body)
}

/// `f.(args)` (§6.1): the callee, then the arguments (§3.5), each named as
/// an argument is where a value waits ([`Waiting`]), against the parameters
/// of the signature of the callee's type.
fn lower_value_call(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (callee, args): (ExprId, &[ast::Arg]),
    mut w: Waiting,
    ty: CTy,
    span: Span,
) -> R<Expr> {
    let f = lower_expr(lw, cx, callee)?;
    let params = match lw.m.tys.kind(f.ty) {
        TyKind::FnPtr(s) | TyKind::Closure(s) => s.params.clone(),
        _ => return Err(internal(span, "a call of a value of no function type")),
    };
    let f = w.put(lw, cx, (callee, f), Slot::Borrow);
    let args = lower_args(lw, cx, args, &params, &mut w)?;
    Ok(w.finish(cx, Expr::new(ty, span, ExprKind::Call { callee: Callee::Value(Box::new(f)), args })))
}

fn sig_params(lw: &mut Lowerer, f: &SFnDef, gargs: &[GenericArg], span: Span) -> R<Vec<(Mode, CTy)>> {
    let mut out = Vec::new();
    for p in &f.params {
        out.push((core_mode(p.mode), lw.core_ty(p.ty, gargs, span)?));
    }
    Ok(out)
}

/// A call to a `target fn` of `std` (D-07): its row of the table, resolved
/// by sema ([`onsa_sema::Analysis::prims`], S-69 (2)), instantiated at the
/// type arguments of the call; `array.from_fn` is inlined. The receiver
/// `recv` of a method is its first operand, as its `self` takes it; `w`
/// names the operands where a value waits.
#[allow(clippy::too_many_arguments)]
fn lower_target_call(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    e: ExprId,
    (def, f): (DefId, &SFnDef),
    gargs: &[GenericArg],
    (recv, mut w): (Option<(Expr, Mode)>, Waiting),
    args: &[ast::Arg],
    ty: CTy,
) -> R<Expr> {
    let span = cx.expr(e).span;
    // Sema stops a `target` declaration outside `std` (`UserTargets` of the
    // list of S-224) and records a row for each of std's.
    let Some(&row) = lw.a.prims.get(&def) else {
        return Err(internal(span, "a call to a `target` declaration without a row"));
    };
    if row == PrimRow::FromFn {
        return lower_from_fn(lw, cx, args, ty, span);
    }
    let prim = target_prim(lw, (def, row), gargs, ty, span)?;
    let mut cargs = Vec::new();
    if let Some((recv, mode)) = recv {
        cargs.push(Arg { mode, expr: recv });
    }
    let params = sig_params(lw, f, gargs, span)?;
    cargs.extend(lower_args(lw, cx, args, &params, &mut w)?);
    Ok(w.finish(cx, Expr::new(ty, span, ExprKind::Prim { prim, args: cargs })))
}

/// [`row_prim`] at a use whose result is `ret`, of a call and of a value.
fn target_prim(lw: &mut Lowerer, (def, row): (DefId, PrimRow), gargs: &[GenericArg], ret: CTy, span: Span) -> R<Prim> {
    let prim = row_prim(lw, def, row, gargs, span)?;
    // SPEC-GAP(S-1296): the zero of a function value, which a call through it reads.
    if let (PrimRow::BufZeroed, &TyKind::Buf(elem)) = (row, lw.m.tys.kind(ret))
        && lw.m.holds_fn(elem)
    {
        return Err(unsupported(span, Feature::ZeroedFnValues, &[]));
    }
    Ok(prim)
}

/// The primitive of the row of a `target` declaration at `gargs` (and the
/// `Self` of a member).
fn row_prim(lw: &mut Lowerer, def: DefId, row: PrimRow, gargs: &[GenericArg], span: Span) -> R<Prim> {
    // The `Self` of a member first (`F32` of `F32.from_bits`), then the type
    // arguments, as sema reads them (`Scalar::of_use`).
    let own = match row_self(lw.a, def) {
        Some(t) => Some(GenericArg::Ty(lw.core_ty(t, gargs, span)?)),
        None => None,
    };
    let scalars: Vec<Scalar> = own.iter().chain(gargs).map(|g| scalar(g, &lw.m.tys)).collect();
    // Sema reports the closed uses without a primitive (E0200). A use through
    // a generic body at such a type needs a user's number type, which this
    // version has not (`impl Num` is an E0200): the `else` bodies are not
    // called here (`tasks/phase2.md`, S-669).
    let Some(prim) = row.instantiate(&scalars) else {
        return Err(internal(span, "a `target` declaration without a primitive for its type arguments"));
    };
    if let Prim::Math(f, k) = prim
        && let Some(roots) = &mut lw.soft
        && !f.is_exact()
        && !roots.iter().any(|&(g, t, _)| (g, t) == (f, k))
    {
        roots.push((f, k, span));
    }
    Ok(prim)
}

/// A type argument of a row as Core has it, read as [`Scalar::of`] reads
/// sema's: by its head.
fn scalar(g: &GenericArg, tys: &Types) -> Scalar {
    match g {
        GenericArg::Ty(t) => crate::prim::scalar(tys.kind(*t)),
        _ => Scalar::Other,
    }
}

/// `array.from_fn(f)`: a `Build` (V-36) of each element where the array
/// goes, of the index `__i`. An anonymous function written in it is
/// expanded, its parameter bound to the index (the `Build` of the `call`,
/// R-363), but one an exit of its body leaves (N1, `BodyInfo::exits`),
/// which is a function of its own the body calls (S-192); a function item
/// is called, another value evaluated once before and called through. The
/// form is read through the parentheses around it (§0.5.1: they mean
/// nothing); a value is lowered as written.
// S-1267: `f` is called in the increasing order of the indices (std's note),
// which is seen only in which of two panics is reported.
fn lower_from_fn(lw: &mut Lowerer, cx: &mut FnCx, args: &[ast::Arg], ty: CTy, span: Span) -> R<Expr> {
    let TyKind::Array(elem, n) = *lw.m.tys.kind(ty) else { return Err(internal(span, "from_fn type")) };
    let [farg] = args else { return Err(internal(span, "from_fn arity")) };
    let (i, f) = (cx.temp("__i", Types::U32), farg.expr);
    let mut pre = Vec::new();
    let (body, call) = match &cx.expr(f).kind {
        AK::Closure { .. } if cx.info.exits.contains(&f) => {
            let (g, caps) = super::closure::literal_fn(lw, cx, (f, span), true)?;
            let args = std::iter::once(local_expr(cx, i, span)).chain(caps);
            let args = args.map(|expr| Arg { mode: Mode::Borrow, expr }).collect();
            (value_block(Expr::new(elem, span, ExprKind::Call { callee: Callee::Fn(g), args })), false)
        }
        AK::Closure { params, body, .. } => (expand_from_fn(lw, cx, (params, *body), (i, elem), span)?, true),
        _ => (value_block(call_from_fn(lw, cx, (f, farg.expr), (i, elem), &mut pre, span)?), false),
    };
    Ok(after(pre, Expr::new(ty, span, ExprKind::Build { var: i, n, body, call })))
}

fn value_block(value: Expr) -> Block {
    Block { stmts: Vec::new(), value: Some(Box::new(value)) }
}

/// The body of the anonymous function of `params` and `body` in place, its
/// parameter bound to the index `i`, of the element `elem`.
fn expand_from_fn(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (params, body): (&[ast::Param], ExprId),
    (i, elem): (LocalId, CTy),
    span: Span,
) -> R<Block> {
    let [p] = params else { return Err(internal(span, "from_fn closure arity")) };
    let mut stmts = Vec::new();
    if let ast::ParamName::Ident(id) = &p.name {
        let l = cx.local_by_span(id.span)?;
        stmts.push(stmt(span, StmtKind::Let(l, local_expr(cx, i, span))));
    }
    cx.inline_depth += 1;
    let r = lower_block_expr(lw, cx, body);
    cx.inline_depth -= 1;
    let blk = r?;
    stmts.extend(blk.stmts);
    // A body of `()` has none (`scope_block`): its value is `()`.
    let value = match blk.value {
        Some(v) => *v,
        None if elem == Types::UNIT => Expr::new(elem, span, ExprKind::Lit(Lit::Unit)),
        None => return Err(internal(span, "from_fn closure without a value")),
    };
    Ok(Block { stmts, value: Some(Box::new(value)) })
}

/// The call of the element `i` of the function value `f` (`written` with
/// its parentheses): a function item as a call of it ([`item_call`]; of a
/// `target` declaration, which has no body, its primitive), another value
/// named in `pre` once and called through (not of each element).
fn call_from_fn(
    lw: &mut Lowerer,
    cx: &mut FnCx,
    (f, written): (ExprId, ExprId),
    (i, elem): (LocalId, CTy),
    pre: &mut Vec<Stmt>,
    span: Span,
) -> R<Expr> {
    let args = vec![Arg { mode: Mode::Borrow, expr: local_expr(cx, i, span) }];
    // Of a call, its target is the function it calls, not its value.
    let named = cx.info.targets.get(&f).filter(|_| !matches!(cx.expr(f).kind, AK::Call { .. }));
    let Some(Target::Fn { def, of, inst }) = named.cloned() else {
        let v = lower_expr(lw, cx, written)?;
        let callee = Callee::Value(Box::new(materialize(cx, v, pre, "__f", &mut lw.m)));
        return Ok(Expr::new(elem, span, ExprKind::Call { callee, args }));
    };
    let instance = lw.instance_target(def, of, inst, cx, span)?;
    item_call(lw, instance, (elem, span), |_, _| Ok(args))
}
