//! Lowering of the anonymous functions (W8-09): the literal of one is the
//! value of a function of its own (decided 1), made once of the function it
//! is in and its expression, whose body is lowered after that function's,
//! of its unit (§18.1), in a context of its own, so that a `return` or a
//! `?` in it leaves it (S-192); what it captures, its last parameters.

use onsa_sema::ty::Ty as STy;

use super::*;

/// An anonymous function to lower: the literal `expr` at `span` of the body
/// of the declaration `decl` at `args`, in the function `outer`; `direct`
/// when it is called by its function, not through a value (`env` 0).
pub(crate) struct Literal {
    pub decl: DefId,
    pub args: Vec<GenericArg>,
    pub expr: ExprId,
    pub outer: FnId,
    pub span: Span,
    pub direct: bool,
}

/// The value of the anonymous function `e` of the type `ty` (§6.1): its
/// function, converted where a `fn!` goes as a named one's is ([`of_type`]:
/// an argument, a merge); of one that captures, a `Closure` of it and of
/// the read of each local it captures here (decided 3, E2: by its address
/// when an aggregate, as `Mode::Borrow` passes it).
pub(super) fn closure_value(lw: &mut Lowerer, cx: &FnCx, e: ExprId, ty: CTy, span: Span) -> R<Expr> {
    let (TyKind::FnPtr(sig) | TyKind::Closure(sig)) = lw.m.tys.kind(ty).clone() else {
        return Err(internal(span, "an anonymous function of no function type"));
    };
    let (g, caps) = literal_fn(lw, cx, (e, span), false)?;
    match (caps.is_empty(), lw.m.tys.kind(ty)) {
        (true, _) => Ok(Expr::new(lw.ty(TyKind::FnPtr(sig)), span, ExprKind::FnRef(g))),
        (false, TyKind::Closure(_)) => Ok(Expr::new(ty, span, ExprKind::Closure { fn_: g, caps })),
        (false, _) => Err(internal(span, "an anonymous function that captures, of no `fn!` type")),
    }
}

/// The function of the anonymous function `e` at `span`, called through
/// its value or `direct`, and the read here of each local it captures. A constant
/// needs its own function even for a literal with no parameters.
pub(super) fn literal_fn(lw: &mut Lowerer, cx: &FnCx, (e, span): (ExprId, Span), direct: bool) -> R<(FnId, Vec<Expr>)> {
    if cx.constant {
        return Err(super::super::Fail {
            kind: FailKind::InitFn,
            ..internal(span, "literal needs an initializer function")
        });
    }
    let Some(outer) = cx.fid else { return Err(internal(span, "an anonymous function in no function")) };
    let decl = cx.def;
    let lit = Literal { decl, args: cx.args.clone(), expr: e, outer, span, direct };
    let g = lw.closure_fn(lit, || before(cx, span));
    let caps = captures(cx, e).map(|l| Expr::new(cx.locals[l.0 as usize].ty, span, ExprKind::Local(l))).collect();
    Ok((g, caps))
}

/// The locals the anonymous function `e` captures (§5.3), in the order of
/// their first reads (`BodyInfo::captures`): of the function it is made in
/// and its parameters last in its own, of the numbers of sema in both.
fn captures<'c>(cx: &'c FnCx, e: ExprId) -> impl Iterator<Item = LocalId> + 'c {
    cx.info.captures.get(&e).into_iter().flatten().map(|l| LocalId(l.0))
}

/// The anonymous functions of the body of `cx` that start before `at`.
fn before(cx: &FnCx, at: Span) -> usize {
    let lit = |e: &&ExprId| matches!(cx.expr(**e).kind, AK::Closure { .. }) && cx.expr(**e).span.start < at.start;
    cx.info.captures.keys().filter(lit).count()
}

/// Lower the anonymous function `lit` into its function `g`: its
/// parameters, its body and its result, of its type.
pub(crate) fn lower_closure(lw: &mut Lowerer, lit: &Literal, g: FnId) -> R<()> {
    let (a, span) = (lw.a, lit.span);
    let Some(info) = a.bodies.get(&lit.decl) else { return Err(internal(span, "a body that was not checked")) };
    let Some(m) = a.ast(lw.pkg, a.def(lit.decl).module) else { return Err(internal(span, "module source not found")) };
    let AK::Closure { params, body, ret, .. } = &m.parsed.ast.expr(lit.expr).kind else {
        return Err(internal(span, "an anonymous function of no literal"));
    };
    let Some(STy::Fn(f)) = info.expr_types.get(&lit.expr).map(|&t| a.types.get(t)) else {
        return Err(internal(span, "an anonymous function of no function type"));
    };
    if f.params.len() != params.len() {
        return Err(internal(span, "an anonymous function of another number of parameters than its type"));
    }
    let wild = params.iter().zip(&f.params).map(|(p, &(_, ty))| {
        matches!(p.name, ast::ParamName::Wild(_)).then_some(Binding { ty, at: p.span, decl: p.span })
    });
    if !a.modules.is_std(a.def(lit.decl).module) {
        let ast = &m.parsed.ast;
        let names = params.iter().map(|p| p.name.span()).collect();
        let params = params.iter().map(|p| p.ty.map_or(p.span, |t| ast.ty(t).span)).collect();
        let ret = ret.map(|t| ast.ty(t).span);
        let instance = lw.m.written.get(&lit.outer).and_then(|w| w.instance.clone());
        lw.m.written.insert(g, WrittenFn { params, names, ret, instance });
    }
    let ret = Binding { ty: f.ret, at: span, decl: span };
    let mut cx = FnCx::of(lw, (lit.decl, lit.args.clone()), info, Ret::Of(ret), wild.collect())?;
    cx.fid = Some(g);
    let mut cparams = bind_closure_params(&mut cx, lit.expr, params, &f.params)?;
    // Its captures are borrowed parameters after those written (decided 4),
    // which its scope does not own (`FnCx::bound`).
    let caps: Vec<LocalId> = captures(&cx, lit.expr).collect();
    cparams.extend(caps.iter().map(|&l| Param { local: l, mode: Mode::Borrow, ty: cx.locals[l.0 as usize].ty }));
    let block = lower_fn_body(lw, &mut cx, *body)?;
    let env = if lit.direct { 0 } else { caps.len() as u32 };
    lw.fill_fn(g, cparams, cx.ret, f.rt, cx.locals, Some(block)).env = env;
    Ok(())
}

/// The parameters of the anonymous function `e`, of the modes of its type
/// `sig`: a named one its local, bound in its body's scope; a `move _` one
/// owns its value with no name (§5.4), which the body's end and its exits
/// drop ([`pat::discard`]).
fn bind_closure_params(cx: &mut FnCx, e: ExprId, params: &[ast::Param], sig: &[(ast::Mode, TyId)]) -> R<Vec<Param>> {
    let mut out = Vec::new();
    for (index, (p, &(mode, _))) in (0..).zip(params.iter().zip(sig)) {
        let l = match (&p.name, cx.wild[index as usize]) {
            (ast::ParamName::Ident(id), None) => {
                let l = cx.local_by_span(id.span)?;
                cx.bind(l);
                l
            }
            (ast::ParamName::Wild(_), Some(ty)) => {
                let l = cx.temp("_", ty);
                pat::discard(cx, Unbound::Param { closure: Some(e), index }, (Place::Local(l), ty))?;
                l
            }
            _ => return Err(internal(p.span, "a parameter of an anonymous function")),
        };
        out.push(Param { local: l, mode: core_mode(mode), ty: cx.locals[l.0 as usize].ty });
    }
    Ok(out)
}
