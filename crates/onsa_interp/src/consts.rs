//! Compile-time evaluation of the verified Core (§6.6).

use onsa_core::{CTy, Expr, ExprKind, Lit, Module, TyKind, TypeDefKind};
use onsa_diag::{Code, Diagnostic, Stage, unsupported::Feature};

use crate::{ArrayData, Failure, Interp, Value, calls::ConstState, prim::supports, std_fns::unsupported_at};

/// Requires Core with its `Module.graph` built by `onsa_core::lower_with`.
/// Pass its `const_cycles` result (failed instances and diagnostics).
/// Each remaining initializer is an entry at depth zero (§12.5).
/// Keep the original module for all reads
/// until the interpreter has finished. For now the values go back into
/// Core as literal trees.
pub fn evaluate(
    module: &mut Module,
    (mut failed, mut diagnostics): (Vec<bool>, Vec<Diagnostic>),
) -> (Vec<bool>, Vec<Diagnostic>) {
    let (uses, blocked) = module.graph.unsupported_in(onsa_core::EvalRoots::Consts, supports);
    for (p, at) in uses {
        let u = unsupported_at(p, at);
        diagnostics.push(Feature::ConstEvalStdFn.diagnostic(Stage::Build, at, &[&u.std_fn]));
    }
    for id in blocked {
        failed[id.0 as usize] = true;
    }
    let interp = Interp::new(module);
    let mut values = Vec::with_capacity(module.consts.len());
    let mut seen = vec![false; module.consts.len()];
    for id in module.graph.const_order() {
        let i = id.0 as usize;
        let Some(c) = module.consts.get(i) else {
            onsa_diag::internal::bug(None, format!("unknown constant {id:?} in evaluation order"));
        };
        let span = c.init.span;
        if std::mem::replace(&mut seen[i], true) {
            onsa_diag::internal::bug(Some(span), format!("duplicate constant {id:?} in evaluation order"));
        }
        let _scope = onsa_diag::internal::item_scope(span);
        if failed[i] {
            *interp.consts[i].borrow_mut() = ConstState::Failed;
            continue;
        }
        let result = if let Some(&v) = module.given.get(&id) {
            let slot = crate::slot(Value::U32(v));
            *interp.consts[i].borrow_mut() = ConstState::Done(slot.clone());
            Ok(slot)
        } else {
            interp.eval_const(id)
        };
        failed[i] = result.is_err();
        match result {
            Err(Failure::Upstream(_)) => {}
            Ok(slot) => match value_to_expr(module, &slot.borrow(), c.ty, span) {
                Some(e) => values.push((i, e)),
                None => {
                    failed[i] = true;
                    diagnostics.push(Feature::ConstInitializer.diagnostic(Stage::Build, span, &[]));
                }
            },
            Err(Failure::Panic(p)) => diagnostics.push(Diagnostic::new(
                Stage::Build,
                Code::E0419,
                span,
                format!("the compile-time evaluation of this `const` panicked (§6.6): {}", p.message),
            )),
            Err(Failure::Unsupported(u)) => {
                onsa_diag::internal::bug(Some(u.span), "unsupported use missed before constant evaluation")
            }
        }
    }
    if let Some(i) = seen.iter().position(|&done| !done) {
        onsa_diag::internal::bug(
            Some(module.consts[i].init.span),
            format!("constant {i} missing from evaluation order"),
        );
    }
    drop(interp);
    for (i, e) in values {
        module.consts[i].init = e;
    }
    (failed, diagnostics)
}

/// A literal / aggregate expression with the value `v`.
fn value_to_expr(m: &Module, v: &Value, ty: CTy, span: onsa_diag::Span) -> Option<Expr> {
    let lit = |l: Lit| Some(Expr::new(ty, span, ExprKind::Lit(l)));
    match (v, m.tys.kind(ty)) {
        (Value::I8(x), _) => lit(Lit::Int(*x as i128)),
        (Value::I16(x), _) => lit(Lit::Int(*x as i128)),
        (Value::I32(x), _) => lit(Lit::Int(*x as i128)),
        (Value::I64(x), _) => lit(Lit::Int(*x as i128)),
        (Value::U8(x), _) => lit(Lit::Int(*x as i128)),
        (Value::U16(x), _) => lit(Lit::Int(*x as i128)),
        (Value::U32(x), _) => lit(Lit::Int(*x as i128)),
        (Value::U64(x), _) => lit(Lit::Int(*x as i128)),
        (Value::F32(x), _) => lit(Lit::F32(*x)),
        (Value::F64(x), _) => lit(Lit::F64(*x)),
        (Value::Bool(x), _) => lit(Lit::Bool(*x)),
        (Value::Char(x), _) => lit(Lit::Char(*x)),
        (Value::Unit, _) => lit(Lit::Unit),
        (Value::Fn(g), TyKind::FnPtr(_)) => Some(Expr::new(ty, span, ExprKind::FnRef(*g))),
        (Value::Array(data), &TyKind::Array(elem, _)) => {
            let xs: Vec<Expr> = match data {
                ArrayData::F32(xs) => xs.iter().map(|x| Expr::new(elem, span, ExprKind::Lit(Lit::F32(*x)))).collect(),
                ArrayData::Any(vs) => vs.iter().map(|x| value_to_expr(m, x, elem, span)).collect::<Option<Vec<_>>>()?,
                ArrayData::Unset(0) => Vec::new(),
                ArrayData::Unset(_) => return None,
            };
            Some(Expr::new(ty, span, ExprKind::Array(xs)))
        }
        (Value::Tuple(vs), TyKind::Tuple(ts)) => {
            let xs = vs.iter().zip(ts).map(|(x, &t)| value_to_expr(m, x, t, span)).collect::<Option<Vec<_>>>()?;
            Some(Expr::new(ty, span, ExprKind::Tuple(xs)))
        }
        (Value::Struct(vs), TyKind::Struct(id)) => {
            let TypeDefKind::Struct { fields } = &m.ty(*id).kind else { return None };
            let xs = (0..).zip(vs.iter().zip(fields));
            let xs =
                xs.map(|(k, (x, &(_, t)))| Some((k, value_to_expr(m, x, t, span)?))).collect::<Option<Vec<_>>>()?;
            Some(Expr::new(ty, span, ExprKind::Struct { ty: *id, fields: xs }))
        }
        (Value::Enum { tag, fields: vs }, TyKind::Enum(id)) => {
            let TypeDefKind::Enum { variants } = &m.ty(*id).kind else { return None };
            let (_, tys) = variants.get(*tag as usize)?;
            let xs = vs.iter().zip(tys).map(|(x, &t)| value_to_expr(m, x, t, span)).collect::<Option<Vec<_>>>()?;
            Some(Expr::new(ty, span, ExprKind::Variant { ty: *id, tag: *tag, fields: xs }))
        }
        _ => None,
    }
}
