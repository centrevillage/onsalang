//! The build-time evaluation of the `const`s (spec §6.6, T3-9): a stage
//! between the lowering and the C backend (`build`).

use std::collections::BTreeSet;

use onsa_core::{CTy, ConstId, Expr, ExprKind, Lit, Module, TyKind, TypeDefKind, UnOp};
use onsa_interp::{ArrayData, Interp, Value};

use crate::{CoreStage, InternalError};

/// The build-time `const` evaluation as a stage: [`inline_consts`] of the
/// `const`s that `roots` reach, then the verifier at its boundary (R-82).
///
/// The evaluation and the reach are the same set (S-242, W2-13): a `const`
/// that no entry reaches is not evaluated, so its initializer cannot stop the
/// build (an internal error of the evaluation), and every `const` the C unit
/// reaches after the evaluation was offered to it (the reach of the
/// evaluated module from the same roots is a part of this one: an evaluated
/// initializer calls nothing).
pub(crate) fn consts_stage(mut module: Module, roots: &[onsa_core::FnId]) -> Result<Module, InternalError> {
    let reached = onsa_core::reach(&module, roots).consts;
    let replacements = crate::guard_on_stack(|| inline_consts(&module, &reached))?;
    for (i, e) in replacements {
        module.consts[i].init = e;
    }
    crate::verify_core(&module, CoreStage::Consts)?;
    Ok(module)
}

/// `const` initializers that call functions are evaluated with the
/// interpreter at build time (spec §6.6, T3-9): the literals that replace
/// them, so the C backend can emit a static initializer. Only the `const`s
/// of `reached`, and only through [`consts_stage`], which runs it on the
/// stack of a command (R-05).
fn inline_consts(module: &Module, reached: &BTreeSet<ConstId>) -> Vec<(usize, Expr)> {
    let mut replacements: Vec<(usize, Expr)> = Vec::new();
    {
        let interp = Interp::new(module);
        for &id in reached {
            let (i, c) = (id.0 as usize, module.const_(id));
            if is_static_init(&c.init) {
                continue;
            }
            // A panic names this `const` (S-67).
            let _scope = onsa_diag::internal::item_scope(c.init.span);
            // Each `const` is an evaluation of its own from call depth 0, as
            // in `onsa test` (spec §12.5). One that panics or reaches a form
            // the interpreter cannot run stays as it is, and the C backend
            // stops at it with E0200; E0419 at the initializer (spec §6.6,
            // S-222) is W9-03's. A failure of the interpreter itself unwinds
            // to the guard of `consts_stage` (S-67).
            let v = match interp.const_value(id) {
                Ok(v) => v,
                Err(onsa_interp::Failure::Panic(_) | onsa_interp::Failure::Unsupported(_)) => continue,
            };
            if let Some(e) = value_to_expr(module, &v, c.ty, c.init.span) {
                replacements.push((i, e));
            }
        }
    }
    replacements
}

fn is_static_init(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_) | ExprKind::Const(_) | ExprKind::FnRef(_) => true,
        // As the C backend writes it (`const_init`): `-` of a literal only;
        // `-F64.INFINITY` (a `const` of `1.0 / 0.0`) is evaluated here.
        ExprKind::Unary(UnOp::Neg, x) => matches!(x.kind, ExprKind::Lit(_)),
        ExprKind::Struct { fields, .. } => fields.iter().all(|(_, x)| is_static_init(x)),
        ExprKind::Variant { fields, .. } => fields.iter().all(is_static_init),
        ExprKind::Array(xs) | ExprKind::Tuple(xs) => xs.iter().all(is_static_init),
        ExprKind::Repeat { elem, .. } => is_static_init(elem),
        _ => false,
    }
}

/// A literal / aggregate expression with the value `v`.
pub fn value_to_expr(m: &Module, v: &Value, ty: CTy, span: onsa_diag::Span) -> Option<Expr> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Loaded, PackageInput};

    /// S-242, W2-13: the build-time evaluation evaluates the `const`s that the
    /// entries reach (one reaches `READ` through `get`), and no other
    /// (`UNREAD` keeps its initializer, a call), so the evaluation and the
    /// reach are the same set.
    #[test]
    fn the_const_stage_evaluates_only_the_reached_consts() {
        let src = "fn three() -> U32 {\n  3\n}\n\nfn four() -> U32 {\n  4\n}\n\nconst READ: U32 = three()\n\nconst UNREAD: U32 = four()\n\npub fn get() -> U32 {\n  READ\n}\n";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let analyzed = crate::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        assert!(analyzed.diagnostics.is_empty());
        let module = crate::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        let get = module.fns.iter().position(|f| f.name.ends_with("get")).map(|i| onsa_core::FnId(i as u32));
        let module = consts_stage(module, &[get.unwrap()]).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        let init = |name: &str| &module.consts.iter().find(|c| c.name.ends_with(name)).unwrap().init.kind;
        assert!(matches!(init("READ"), ExprKind::Lit(Lit::Int(3))), "{:?}", init("READ"));
        assert!(matches!(init("UNREAD"), ExprKind::Call { .. }), "{:?}", init("UNREAD"));
    }

    /// W8-19 U4: a rule of the intervals gives the same or fewer values of
    /// constants of fewer (it is monotone), so the verifier at the boundary
    /// of the evaluation proves again the indexes the stage proved before
    /// it: of a `for` that does not run once its end is evaluated (to 0, or
    /// below its start), of a divisor evaluated to 0.
    #[test]
    fn the_const_stage_proves_again_what_the_stage_proved_of_constants_evaluated() {
        let head = "const LEN: U32 = 8\nconst KK: U32 = 7\nconst Y3: [U32; 3] = [5, 6, 7]\n";
        let looped = |c: &str, lo: &str, hi: &str| {
            format!(
                "{c}\npub fn f(a: U32) -> U32 {{\n  var s = a\n  for i in {lo} ..< {hi} {{\n    s = s + Y3[i]\n  }}\n  s\n}}\n"
            )
        };
        let read = |c: &str, i: &str| format!("{c}\npub fn f(a: U32) -> U32 {{\n  Y3[{i}]\n}}\n");
        let sources = [
            looped("const N: U32 = if KK > 4 { 0 } else { 3 }", "0", "N"),
            looped("const PAD: U32 = LEN % 4", "0", "PAD"),
            looped("const L: U32 = if KK > 4 { 5 } else { 0 }", "L", "3"),
            read("const D: U32 = LEN % 4", "a % D"),
            read("const D: U32 = LEN % 4", "(a & 1) / D"),
        ];
        for body in sources {
            let src = format!("{head}{body}");
            let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
            let analyzed =
                crate::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
            let module = crate::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
            let f = module.fns.iter().position(|f| f.name == "t.f").map(|i| onsa_core::FnId(i as u32)).unwrap();
            let d = onsa_core::dump_item(&module, "t.f");
            assert!(d.contains("[known"), "the stage proves the index:\n{d}");
            if let Err(e) = consts_stage(module, &[f]) {
                panic!("{}\n{src}", e.render(&loaded.sources));
            }
        }
    }
}
