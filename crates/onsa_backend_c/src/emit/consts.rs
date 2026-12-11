//! The static initializers of the `const`s of the unit ([`const_init`]).

use super::*;

// ------------------------------------------------------------ constants

/// A C constant expression (static initializer) for a `const` initializer.
pub(super) fn const_init(cx: &mut Cx, e: &Expr) -> R<String> {
    match &e.kind {
        ExprKind::Lit(l) => Ok(lit(l, cx.kind(e.ty))),
        ExprKind::Const(c) => {
            let init = cx.m.const_(*c).init.clone();
            const_init(cx, &init)
        }
        ExprKind::Unary(UnOp::Neg, x) => match (&x.kind, cx.kind(e.ty)) {
            (ExprKind::Lit(Lit::Int(v)), TyKind::Int(k)) => Ok(int_lit(*k, -*v)),
            (ExprKind::Lit(Lit::F32(v)), _) => Ok(f32_lit(-*v)),
            (ExprKind::Lit(Lit::F64(v)), _) => Ok(f64_lit(-*v)),
            _ => Err(unsupported(e.span, Feature::ConstInitializer, &[])),
        },
        ExprKind::Cast(x) => {
            let inner = const_init(cx, x)?;
            let ty = cx.names.name(e.ty);
            Ok(format!("(({ty}){inner})"))
        }
        ExprKind::Array(xs) => {
            let parts: Vec<String> = xs.iter().map(|x| const_init(cx, x)).collect::<R<_>>()?;
            Ok(array_init(cx, e.ty, &parts))
        }
        ExprKind::Repeat { elem, n } => {
            let v = const_init(cx, elem)?;
            Ok(array_init(cx, e.ty, &vec![v; *n as usize]))
        }
        ExprKind::Tuple(xs) => {
            let parts: Vec<String> =
                xs.iter().enumerate().map(|(i, x)| Ok(format!(".f{i} = {}", const_init(cx, x)?))).collect::<R<_>>()?;
            Ok(format!("{{ {} }}", parts.join(", ")))
        }
        ExprKind::Struct { ty, fields } => {
            if cx.fields(*ty).is_empty() {
                return Ok("{ 0 }".into());
            }
            let parts: Vec<String> = fields
                .iter()
                .map(|(k, x)| Ok(format!(".{} = {}", cx.field_name(*ty, *k)?, const_init(cx, x)?)))
                .collect::<R<_>>()?;
            Ok(format!("{{ {} }}", parts.join(", ")))
        }
        ExprKind::Variant { ty, tag, fields } => {
            let vname = ident(&cx.variants(*ty)[*tag as usize].0);
            if fields.is_empty() {
                return Ok(format!("{{ .tag = {tag} }}"));
            }
            let parts: Vec<String> = fields
                .iter()
                .enumerate()
                .map(|(i, x)| Ok(format!(".f{i} = {}", const_init(cx, x)?)))
                .collect::<R<_>>()?;
            Ok(format!("{{ .tag = {tag}, .u = {{ .v_{vname} = {{ {} }} }} }}", parts.join(", ")))
        }
        // The address of a function, after the prototypes (`emit_unit`).
        ExprKind::FnRef(g) => Ok(cx.fn_name(*g).to_string()),
        // The driver inlines the value of a `const` evaluated at build time (T4-5).
        _ => Err(unsupported(e.span, Feature::ConstInitializer, &[])),
    }
}

/// Whether the initializer `e` names a function, through the `const`s it reads too
/// ([`const_init`] writes them in it): such a `const` follows the prototypes (`emit_unit`).
pub(super) fn names_fn(m: &Module, e: &Expr) -> bool {
    let mut named = false;
    onsa_core::walk::built_expr(e, &mut |x| match &x.kind {
        ExprKind::FnRef(_) => named = true,
        ExprKind::Const(c) => named = named || names_fn(m, &m.const_(*c).init),
        _ => {}
    });
    named
}

/// The braces of an array of the type `ty` of the elements `parts`. The C
/// array of none has one element (`a[1]`), zero: braced to its first scalar,
/// as gcc's `-Wmissing-braces` takes it in another initializer (an empty one
/// is C23, R-432).
pub(super) fn array_init(cx: &Cx, ty: CTy, parts: &[String]) -> String {
    match (parts.is_empty(), cx.kind(ty)) {
        (true, TyKind::Array(el, _)) => format!("{{ {{ {} }} }}", zero(cx, *el)),
        _ => format!("{{ {{ {} }} }}", parts.join(", ")),
    }
}

/// A zero of the type `ty` as a C initializer, braced to its first scalar:
/// down the first parts in a loop, so a chain of declarations takes no stack
/// of Rust (R-319).
fn zero(cx: &Cx, mut ty: CTy) -> String {
    let (mut open, mut closes) = (String::new(), 0);
    let last = loop {
        let (head, braces, next) = match cx.kind(ty) {
            // The braces of `array_init` of none.
            TyKind::Array(el, _) => ("{ { ".to_string(), 2, *el),
            TyKind::Struct(id) => match cx.fields(*id).first() {
                Some((n, t)) => (format!("{{ .{} = ", ident(n)), 1, *t),
                None => break "{ 0 }",
            },
            TyKind::Tuple(ts) => match ts.first() {
                Some(t) => ("{ .f0 = ".to_string(), 1, *t),
                None => break "{ 0 }",
            },
            // A tag, a pointer or a unit first.
            TyKind::Enum(_) | TyKind::Unit | TyKind::Span(_) | TyKind::Buf(_) => break "{ 0 }",
            _ => break "0",
        };
        open.push_str(&head);
        closes += braces;
        ty = next;
    };
    format!("{open}{last}{}", " }".repeat(closes))
}
