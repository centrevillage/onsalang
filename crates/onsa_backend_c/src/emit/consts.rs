//! Static initializers of evaluated constants (§6.6).

use super::*;
use onsa_core::values::{ValueId, ValueNode::*, integer};

/// Clock and parameter scalars need no static object. Unit only has a brace initializer.
pub(super) fn inline_literal(cx: &Cx, c: ConstId) -> Option<String> {
    let def = cx.m.const_(c);
    if !matches!(def.kind, onsa_core::ConstKind::Clock | onsa_core::ConstKind::Param) || def.ty == Types::UNIT {
        return None;
    }
    let Scalar(bits) = cx.m.values.node(cx.m.const_value(c)?) else { return None };
    Some(scalar(cx.kind(def.ty), *bits))
}

fn scalar(kind: &TyKind, bits: u64) -> String {
    match kind {
        TyKind::Int(k) => int_lit(*k, integer(*k, bits)),
        TyKind::Float(FloatKind::F32) => f32_lit(f32::from_bits(bits as u32)),
        TyKind::Float(FloatKind::F64) => f64_lit(f64::from_bits(bits)),
        TyKind::Bool => (bits != 0).to_string(),
        TyKind::Char => format!("UINT32_C({bits})"),
        TyKind::Unit => "{ 0 }".into(),
        _ => unreachable!(),
    }
}

/// Resume an aggregate at its next element. Even a large Repeat needs
/// only one frame per level, and all elements write into the same string.
pub(crate) fn value_init(cx: &Cx, root: ValueId) -> String {
    let values = &cx.m.values;
    let mut out = String::new();
    let mut stack = vec![(root, 0usize)];
    while let Some((v, i)) = stack.pop() {
        let ty = values.ty(v);
        let kind = cx.kind(ty);
        if cx.facts.all_zero(v) {
            out.push_str(&zero(cx, ty));
            continue;
        }
        let node = values.node(v);
        match node {
            Scalar(bits) => out.push_str(&scalar(kind, *bits)),
            Fn(f) => out.push_str(cx.fn_name(*f)),
            Scalars(_) => {
                let TyKind::Array(el, n) = kind else { unreachable!() };
                out.push_str("{ { ");
                for j in 0..*n as usize {
                    if j != 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&scalar(cx.kind(*el), values.scalar(v, j)));
                }
                out.push_str(" } }");
            }
            Parts(_) | Repeat(..) | Variant(..) => {
                let child = match node {
                    Repeat(x, n) => (i < *n as usize).then_some(x),
                    Parts(xs) | Variant(_, xs) => xs.get(i),
                    _ => unreachable!(),
                };
                if i == 0 {
                    match (node, kind) {
                        (Variant(tag, xs), TyKind::Enum(id)) => {
                            let _ = write!(out, "{{ .tag = {tag}");
                            if xs.is_empty() {
                                out.push_str(" }");
                                continue;
                            }
                            let name = ident(&cx.variants(*id)[*tag as usize].0);
                            let _ = write!(out, ", .u = {{ .v_{name} = {{ ");
                        }
                        (_, TyKind::Array(..)) => out.push_str("{ { "),
                        _ => out.push_str("{ "),
                    }
                }
                let Some(&x) = child else {
                    out.push_str(match kind {
                        TyKind::Enum(_) => " } } }",
                        TyKind::Array(..) => " } }",
                        _ => " }",
                    });
                    continue;
                };
                if i != 0 {
                    out.push_str(", ");
                }
                match kind {
                    TyKind::Struct(id) => {
                        let _ = write!(out, ".{} = ", cx.field_ident(*id, &cx.fields(*id)[i].0));
                    }
                    TyKind::Tuple(_) | TyKind::Enum(_) => {
                        let _ = write!(out, ".f{i} = ");
                    }
                    _ => {}
                }
                stack.push((v, i + 1));
                stack.push((x, 0));
            }
        }
    }
    out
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
pub(super) fn zero(cx: &Cx, mut ty: CTy) -> String {
    let (mut open, mut closes) = (String::new(), 0);
    let last = loop {
        let (head, braces, next) = match cx.kind(ty) {
            // The braces of `array_init` of none.
            TyKind::Array(el, _) => ("{ { ".to_string(), 2, *el),
            TyKind::Struct(id) => match cx.fields(*id).first() {
                Some((n, t)) => (format!("{{ .{} = ", cx.field_ident(*id, n)), 1, *t),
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
