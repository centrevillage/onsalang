//! Public C layout of grouped Params (§14.2). The leaf order and paths come from Core.
use super::*;
use crate::names::{float_c, int_c};
use onsa_core::params::{KnobDefault, KnobStep::*, ParamInputMeta};
use onsa_core::{FloatKind, Knob, ParamKind, ParamNumber};

pub fn field(p: &Knob) -> crate::ApiField {
    let mut c_name = p.name.clone();
    for step in &p.path {
        match step {
            Field(_, n, _) => {
                let _ = write!(c_name, ".{n}");
            }
            Index(i) => {
                let _ = write!(c_name, "[{i}]");
            }
        }
    }
    let ty = match (&p.enumeration, p.kind) {
        (Some(v), _) => int_c(v.public_kind()),
        (_, ParamKind::Float(k)) => float_c(k),
        (_, ParamKind::Int(k)) => int_c(k),
        (_, ParamKind::Bool) => "bool",
    };
    crate::ApiField { name: p.code_path(), c_name, c_type: ty.into() }
}

/// Each subtree is a contiguous range. An array repeats its first element's declaration.
pub(super) fn declare(h: &mut String, fields: &mut Vec<crate::ApiField>, rows: &[Knob]) {
    let mut stack = vec![(rows, 0, rows[0].name.clone())];
    while let Some((rows, depth, name)) = stack.pop() {
        let Some(p) = rows.first() else {
            let _ = write!(h, " }} {name};");
            continue;
        };
        match p.path.get(depth) {
            Some(Index(_)) => {
                let Index(last) = rows.last().unwrap().path[depth] else { unreachable!() };
                let n = last + 1;
                stack.push((&rows[..rows.len() / n as usize], depth + 1, format!("{name}[{n}]")));
            }
            Some(Field(..)) => {
                h.push_str(" struct {");
                stack.push((&[], depth, name));
                let key = |p: &Knob| match p.path[depth] {
                    Field(i, ..) => i,
                    _ => unreachable!(),
                };
                for group in rows.chunk_by(|a, b| key(a) == key(b)).rev() {
                    let Field(_, n, _) = &group[0].path[depth] else { unreachable!() };
                    stack.push((group, depth + 1, n.clone()));
                }
            }
            None => {
                let _ = write!(h, " {} {name};", field(p).c_type);
                if let Some(v) = &p.enumeration {
                    let labels = v.variants.iter().map(|x| format!("{} {}", x.id, x.name)).collect::<Vec<_>>();
                    let _ = write!(h, " /* {} */", labels.join(", "));
                }
            }
        }
    }
    fields.extend(rows.iter().map(field));
}

pub(super) fn default(cx: &Cx, meta: ParamInputMeta<&Knob>) -> String {
    meta.default_with(|p| knob_default(cx, p), super::host_default)
}

fn knob_default(cx: &Cx, p: &Knob) -> String {
    use crate::emit::{float_lit, int_lit};
    use ParamNumber::*;
    match (p.default_value(cx.m).unwrap(), p.kind) {
        (KnobDefault::Variant(id), _) => id.to_string(),
        (KnobDefault::Scalar(Float(x)), ParamKind::Float(k)) => {
            let bits = if k == FloatKind::F32 { (x as f32).to_bits().into() } else { x.to_bits() };
            float_lit(bits, k, cx.opts.fp_ftz)
        }
        (KnobDefault::Scalar(Int(x)), ParamKind::Int(k)) => int_lit(k, x),
        (KnobDefault::Scalar(Bool(x)), _) => x.to_string(),
        _ => unreachable!(),
    }
}

pub(super) fn definitions(cx: &mut Cx, e: &FlowExport, s: &mut String) {
    let public = e.name(Params);
    let id = cx.m.flows[e.flow].fns.params.unwrap();
    let inner = cx.names.def(id);
    for op in ["sizeof", "_Alignof"] {
        let _ = writeln!(s, "_Static_assert({op}({public}) == {op}({inner}), \"Params {op}\");");
    }
    let check = |s: &mut String, a: &str, b: &str| {
        let _ = writeln!(s, "_Static_assert(offsetof({public}, {a}) == offsetof({inner}, {b}), \"Params offset\");");
    };
    let defaults = e.grouped_defaults();
    let mut init = String::new();
    for (i, (name, ty, host)) in e.params.iter().enumerate() {
        let root = cx.names.member(id, i);
        if let Some(k) = host {
            check(s, name, root);
            let _ = write!(init, "{}, ", default(cx, ParamInputMeta::Host(*k)));
            continue;
        }
        let rows = e.knobs.leaves(i).unwrap();
        for (j, p) in rows.iter().enumerate() {
            let mut path = root.to_owned();
            let mut t = *ty;
            for step in &p.path {
                match step {
                    Field(k, ..) => {
                        let TyKind::Struct(owner) = *cx.kind(t) else { unreachable!() };
                        let _ = write!(path, ".{}", cx.names.member(owner, *k));
                        t = cx.fields(owner)[*k].1;
                    }
                    Index(k) => {
                        let TyKind::Array(elem, _) = *cx.kind(t) else { unreachable!() };
                        let _ = write!(path, ".a[{k}]");
                        t = elem;
                    }
                }
            }
            if p.enumeration.is_some() {
                path.push_str(".tag");
            }
            check(s, &field(p).c_name, &path);
            if !defaults {
                continue;
            }
            // A trailing run of first children opens that many aggregates.
            let opens = |p: &Knob| p.path.iter().rev().take_while(|x| matches!(x, Index(0) | Field(0, ..))).count();
            init.push_str(&"{ ".repeat(opens(p)));
            init.push_str(&default(cx, ParamInputMeta::Param(p)));
            let keep = rows.get(j + 1).map_or(0, |q| q.path.len() - opens(q));
            init.push_str(&" }".repeat(p.path.len() - keep));
            init.push_str(", ");
        }
    }
    if !defaults {
        return;
    }
    let object = format!("onsa__defaults_{}", e.flow);
    let _ = writeln!(s, "static const {public} {object} = {{ {init}}};");
    let _ = writeln!(s, "void {}({public}* p) {{ *p = {object}; }}", e.name(ParamsDefault));
}
