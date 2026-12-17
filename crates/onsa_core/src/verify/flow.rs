//! V-16 (§11.6): metadata, generated types and signatures.

use super::{R, Rule, VerifyError};
use crate::FlowMeta;
use crate::ir::*;
use crate::target::fields;

fn planar(m: &Module, t: CTy) -> (CTy, Option<u32>) {
    match *m.tys.kind(t) {
        TyKind::Array(e, n) => (e, Some(n)),
        _ => (t, None),
    }
}

fn inputs(m: &Module, params: &[Param], sig: &[(String, CTy)]) -> bool {
    let signal = |input, value| {
        let (span, n) = planar(m, input);
        let (elem, count) = planar(m, value);
        n == count && *m.tys.kind(span) == TyKind::Span(elem)
    };
    match (params, sig) {
        ([_, _, _], []) => true,
        ([_, _, p, _], [(_, t)]) => signal(p.ty, *t),
        ([_, _, p, _], [_, _, ..]) => match *m.tys.kind(p.ty) {
            TyKind::Struct(id) => fields(m, id).is_some_and(|fs| {
                fs.len() == sig.len() && fs.iter().zip(sig).all(|(f, s)| f.0 == s.0 && signal(f.1, s.1))
            }),
            _ => false,
        },
        _ => false,
    }
}

pub(super) fn metadata(m: &Module, fl: &FlowMeta) -> R<()> {
    let f = &fl.fns;
    let fail = |name: &str, msg: &str| VerifyError {
        rule: Rule::V16,
        fn_name: name.into(),
        span: Some(fl.name_span),
        message: msg.into(),
    };
    if !fields(m, f.params).is_some_and(|fs| fs.iter().map(|p| (&p.0, p.1)).eq(fl.params.iter().map(|p| (&p.0, p.1)))) {
        return Err(fail(&m.ty(f.params).name, "flow parameters"));
    }
    if !fields(m, f.out).is_some_and(|fs| {
        fs.len() == fl.outputs.len()
            && fs.iter().zip(&fl.outputs).all(|((name, ty), (out, elem, count))| {
                let (buf, n) = planar(m, *ty);
                name == out && n == *count && *m.tys.kind(buf) == TyKind::Buf(*elem)
            })
    }) {
        return Err(fail(&m.ty(f.out).name, "flow outputs"));
    }
    let init = m.fn_(f.init);
    if *m.tys.kind(init.ret) != TyKind::Struct(f.state) {
        return Err(fail(&init.name, "init state"));
    }
    for id in [f.reset, f.tick].into_iter().chain(f.process) {
        let g = m.fn_(id);
        if !g.params.first().is_some_and(|p| p.mode == Mode::Inout && p.ty == init.ret) {
            return Err(fail(&g.name, "inout state"));
        }
    }
    let params = TyKind::Struct(f.params);
    for id in [Some(f.ctl), f.process, f.process_inplace, f.render].into_iter().flatten() {
        let g = m.fn_(id);
        if !g.params.get(1).is_some_and(|p| *m.tys.kind(p.ty) == params) {
            return Err(fail(&g.name, "parameter struct"));
        }
    }
    if let Some(g) = f.process.map(|id| m.fn_(id))
        && !inputs(m, &g.params, &fl.sig_inputs)
    {
        return Err(fail(&g.name, "process inputs"));
    }
    if let Some(g) = f.params_default.map(|id| m.fn_(id))
        && *m.tys.kind(g.ret) != params
    {
        return Err(fail(&g.name, "params_default result"));
    }
    Ok(())
}
