//! V-16 (§11.6): metadata, generated types and signatures.

use super::{R, Rule, VerifyError};
use crate::FlowMeta;
use crate::ir::*;
use crate::target::fields;
use onsa_sema::clock::ClockStage;
use std::collections::{HashMap, HashSet};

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
        ([_], []) => true,
        ([p, _], [(_, t)]) => signal(p.ty, *t),
        ([p, _], [_, _, ..]) => match *m.tys.kind(p.ty) {
            TyKind::Struct(id) => fields(m, id).is_some_and(|fs| {
                fs.len() == sig.len() && fs.iter().zip(sig).all(|(f, s)| f.0 == s.0 && signal(f.1, s.1))
            }),
            _ => false,
        },
        _ => false,
    }
}

/// Stage arguments use the original input locals. State, time, replica
/// indices and events from calls have other locals even when names coincide.
fn partition(m: &Module, fl: &FlowMeta) -> bool {
    let f = &fl.fns;
    let names = |stage| fl.inputs.iter().filter(move |i| i.2 == stage).map(|i| &i.1);
    if !names(ClockStage::Init).eq(fl.init.iter().map(|i| &i.0))
        || !names(ClockStage::Block).eq(fl.params.iter().map(|i| &i.0))
        || !names(ClockStage::SAMPLE).eq(fl.sig_inputs.iter().map(|i| &i.0))
    {
        return false;
    }
    let mut locals = HashSet::new();
    let mut expected = HashMap::<_, Vec<_>>::new();
    for &(local, _, stage) in &fl.inputs {
        if !locals.insert(local) {
            return false;
        }
        if !matches!(stage, ClockStage::Init | ClockStage::Block) {
            expected.entry(stage).or_default().push(local);
        }
    }
    let tick = (ClockStage::SAMPLE, f.tick);
    let stages = std::iter::once(&tick);
    for &(stage, id) in stages.chain(&f.stages).chain(&f.events) {
        let actual = m.fn_(id).params.iter().map(|p| p.local).filter(|l| locals.contains(l));
        if !actual.eq(expected.remove(&stage).unwrap_or_default()) {
            return false;
        }
    }
    expected.is_empty()
}

pub(super) fn metadata(m: &Module, fl: &FlowMeta) -> R<()> {
    let f = &fl.fns;
    let fail = |name: &str, msg: &str| VerifyError {
        rule: Rule::V16,
        fn_name: name.into(),
        span: Some(fl.name_span),
        message: msg.into(),
    };
    if f.config.is_some() == fl.init.is_empty() || f.config.is_some_and(|id| fields(m, id) != Some(&fl.init)) {
        return Err(fail(&m.fn_(f.init).name, "flow config"));
    }
    if let Some(id) = f.params {
        if fl.params.is_empty()
            || !fields(m, id).is_some_and(|fs| fs.iter().map(|p| (&p.0, p.1)).eq(fl.params.iter().map(|p| (&p.0, p.1))))
        {
            return Err(fail(&m.ty(id).name, "flow parameters"));
        }
    } else if !fl.params.is_empty() {
        return Err(fail(&m.fn_(f.ctl).name, "flow parameters"));
    }
    if !partition(m, fl) {
        return Err(fail(&m.fn_(f.tick).name, "flow inputs by stage"));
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
    let params = f.params.map(TyKind::Struct);
    let prefix = 1 + params.is_some() as usize;
    let events = usize::from(!f.constructors.is_empty());
    let frames = fl.sig_inputs.is_empty() && f.process.is_some_and(|id| m.fn_(id).ret == Types::U32);
    let rest = 1 + events + usize::from(frames || !fl.sig_inputs.is_empty());
    for (id, rest) in [(Some(f.ctl), 0), (f.process, rest), (f.process_inplace, 1 + events)] {
        let Some(id) = id else { continue };
        let g = m.fn_(id);
        if g.params.len() != prefix + rest || params.as_ref().is_some_and(|ty| m.tys.kind(g.params[1].ty) != ty) {
            return Err(fail(&g.name, "parameter struct"));
        }
    }
    let cfg = usize::from(f.config.is_some());
    for (id, rest) in [
        (Some(f.init), 1 + usize::from(m.bulk_of(init.ret).is_some() && init.body.is_some())),
        (f.render, prefix + events + 1),
    ] {
        let Some(id) = id else { continue };
        let g = m.fn_(id);
        if g.params.len() != cfg + rest
            || f.config.is_some_and(|t| *m.tys.kind(g.params[0].ty) != TyKind::Struct(t))
            || (Some(id) == f.render && params.as_ref().is_some_and(|t| m.tys.kind(g.params[cfg].ty) != t))
        {
            return Err(fail(&g.name, "config or parameter struct"));
        }
    }
    if let Some(g) = f.process.map(|id| m.fn_(id))
        && (frames && g.params[prefix + events].ty != Types::U32
            || !inputs(m, &g.params[prefix + events + usize::from(frames)..], &fl.sig_inputs))
    {
        return Err(fail(&g.name, "process inputs"));
    }
    if let Some(g) = f.params_default.map(|id| m.fn_(id))
        && Some(m.tys.kind(g.ret)) != params.as_ref()
    {
        return Err(fail(&g.name, "params_default result"));
    }
    Ok(())
}
