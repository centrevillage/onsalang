//! Numeric keys of `@param` are constants. Text keys keep their literal (§11.7).

use crate::{ConstId, Lit, Module, ParamInfo, ParamKey, ParamKind, ParamNumber, values};
use onsa_sema::{Def, DefId, def::ParamMeta};

#[derive(Clone, Debug)]
pub struct Params {
    kind: ParamKind,
    pub(crate) numbers: Vec<(ParamKey, ConstId)>,
    texts: Vec<(ParamKey, String)>,
}

impl Params {
    pub(crate) fn default_id(&self) -> ConstId {
        self.numbers.iter().find(|(k, _)| *k == ParamKey::Default).expect("required default").1
    }
}

/// Bind the keys to their roots, also for an interface whose flow itself
/// could not be lowered.
pub fn bind<E>(meta: &ParamMeta, mut id: impl FnMut(DefId) -> Result<ConstId, E>) -> Result<Params, E> {
    let mut p = Params { kind: meta.kind, numbers: Vec::new(), texts: Vec::new() };
    for v in &meta.values {
        if v.key.is_number() {
            p.numbers.push((v.key, id(v.def.expect("numeric parameter definition"))?));
        } else {
            p.texts.push((v.key, v.text.clone().expect("checked string literal")));
        }
    }
    Ok(p)
}

/// Read only after successful evaluation. The scalar's type determines
/// signedness and the width of the float (§11.7).
pub fn info(m: &Module, p: &Params) -> ParamInfo {
    let mut numbers = Vec::new();
    for &(key, id) in &p.numbers {
        let c = m.const_(id);
        let bug = || -> ! { onsa_diag::internal::bug(Some(c.span), "missing scalar value of `@param`") };
        let Some(v) = m.const_value(id) else { bug() };
        let values::ValueNode::Scalar(bits) = *m.values.node(v) else { bug() };
        let number = match values::literal(c.ty, bits) {
            Lit::Int(x) => ParamNumber::Int(x),
            Lit::F32(x) => ParamNumber::Float(x.into()),
            Lit::F64(x) => ParamNumber::Float(x),
            Lit::Bool(x) => ParamNumber::Bool(x),
            _ => bug(),
        };
        numbers.push((key, number));
    }
    ParamInfo { kind: p.kind, numbers, texts: p.texts.clone() }
}

/// Parameter roots survive even when the flow itself could not be lowered.
pub fn roots(m: &Module) -> impl Iterator<Item = (DefId, ConstId)> + '_ {
    (0..).zip(&m.consts).filter(|(_, c)| c.kind == crate::ConstKind::Param).map(|(i, c)| (c.decl, ConstId(i)))
}

/// Check only evaluated values, including those of independent units (§18.1).
pub fn check(m: &Module, defs: &[Def], diagnostics: &mut Vec<onsa_diag::Diagnostic>) {
    let ids: std::collections::HashMap<_, _> = roots(m).collect();
    if ids.is_empty() {
        return;
    }
    for flow in defs.iter().filter_map(Def::as_flow) {
        for meta in flow.inputs.iter().filter_map(|i| i.param.as_ref()) {
            let mut p = Params { kind: meta.kind, numbers: Vec::new(), texts: Vec::new() };
            for v in &meta.values {
                if let Some(&id) = v.def.and_then(|d| ids.get(&d)) {
                    p.numbers.push((v.key, id));
                } else if v.key == ParamKey::Scale {
                    p.texts.push((v.key, v.text.clone().expect("checked scale")));
                }
            }
            if p.numbers.is_empty() {
                continue;
            }
            p.numbers.retain(|&(_, id)| m.const_value(id).is_some());
            check_values(&info(m, &p), meta, defs, diagnostics);
        }
    }
}

/// Each comparison depends only on its operands (§11.7).
fn check_values(p: &ParamInfo, meta: &ParamMeta, defs: &[Def], diagnostics: &mut Vec<onsa_diag::Diagnostic>) {
    use ParamKey::*;
    use onsa_diag::{Code, Diagnostic, Stage};

    let key = |k| meta.values.iter().find(|v| v.key == k);
    let mut error = |k, message: String| {
        let v = key(k).expect("reported parameter key");
        let span = v.def.map_or(v.key_span, |d| defs[d.0 as usize].span);
        diagnostics.push(Diagnostic::new(Stage::Build, Code::E0809, span, format!("`@param` {message} (§11.7)")));
    };
    // All permitted integers (through U32) are exact in f64. Keep F32's
    // shortest spelling for the diagnostic only, never for the comparison.
    let show = |x| match p.kind {
        ParamKind::Float(k) => format!("{:?}", onsa_syntax::float_shown(x, k.width())),
        _ => x.to_string(),
    };
    let mut finite = |k: ParamKey| {
        let x = match p.number(k)? {
            ParamNumber::Int(x) => x as f64,
            ParamNumber::Float(x) => x,
            ParamNumber::Bool(_) => return None,
        };
        if x.is_finite() {
            Some(x)
        } else {
            error(k, format!("`{}` must be finite, found {x}", k.name()));
            None
        }
    };
    let (min, max, default, step) = (finite(Min), finite(Max), finite(Default), finite(Step));
    if let Some((lo, hi)) = min.zip(max).filter(|(lo, hi)| lo >= hi) {
        error(Min, format!("`min` ({}) must be less than `max` ({})", show(lo), show(hi)));
    } else if let Some(x) = default {
        if let Some(lo) = min.filter(|&lo| x < lo) {
            error(Default, format!("`default` ({}) is below `min` ({})", show(x), show(lo)));
        }
        if let Some(hi) = max.filter(|&hi| x > hi) {
            error(Default, format!("`default` ({}) is above `max` ({})", show(x), show(hi)));
        }
    }
    if let Some(x) = step.filter(|&x| x <= 0.0) {
        error(Step, format!("`step` must be positive, found {}", show(x)));
    }
    if p.text(Scale) == Some(ParamInfo::LOG_SCALE) {
        if key(Min).is_none() {
            error(Scale, "`scale: \"log\"` requires a positive `min`".into());
        } else if let Some(x) = min.filter(|&x| x <= 0.0) {
            error(Min, format!("`scale: \"log\"` requires a positive `min`, found {}", show(x)));
        }
    }
}
