//! Numeric keys of `@param` are constants. Text keys keep their literal (§11.7).

use crate::{ConstId, Lit, Module, ParamInfo, ParamKey, ParamKind, ParamNumber, values};
use onsa_sema::{DefId, def::ParamMeta};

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
