//! Numeric keys of `@param` and `@latency` are constants. Text keys keep their literal (§11.7).

use crate::{ConstId, Lit, Module, ParamKey, ParamKind, ParamNumber, values};
use onsa_diag::{Code, Diagnostic, Span, Stage};
use onsa_sema::def::{Fields, InputMeta, ParamValue};
use onsa_sema::{DefId, Defs, def::ParamMeta};
use std::collections::HashMap;
use std::sync::Arc;

/// One evaluated knob of a flow (§11.7).
#[derive(Debug, Clone)]
pub struct Knob {
    /// Index in the original heading (or the field list for a field check).
    pub input: usize,
    pub name: String,
    pub name_span: Span,
    pub span: Span,
    pub id_span: Option<Span>,
    pub default: Option<ConstId>,
    /// Resolved by Core, including the implicit ID (§11.7).
    pub id: String,
    pub number: u32,
    pub kind: ParamKind,
    pub numbers: Vec<(ParamKey, ParamNumber)>,
    /// Of the text keys other than `id`, and `scale`.
    pub texts: Vec<(ParamKey, String)>,
}

impl Knob {
    pub fn number(&self, key: ParamKey) -> Option<ParamNumber> {
        self.numbers.iter().find(|(k, _)| *k == key).map(|(_, n)| *n)
    }

    pub fn text(&self, key: ParamKey) -> Option<&str> {
        self.texts.iter().find(|(k, _)| *k == key).map(|(_, t)| t.as_str())
    }
}

/// Leaf numbers and the half-open ranges in `Params` order are fixed by
/// KnobShape before evaluation. Hosts have empty ranges. Evaluation fills
/// the values and IDs of the rows without changing their order or ranges.
#[derive(Clone, Debug, Default)]
pub struct KnobTable {
    pub ranges: Vec<std::ops::Range<usize>>,
    pub rows: Option<Vec<Knob>>,
}

impl KnobTable {
    /// Index in Params order. No values are available before evaluation.
    pub fn leaves(&self, param_index: usize) -> Option<&[Knob]> {
        self.rows.as_ref()?.get(self.ranges.get(param_index)?.clone())
    }
}

/// Include independent attribute roots even when lowering omitted their flow.
pub(crate) fn prepare(m: &mut Module, a: &onsa_sema::Analysis) {
    let flows = m.flows.iter().map(|f| f.fns.flow.flow);
    let owners = m
        .consts
        .iter()
        .filter(|c| matches!(c.kind, crate::ConstKind::Param))
        .map(|c| a.def(c.decl).owner.expect("attribute owner"));
    for d in flows.chain(owners) {
        let Some(flow) = a.def(d).as_flow() else { continue };
        m.knobs.entry(d).or_insert_with(|| {
            let mut table = KnobTable::default();
            let mut end = 0;
            for i in flow.inputs.iter().filter(|i| i.caller_clock() == onsa_sema::Clock::Param) {
                let start = end;
                if matches!(i.meta, Some(InputMeta::Param(_))) {
                    end += a.knobs[&i.ty].as_ref().expect("scalar knob").leaves as usize;
                }
                table.ranges.push(start..end);
            }
            Arc::new(table)
        });
    }
}

/// Metadata of a `param` input, before (`Params`) or after (`Knob`) evaluation.
#[derive(Clone, Debug)]
pub enum ParamInputMeta<P> {
    Param(P),
    Host(crate::HostKind),
}

#[derive(Clone, Debug)]
pub struct Params {
    pub(crate) numbers: Vec<(ParamKey, ConstId)>,
}

impl Params {
    pub(crate) fn default_id(&self) -> ConstId {
        self.numbers.iter().find(|(k, _)| *k == ParamKey::Default).expect("required default").1
    }
}

/// Bind numeric keys for the generated default and verification.
pub(crate) fn bind<E>(meta: &ParamMeta, mut id: impl FnMut(DefId) -> Result<ConstId, E>) -> Result<Params, E> {
    let mut numbers = Vec::new();
    for v in &meta.values {
        if v.key.is_number() {
            numbers.push((v.key, id(v.def.expect("numeric parameter definition"))?));
        }
    }
    Ok(Params { numbers })
}

/// A numeric attribute value after evaluation (§11.6–7).
pub fn attr_literal(m: &Module, id: ConstId) -> Lit {
    let c = m.const_(id);
    let bug = || -> ! { onsa_diag::internal::bug(Some(c.span), "missing scalar attribute value") };
    let Some(v) = m.const_value(id) else { bug() };
    let values::ValueNode::Scalar(bits) = *m.values.node(v) else { bug() };
    values::literal(c.ty, bits)
}

fn number(lit: Lit) -> ParamNumber {
    match lit {
        Lit::Int(x) => ParamNumber::Int(x),
        Lit::F32(x) => ParamNumber::Float(x.into()),
        Lit::F64(x) => ParamNumber::Float(x),
        Lit::Bool(x) => ParamNumber::Bool(x),
        _ => unreachable!(),
    }
}

/// Visit the first occurrence of each repeated element, stopping at the first error.
fn visit(m: &Module, v: values::ValueId, path: &str, check: &mut impl FnMut(&str, Lit) -> bool) -> bool {
    use values::ValueNode::*;
    let ty = m.values.ty(v);
    match m.values.node(v) {
        Scalar(bits) => check(path, values::literal(ty, *bits)),
        Scalars(_) => {
            let crate::TyKind::Array(t, n) = *m.tys.kind(ty) else { unreachable!() };
            (0..n).all(|i| check(&format!("{path}.{i}"), values::literal(t, m.values.scalar(v, i as usize))))
        }
        Repeat(child, _) => visit(m, *child, &format!("{path}.0"), check),
        Parts(xs) => xs.iter().enumerate().all(|(i, &x)| visit(m, x, &format!("{path}.{i}"), check)),
        _ => unreachable!(),
    }
}

fn knob<K>(m: &Module, defs: &Defs, source: (usize, &str, Span), meta: &ParamMeta<K>, kind: ParamKind) -> Knob {
    let (input, name, name_span) = source;
    let id = meta.values.iter().find(|v| v.key == ParamKey::Id);
    let id_span = id.and_then(|v| v.def).map(|d| defs[d.0 as usize].span);
    let id = id.and_then(|v| v.text.as_deref()).unwrap_or(name);
    // FNV-1a, low 30 bits (§11.7).
    let hash = id.bytes().fold(0x811c9dc5u32, |h, b| (h ^ u32::from(b)).wrapping_mul(0x01000193));
    let mut p = Knob {
        input,
        name: name.to_owned(),
        name_span,
        span: meta.span,
        id_span,
        default: None,
        id: id.to_owned(),
        number: hash & 0x3fff_ffff,
        kind,
        numbers: Vec::new(),
        texts: Vec::new(),
    };
    for v in &meta.values {
        if v.key.is_number() {
            let Some(&id) = v.def.and_then(|d| m.const_ids.get(&d)) else { continue };
            if v.key == ParamKey::Default {
                p.default = Some(id);
            } else if m.const_value(id).is_some() {
                p.numbers.push((v.key, number(attr_literal(m, id))));
            }
        } else if v.key != ParamKey::Id
            && let Some(text) = &v.text
        {
            p.texts.push((v.key, text.clone()));
        }
    }
    p
}

/// A number of `@param` in the JSON: a number of the kind of the input's
/// type, or a boolean.
#[derive(Debug, Clone, Copy, serde::Serialize)]
#[serde(untagged)]
pub enum ParamNumberIface {
    Float(f64),
    Int(i64),
    Bool(bool),
}

pub fn float_width(p: &Knob) -> onsa_syntax::FloatWidth {
    match p.kind {
        ParamKind::Float(k) => k.width(),
        ParamKind::Int(_) | ParamKind::Bool => onsa_syntax::FloatWidth::F64,
    }
}

pub fn json_number(p: &Knob, k: ParamKey) -> Option<ParamNumberIface> {
    let width = float_width(p);
    p.number(k).map(|n| match n {
        ParamNumber::Float(x) => ParamNumberIface::Float(onsa_syntax::float_shown(x, width)),
        ParamNumber::Int(x) => ParamNumberIface::Int(x as i64),
        ParamNumber::Bool(b) => ParamNumberIface::Bool(b),
    })
}

pub fn export_text(p: &Knob, key: ParamKey) -> &str {
    p.text(key).unwrap_or(if key == ParamKey::Scale { "linear" } else { "" })
}

/// §11.7: points (base + k * inc) / scale for 0 <= k <= last.
/// An increment of zero denotes a continuous range.
#[derive(serde::Serialize)]
pub struct Grid {
    pub base: f64,
    pub inc: f64,
    pub scale: f64,
    pub last: f64,
}

impl Grid {
    pub fn point(&self, k: f64) -> f64 {
        k.mul_add(self.inc, self.base) / self.scale
    }
}

/// Use the digits of Show, not those of the widened F32. Scaling the
/// spelling also avoids rounding a product such as 0.29 * 100 down.
fn decimal_grid(kind: crate::FloatKind, lo: f64, step: f64, hi: f64) -> (f64, f64, f64, f64) {
    let [a, b, c] = [lo, step, hi].map(|x| onsa_syntax::show_float(x, kind.width()));
    let digits = |s: &str| s.split_once('.').unwrap().1.trim_end_matches('0').len();
    let n = digits(&a).max(digits(&b));
    if a.contains('e') || b.contains('e') || n > 15 {
        return (lo, step, hi, 1.0);
    }
    let scaled = |s: &str| format!("{}e{n}", s).parse::<f64>().unwrap();
    let scale = 10f64.powi(n as i32);
    let top = if c.contains('e') || digits(&c) > 15 { hi * scale } else { scaled(&c) };
    (scaled(&a), scaled(&b), top, scale)
}

pub fn grid(p: &Knob) -> Grid {
    use ParamKey::*;
    use ParamNumber::*;
    if p.kind == ParamKind::Bool {
        return Grid { base: 0.0, inc: 1.0, scale: 1.0, last: 1.0 };
    }
    let lo = p.number(Min).unwrap();
    let hi = p.number(Max).unwrap();
    let (base, inc, top, scale) = match (p.kind, lo, hi, p.number(Step)) {
        (_, Int(a), Int(b), step) => {
            let Int(s) = step.unwrap_or(Int(1)) else { unreachable!() };
            (a as f64, s as f64, b as f64, 1.0)
        }
        (ParamKind::Float(k), Float(a), Float(b), Some(Float(s))) => decimal_grid(k, a, s, b),
        (_, Float(a), Float(b), None) => (a, 0.0, b, 1.0),
        _ => unreachable!(),
    };
    let width = top - base;
    let last = if inc == 0.0 {
        0.0
    } else if width.is_finite() {
        (width / inc).floor()
    } else {
        (top / inc - base / inc).floor()
    };
    let mut grid = Grid { base, inc, scale, last };
    // Scaling or division can round up to the next step. Compare in the parameter's type.
    if let Float(max) = hi
        && last > 0.0
    {
        let x = grid.point(last);
        let x = if p.kind == ParamKind::Float(crate::FloatKind::F32) { f64::from(x as f32) } else { x };
        if x > max {
            grid.last -= 1.0;
        }
    }
    grid
}

/// Fill the rows and check only evaluated values, including those of independent units (§18.1).
pub fn check(m: &mut Module, defs: &Defs, diagnostics: &mut Vec<onsa_diag::Diagnostic>) {
    // Even a partial lowering may have an attribute root without its
    // flow. Visit each owner once, in declaration order as in a full check.
    let owners = m
        .consts
        .iter()
        .filter(|c| matches!(c.kind, crate::ConstKind::Param | crate::ConstKind::Latency))
        .map(|c| defs[c.decl.0 as usize].owner.expect("attribute owner"))
        .chain(m.knobs.keys().copied())
        .collect::<std::collections::BTreeSet<_>>();
    for owner in owners {
        let def = &defs[owner.0 as usize];
        let evaluated = |v: &ParamValue| {
            let id = *m.const_ids.get(&v.def?)?;
            Some((id, m.const_value(id)?))
        };
        if let Some(e) = def.as_enum() {
            let mut ids = HashMap::new();
            for meta in e.variants.iter().filter_map(|v| v.param.as_ref()) {
                let Some((id, _)) = meta.values.iter().find(|v| v.key == ParamKey::Id).and_then(evaluated) else {
                    continue;
                };
                let Lit::Int(n) = attr_literal(m, id) else { unreachable!() };
                let span = m.const_(id).span;
                if let Some(first) = ids.insert(n, span) {
                    let mut d =
                        Diagnostic::new(Stage::Build, Code::E0809, span, format!("duplicate variant ID {n} (§11.7)"))
                            .with_note(first, "first used here");
                    d.unit_start = Some(def.name_span.start);
                    diagnostics.push(d);
                    break;
                }
            }
            continue;
        }
        if let Some(s) = def.as_struct() {
            let Fields::Named(fields) = &s.fields else { continue };
            for (i, f) in fields.iter().enumerate() {
                let Some(meta) = &f.param else { continue };
                let Some(kind) = meta.kind else { continue };
                let mut p = knob(m, defs, (i, &f.name, f.span), meta, kind);
                let default = p.default.and_then(|id| m.const_value(id));
                let start = diagnostics.len();
                check_values(&p, &meta.values, defs, diagnostics);
                if diagnostics.len() == start
                    && let Some(v) = default
                {
                    visit(m, v, "", &mut |path, lit| {
                        p.numbers.push((ParamKey::Default, number(lit)));
                        check_values(&p, &meta.values, defs, diagnostics);
                        p.numbers.pop();
                        if !path.is_empty()
                            && let Some(d) = diagnostics.get_mut(start)
                        {
                            d.message = format!("{}{path}: {}", f.name, d.message);
                        }
                        diagnostics.len() == start
                    });
                }
            }
            continue;
        }
        let flow = def.as_flow().expect("attribute owner");
        if let Some(d) = flow.latency.and_then(|l| l.seconds)
            && let Some(&id) = m.const_ids.get(&d)
            && m.const_value(id).is_some()
        {
            let Lit::F32(seconds) = attr_literal(m, id) else { unreachable!() };
            if !seconds.is_finite() || seconds < 0.0 {
                diagnostics.push(Diagnostic::new(
                    Stage::Build,
                    Code::E0809,
                    m.const_(id).span,
                    "`@latency` needs a finite, non-negative `seconds` value (§11.6)",
                ));
            }
        }
        let Some(table) = m.knobs.get(&owner) else { continue };
        let mut ids = Ids::default();
        let mut rows = Vec::new();
        let inputs = flow.inputs.iter().enumerate().filter(|(_, i)| i.caller_clock() == onsa_sema::Clock::Param);
        for ((i, input), range) in inputs.zip(&table.ranges) {
            if range.is_empty() {
                continue;
            }
            let Some(InputMeta::Param(meta)) = &input.meta else { unreachable!() };
            let mut p = knob(m, defs, (i, &input.name, input.name_span), meta, meta.kind);
            if let Some(id) = p.default
                && m.const_value(id).is_some()
            {
                p.numbers.push((ParamKey::Default, number(attr_literal(m, id))));
            }
            // A partial module can lack all roots or have a rejected ID expression.
            if meta.values.iter().any(|v| v.def.is_some_and(|d| m.const_ids.contains_key(&d)))
                && !meta.values.iter().any(|v| v.key == ParamKey::Id && v.text.is_none())
            {
                ids.check(&p, p.id_span.unwrap_or(p.name_span), diagnostics);
                check_values(&p, &meta.values, defs, diagnostics);
            }
            rows.push(p);
        }
        Arc::make_mut(m.knobs.get_mut(&owner).unwrap()).rows = Some(rows);
    }
}

#[derive(Default)]
struct Ids {
    strings: HashMap<String, Span>,
    numbers: HashMap<u32, Span>,
}

impl Ids {
    fn check(&mut self, p: &Knob, span: Span, diagnostics: &mut Vec<Diagnostic>) {
        let error =
            |message: String| Diagnostic::new(Stage::Build, Code::E0809, span, format!("`@param` {message} (§11.7)"));
        if p.id.is_empty() || !p.id.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.')) {
            diagnostics.push(error("`id` must be nonempty and contain only ASCII letters, digits, `_` and `.`".into()));
        } else if let Some(&first) = self.strings.get(&p.id) {
            diagnostics.push(error(format!("duplicate `id` {:?}", p.id)).with_note(first, "first used here"));
        } else {
            self.strings.insert(p.id.clone(), span);
            if let Some(&first) = self.numbers.get(&p.number) {
                diagnostics.push(
                    error(format!("numeric ID {} collides with another parameter", p.number))
                        .with_note(first, "change `id` to avoid the collision with this parameter"),
                );
            } else {
                self.numbers.insert(p.number, span);
            }
        }
    }
}

/// Each comparison depends only on its operands (§11.7).
fn check_values(p: &Knob, values: &[ParamValue], defs: &Defs, diagnostics: &mut Vec<onsa_diag::Diagnostic>) {
    use ParamKey::*;

    let key = |k| values.iter().find(|v| v.key == k);
    let mut error = |k, message: String| {
        let v = key(k).expect("reported parameter key");
        let span = v.def.map_or(v.key_span, |d| defs[d.0 as usize].span);
        diagnostics.push(Diagnostic::new(Stage::Build, Code::E0809, span, format!("`@param` {message} (§11.7)")));
    };
    // All permitted integers (through U32) are exact in f64. Keep F32's
    // shortest spelling for the diagnostic only, never for the comparison.
    let show = |x| match p.kind {
        ParamKind::Float(k) => onsa_syntax::show_float(x, k.width()),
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
            error(k, format!("`{}` must be finite, found {}", k.name(), show(x)));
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
    if p.text(Scale) == Some(ParamKey::LOG_SCALE)
        && let Some(x) = min.filter(|&x| x <= 0.0)
    {
        error(Min, format!("`scale: \"log\"` requires a positive `min`, found {}", show(x)));
    }
}
