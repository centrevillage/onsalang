//! Numeric keys of `@param` and `@latency` are constants. Text keys keep their literal (§11.7).

use crate::{ConstId, Lit, Module, ParamKey, ParamKind, ParamNumber, values};
use onsa_diag::{Code, Diagnostic, Span, Stage};
use onsa_sema::def::{Fields, FlowInput, InputMeta, KnobKind, ParamValue};
use onsa_sema::{Analysis, DefId, Defs, def::ParamMeta};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::sync::Arc;

#[derive(Debug, Clone)]
pub enum KnobStep {
    Field(usize, String, Span),
    Index(u32),
}

/// One evaluated knob of a flow (§11.7).
#[derive(Debug, Clone)]
pub struct Knob {
    /// Index in the original heading (or the field list for a field check).
    pub input: usize,
    pub ty: onsa_sema::TyId,
    pub path: Vec<KnobStep>,
    input_has_param_attr: bool,
    /// Enum IDs are U32. The public width is determined separately from the variants.
    pub enumeration: Option<Arc<EnumValues>>,
    pub name: String,
    /// Display text and slash-separated group of this leaf (§11.7).
    pub label: String,
    pub group: String,
    pub name_span: Span,
    pub span: Span,
    pub id_span: Option<Span>,
    /// The outermost written default. Its path to this leaf starts at default_depth.
    pub default: Option<ConstId>,
    default_depth: usize,
    /// Resolved by Core, including the implicit ID (§11.7).
    pub id: String,
    pub number: u32,
    pub kind: ParamKind,
    pub numbers: Vec<(ParamKey, ParamNumber)>,
    /// Of the text keys other than `id`, and `scale`.
    pub texts: Vec<(ParamKey, String)>,
}

#[derive(Debug)]
pub struct EnumValues {
    pub def: DefId,
    /// Declaration order. The index is the internal tag.
    pub variants: Vec<KnobVariant>,
    pub min: u32,
    pub max: u32,
    overlap: Option<(Span, Span)>,
}

impl EnumValues {
    /// Public integer width by the largest variant ID (§11.7).
    pub fn public_kind(&self) -> crate::IntKind {
        crate::layout::tag_kind((self.max as usize).saturating_add(1))
    }
}

#[derive(Debug)]
pub struct KnobVariant {
    pub name: String,
    pub label: String,
    /// Declaration order, equal to the internal tag (§11.7).
    pub id: u32,
    pub span: Span,
}

type Enums = HashMap<DefId, Arc<EnumValues>>;

pub enum KnobDefault {
    Scalar(ParamNumber),
    /// Internal tag, indexing EnumValues::variants.
    Variant(u32),
}

impl Knob {
    /// The source path in the public parameter tables, independent of the ID (§14.2, §14.4).
    pub fn code_path(&self) -> String {
        let mut name = self.name.clone();
        for step in &self.path {
            match step {
                KnobStep::Field(_, n, _) => write!(name, ".{n}"),
                KnobStep::Index(i) => write!(name, ".{i}"),
            }
            .unwrap();
        }
        name
    }

    /// Byte offset within the input and public type, following the leaf's path in the target layout.
    pub fn public_layout(&self, m: &Module, mut ty: crate::CTy) -> (u32, crate::CTy) {
        let mut offset = 0;
        for step in &self.path {
            match (step, m.tys.kind(ty)) {
                (KnobStep::Field(i, ..), crate::TyKind::Struct(id)) => {
                    offset += m.layouts().offsets[id.0 as usize][*i];
                    ty = crate::target::fields(m, *id).unwrap()[*i].1;
                }
                (KnobStep::Index(i), crate::TyKind::Array(elem, _)) => {
                    offset += i * crate::size_align(m, *elem).0;
                    ty = *elem;
                }
                _ => unreachable!(),
            }
        }
        (offset, self.enumeration.as_ref().map_or(ty, |v| crate::Types::int(v.public_kind())))
    }

    /// Project the effective default for the interface and _params_default (§11.7).
    pub fn default_value(&self, m: &Module) -> Option<KnobDefault> {
        use values::ValueNode::*;
        // SPEC-GAP(S-1621): fallback for an invalid enum ID in audition, not an omitted --set.
        if self.default.is_none() && self.enumeration.is_some() {
            return Some(KnobDefault::Variant(0));
        }
        let mut v = m.const_value(self.default?)?;
        for step in &self.path[self.default_depth..] {
            v = match (step, m.values.node(v)) {
                (KnobStep::Field(i, ..), Parts(xs)) => xs[*i],
                (KnobStep::Index(i), Parts(xs)) => xs[*i as usize],
                (KnobStep::Index(_), Repeat(x, _)) => *x,
                (KnobStep::Index(i), Scalars(_)) => {
                    let crate::TyKind::Array(t, _) = *m.tys.kind(m.values.ty(v)) else { unreachable!() };
                    let lit = values::literal(t, m.values.scalar(v, *i as usize));
                    return Some(KnobDefault::Scalar(number(lit)));
                }
                _ => unreachable!(),
            };
        }
        Some(match *m.values.node(v) {
            Scalar(bits) => KnobDefault::Scalar(number(values::literal(m.values.ty(v), bits))),
            Variant(tag, _) => KnobDefault::Variant(tag),
            _ => unreachable!(),
        })
    }

    pub fn field_span(&self) -> Option<Span> {
        self.path.iter().rev().find_map(|s| match s {
            KnobStep::Field(_, _, at) => Some(*at),
            _ => None,
        })
    }

    /// Audition can have leaves without the metadata needed for the parameter table (§18.2).
    pub fn has_metadata(&self) -> bool {
        self.enumeration.is_some()
            || match self.kind {
                ParamKind::Bool => self.default.is_some(),
                _ => self.number(ParamKey::Min).is_some(),
            }
    }

    pub fn is_flat(&self) -> bool {
        self.path.is_empty() && self.enumeration.is_none()
    }

    pub fn is_flat_with_param_attr(&self) -> bool {
        self.is_flat() && self.input_has_param_attr
    }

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
    excess: Option<Span>,
}

impl KnobTable {
    /// Index in Params order. No values are available before evaluation.
    pub fn leaves(&self, param_index: usize) -> Option<&[Knob]> {
        self.rows.as_ref()?.get(self.ranges.get(param_index)?.clone())
    }
}

/// Include independent attribute roots even when lowering omitted their flow.
pub(crate) fn prepare(m: &mut Module, a: &Analysis, entry: Option<DefId>) {
    let flows = m.flows.iter().map(|f| f.fns.flow.flow);
    let owners = m
        .consts
        .iter()
        .filter(|c| matches!(c.kind, crate::ConstKind::Param))
        .map(|c| a.def(c.decl).owner.expect("attribute owner"));
    for d in flows.chain(owners) {
        let Some(flow) = a.def(d).as_flow() else { continue };
        m.knobs.entry(d).or_insert_with(|| {
            // SPEC-GAP(S-1618): only the input's own attribute selects a private knob.
            let boundary = a.def(d).export.is_some() || entry == Some(d);
            let mut table = KnobTable::default();
            let (mut end, mut most, mut largest) = (0u64, 0, None);
            for i in flow.inputs.iter().filter(|i| i.caller_clock() == onsa_sema::Clock::Param) {
                let start = end;
                let selected = match i.meta {
                    Some(InputMeta::Param(_)) => true,
                    Some(InputMeta::Host(_)) => false,
                    None => boundary,
                };
                if selected && let Some(Ok(shape)) = a.knobs.get(&i.ty) {
                    end = end.saturating_add(shape.leaves);
                    if shape.leaves > most {
                        most = shape.leaves;
                        largest = Some(i.name_span);
                    }
                }
                table.ranges.push(start as usize..end as usize);
            }
            if end > 1024 {
                table.excess = largest;
                table.ranges.clear();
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

impl<P> ParamInputMeta<P> {
    /// §14.2, before evaluation (a constant reference) or after it (one leaf).
    pub fn default_with<T>(&self, knob: impl FnOnce(&P) -> T, host: impl FnOnce(ParamNumber) -> T) -> T {
        match self {
            Self::Param(p) => knob(p),
            Self::Host(h) => host(h.default()),
        }
    }
}

impl ParamInputMeta<&Knob> {
    pub fn default_value(&self, m: &Module) -> Option<KnobDefault> {
        self.default_with(|p| p.default_value(m), |n| Some(KnobDefault::Scalar(n)))
    }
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
pub(crate) fn bind<E>(meta: &ParamMeta, mut id: impl FnMut(DefId) -> Result<Option<ConstId>, E>) -> Result<Params, E> {
    let mut numbers = Vec::new();
    for v in &meta.values {
        if v.key.is_number()
            && let Some(value) = id(v.def.expect("numeric parameter definition"))?
        {
            numbers.push((v.key, value));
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

fn knob(m: &Module, source: (usize, &str, Span), ty: onsa_sema::TyId, meta: &ParamMeta, kind: ParamKind) -> Knob {
    let (input, name, name_span) = source;
    let mut p = Knob {
        input,
        ty,
        path: Vec::new(),
        input_has_param_attr: false,
        enumeration: None,
        name: name.to_owned(),
        label: String::new(),
        group: String::new(),
        name_span,
        span: meta.span,
        id_span: None,
        default: None,
        default_depth: 0,
        id: String::new(),
        number: 0,
        kind,
        numbers: Vec::new(),
        texts: Vec::new(),
    };
    let bound = bind(meta, |d| Ok::<_, std::convert::Infallible>(m.const_ids.get(&d).copied())).unwrap();
    for (key, id) in bound.numbers {
        if key != ParamKey::Default && m.const_value(id).is_some() {
            p.numbers.push((key, number(attr_literal(m, id))));
        }
    }
    for v in &meta.values {
        if v.key != ParamKey::Id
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
    if let Some(e) = &p.enumeration {
        return Grid { base: 0.0, inc: 1.0, scale: 1.0, last: f64::from(e.max) };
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

type Shapes = onsa_diag::hash::HashMap<onsa_sema::TyId, Result<onsa_sema::def::KnobShape, onsa_sema::def::KnobError>>;

fn default_root(m: &Module, meta: &ParamMeta) -> Option<ConstId> {
    let v = meta.values.iter().find(|v| v.key == ParamKey::Default)?;
    m.const_ids.get(&v.def?).copied()
}

/// Fill the rows and check only evaluated values, including those of independent units (§18.1).
pub fn check(m: &mut Module, defs: &Defs, shapes: &Shapes, diagnostics: &mut Vec<onsa_diag::Diagnostic>) {
    // Even a partial lowering may have an attribute root without its
    // flow. Visit each owner once, in declaration order as in a full check.
    let mut enums = Enums::new();
    let mut ranges = HashMap::new();
    let mut defaults = Vec::new();
    let owners = m
        .consts
        .iter()
        .filter(|c| matches!(c.kind, crate::ConstKind::Param | crate::ConstKind::Latency))
        .map(|c| defs[c.decl.0 as usize].owner.expect("attribute owner"))
        .chain(defs.param_structs())
        .chain(m.knobs.keys().copied())
        .chain(shapes.values().filter_map(|s| match s.as_ref().ok()?.kind {
            KnobKind::Enum(d) => Some(d),
            _ => None,
        }))
        .collect::<std::collections::BTreeSet<_>>();
    for &owner in &owners {
        let def = &defs[owner.0 as usize];
        if def.as_enum().is_some() {
            enums.insert(owner, Arc::new(enum_values(owner, defs)));
            continue;
        }
        let mut attribute = |i, name, span, ty, meta: &ParamMeta, field, diagnostics: &mut Vec<Diagnostic>| {
            let start = diagnostics.len();
            if let Some(kind) = meta.kind {
                let p = knob(m, (i, name, span), ty, meta, kind);
                ranges.insert(meta.span, check_values(&p, &meta.values, defs, diagnostics));
            }
            if let Some(id) = default_root(m, meta)
                && let Some(value) = m.const_value(id)
            {
                let root = (ty, value, m.const_(id).span, name, meta.span, field);
                // Only groups can depend on a later field. Keep default errors before step errors.
                if meta.kind.is_none() {
                    defaults.push(root);
                } else if let Some(d) = check_default(m, defs, shapes, &ranges, root) {
                    diagnostics.insert(start, d);
                }
            }
        };
        if let Some(s) = def.as_struct() {
            let Fields::Named(fields) = &s.fields else { continue };
            for (i, f) in fields.iter().enumerate() {
                let Some(meta) = &f.param else { continue };
                Ids::check_step(defs, shapes, f.ty, meta, diagnostics);
                attribute(i, f.name.as_str(), f.span, f.ty, meta, Some(f.span), diagnostics);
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
        for (i, input) in flow.inputs.iter().enumerate() {
            if let Some(InputMeta::Param(meta)) = &input.meta {
                attribute(i, &input.name, input.name_span, input.ty, meta, None, diagnostics);
            }
        }
    }
    diagnostics.extend(defaults.into_iter().filter_map(|root| check_default(m, defs, shapes, &ranges, root)));
    for owner in owners {
        let Some(table) = m.knobs.get(&owner) else { continue };
        let def = &defs[owner.0 as usize];
        let flow = def.as_flow().unwrap();
        let rows = flow_rows(m, defs, shapes, flow, table, &enums, diagnostics);
        if let Some(at) = table.excess {
            diagnostics.push(
                Diagnostic::new(Stage::Build, Code::E0809, at, "a flow has at most 1024 knobs (§11.7)")
                    .with_rule("do not use knobs for audio data or tables"),
            );
            continue;
        }
        if def.export.is_some() {
            for range in &table.ranges {
                if let Some((p, (a, b))) =
                    rows[range.clone()].iter().find_map(|p| Some((p, p.enumeration.as_ref()?.overlap?)))
                {
                    let msg = "enum knob display texts must differ ignoring ASCII case (§11.7)";
                    diagnostics.push(
                        Diagnostic::new(Stage::Build, Code::E0809, p.name_span, msg)
                            .with_note(a, "first variant")
                            .with_note(b, "same display text"),
                    );
                }
            }
        }
        Arc::make_mut(m.knobs.get_mut(&owner).unwrap()).rows = Some(rows);
    }
}

fn flow_rows(
    m: &Module,
    defs: &Defs,
    shapes: &Shapes,
    flow: &onsa_sema::def::FlowDef,
    table: &KnobTable,
    enums: &Enums,
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<Knob> {
    let mut ids = Ids::default();
    let mut rows = Vec::new();
    let inputs = flow.inputs.iter().enumerate().filter(|(_, i)| i.caller_clock() == onsa_sema::Clock::Param);
    for (j, (i, input)) in inputs.enumerate() {
        let meta = match &input.meta {
            Some(InputMeta::Param(p)) => Some(p),
            _ => None,
        };
        let valid = meta.is_none_or(|p| Ids::check_step(defs, shapes, input.ty, p, diagnostics));
        // Above the limit the ranges are absent. Check the written step but never expand.
        if table.excess.is_some() || table.ranges[j].is_empty() {
            continue;
        }
        let mut first = None;
        let start = rows.len();
        expand(defs, shapes, m, (i, input), meta, enums, &mut rows);
        for p in &mut rows[start..] {
            // FNV-1a, low 30 bits (§11.7).
            p.number =
                p.id.bytes().fold(0x811c9dc5u32, |h, b| (h ^ u32::from(b)).wrapping_mul(0x01000193)) & 0x3fff_ffff;
            if valid {
                // Register every leaf for later inputs, but report only the first conflict here.
                first = first.or(ids.check(p, p.id_span.unwrap_or(p.name_span)));
            }
            if p.enumeration.is_none()
                && let Some(KnobDefault::Scalar(n)) = p.default_value(m)
            {
                p.numbers.push((ParamKey::Default, n));
            }
        }
        diagnostics.extend(first);
    }
    rows
}

// SPEC-GAP(S-1620): an empty label is absent. An omitted ID step needs an explicit label to be displayed.
fn display_step<'a>(name: &'a str, attr: &'a ParamMeta) -> &'a str {
    let text = |key| attr.values.iter().find(|v| v.key == key).and_then(|v| v.text.as_deref());
    match text(ParamKey::Label) {
        Some(label) if !label.is_empty() => label,
        _ if text(ParamKey::Id) == Some("") => "",
        _ => name,
    }
}

fn display(name: &str, root: &ParamMeta, path: &[KnobStep], attrs: &[&ParamMeta]) -> (String, String) {
    let mut label = display_step(name, root).to_owned();
    let mut group = String::new();
    for (step, attr) in path.iter().zip(attrs) {
        match step {
            KnobStep::Field(_, name, _) => {
                if !label.is_empty() {
                    if !group.is_empty() {
                        group.push('/');
                    }
                    group.push_str(&label);
                }
                label.clear();
                label.push_str(display_step(name, attr));
            }
            KnobStep::Index(i) => {
                let _ = write!(label, " {}", i + 1);
            }
        }
    }
    (label, group)
}

/// Depth-first in declaration order. Each pending child restores the parent prefix.
fn expand(
    defs: &Defs,
    shapes: &Shapes,
    m: &Module,
    (i, input): (usize, &FlowInput),
    meta: Option<&ParamMeta>,
    enums: &Enums,
    rows: &mut Vec<Knob>,
) {
    let source = (i, input.name.as_str(), input.name_span);
    let empty = ParamMeta { kind: None, span: input.name_span, values: vec![] };
    let root = meta.unwrap_or(&empty);
    fn id_key(p: &ParamMeta) -> Option<&ParamValue> {
        p.values.iter().find(|v| v.key == ParamKey::Id)
    }
    let key = id_key(root);
    let mut id = key.and_then(|v| v.text.clone()).unwrap_or_else(|| input.name.clone());
    let mut path = Vec::new();
    let mut attrs = Vec::new();
    let mut stack = vec![(input.ty, 0, id.len(), None, root, None)];
    while let Some((ty, depth, len, step, attr, inherited)) = stack.pop() {
        path.truncate(depth);
        attrs.truncate(depth);
        id.truncate(len);
        if let Some(step) = step {
            let part = match &step {
                KnobStep::Field(_, name, _) => {
                    id_key(attr).and_then(|v| v.text.clone()).unwrap_or_else(|| name.clone())
                }
                KnobStep::Index(index) => index.to_string(),
            };
            if !part.is_empty() {
                if !id.is_empty() {
                    id.push('.');
                }
                id.push_str(&part);
            }
            path.push(step);
            attrs.push(attr);
        }
        let default = inherited.or_else(|| default_root(m, attr).map(|c| (c, path.len())));
        let shape = &shapes[&ty].as_ref().unwrap().kind;
        match shape {
            KnobKind::Array(t, n) => {
                for index in (0..*n).rev() {
                    stack.push((*t, path.len(), id.len(), Some(KnobStep::Index(index)), attr, default));
                }
            }
            KnobKind::Struct(owner, ts) => {
                let Fields::Named(fs) = &defs[owner.0 as usize].as_struct().unwrap().fields else { unreachable!() };
                for (k, (f, t)) in fs.iter().zip(ts).enumerate().rev() {
                    let step = KnobStep::Field(k, f.name.clone(), f.span);
                    stack.push((*t, path.len(), id.len(), Some(step), f.param.as_deref().unwrap_or(&empty), default));
                }
            }
            _ => {
                let (kind, enumeration) = match shape {
                    KnobKind::Leaf(k) => (*k, None),
                    KnobKind::Enum(d) => (ParamKind::Int(onsa_sema::ty::IntKind::U32), Some(enums[d].clone())),
                    _ => unreachable!(),
                };
                let mut p = knob(m, source, ty, attr, kind);
                if let Some((c, depth)) = default {
                    p.default = Some(c);
                    p.default_depth = depth;
                }
                p.input_has_param_attr = meta.is_some();
                (p.label, p.group) = display(&input.name, root, &path, &attrs);
                p.path = path.clone();
                p.enumeration = enumeration;
                p.id.clone_from(&id);
                p.id_span = key.and_then(|v| v.def).map(|d| defs[d.0 as usize].span);
                rows.push(p);
            }
        }
    }
}

#[derive(Default)]
struct Ids {
    strings: HashMap<String, (Span, Option<Span>)>,
    numbers: HashMap<u32, (Span, Option<Span>)>,
}

impl Ids {
    fn check_step(
        defs: &Defs,
        shapes: &Shapes,
        ty: onsa_sema::TyId,
        meta: &ParamMeta,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> bool {
        let Some(v) = meta.values.iter().find(|v| v.key == ParamKey::Id) else { return true };
        let Some(id) = &v.text else { return false };
        let group = matches!(shapes.get(&ty), Some(Ok(onsa_sema::def::KnobShape { kind: KnobKind::Struct(..), .. })));
        if (group || !id.is_empty()) && id.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.')) {
            return true;
        }
        let at = defs[v.def.unwrap().0 as usize].span;
        let required = if group { "" } else { "be nonempty and " };
        let msg = format!("`@param` `id` must {required}contain only ASCII letters, digits, `_` and `.` (§11.7)");
        diagnostics.push(Diagnostic::new(Stage::Build, Code::E0809, at, msg));
        false
    }

    fn check(&mut self, p: &Knob, span: Span) -> Option<Diagnostic> {
        let error =
            |message: String| Diagnostic::new(Stage::Build, Code::E0809, span, format!("`@param` {message} (§11.7)"));
        // SPEC-GAP(S-1625): the input owns the error, with the affected fields in notes.
        let field = p.field_span();
        let notes = |mut d: Diagnostic, previous| {
            if let Some(at) = previous {
                d = d.with_note(at, "knob field");
            }
            if let Some(at) = field
                && field != previous
            {
                d = d.with_note(at, "knob field");
            }
            d
        };
        if let Some(&(first, prev)) = self.strings.get(&p.id) {
            Some(notes(error(format!("duplicate `id` {:?}", p.id)).with_note(first, "first used here"), prev))
        } else {
            self.strings.insert(p.id.clone(), (span, field));
            if let Some(&(first, prev)) = self.numbers.get(&p.number) {
                Some(notes(
                    error(format!("numeric ID {} collides with another parameter", p.number))
                        .with_note(first, "change `id` to avoid the collision with this parameter"),
                    prev,
                ))
            } else {
                self.numbers.insert(p.number, (span, field));
                None
            }
        }
    }
}

/// Each comparison depends only on its operands (§11.7).
fn check_values(p: &Knob, values: &[ParamValue], defs: &Defs, diagnostics: &mut Vec<Diagnostic>) -> Bounds {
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
    let (min, max, step) = (finite(Min), finite(Max), finite(Step));
    let mut bounds = (min, max);
    if let Some((lo, hi)) = min.zip(max).filter(|(lo, hi)| lo >= hi) {
        error(Min, format!("`min` ({}) must be less than `max` ({})", show(lo), show(hi)));
        bounds = (None, None);
    }
    if let Some(x) = step.filter(|&x| x <= 0.0) {
        error(Step, format!("`step` must be positive, found {}", show(x)));
    }
    if p.text(Scale) == Some(ParamKey::LOG_SCALE)
        && let Some(x) = min.filter(|&x| x <= 0.0)
    {
        error(Min, format!("`scale: \"log\"` requires a positive `min`, found {}", show(x)));
    }
    bounds
}

type Bounds = (Option<f64>, Option<f64>);

fn check_default(
    m: &Module,
    defs: &Defs,
    shapes: &Shapes,
    ranges: &HashMap<Span, Bounds>,
    (ty, value, at, name, span, field): (onsa_sema::TyId, values::ValueId, Span, &str, Span, Option<Span>),
) -> Option<Diagnostic> {
    use values::ValueNode::*;
    // Shared values may occupy equally typed fields with different bounds.
    let mut seen = HashSet::new();
    let mut path = name.to_owned();
    let mut stack = vec![(ty, value, Some(span), field, path.len(), String::new())];
    while let Some((ty, v, attr, field, depth, step)) = stack.pop() {
        if !seen.insert((ty, v, attr)) {
            continue;
        }
        path.truncate(depth);
        path.push_str(&step);
        let shape = &shapes.get(&ty)?.as_ref().ok()?.kind;
        let scalar = |lit, index: Option<usize>| {
            let (min, max) = attr.and_then(|a| ranges.get(&a).copied()).unwrap_or_default();
            let (x, width) = match lit {
                Lit::F32(x) => (f64::from(x), Some(onsa_syntax::FloatWidth::F32)),
                Lit::F64(x) => (x, Some(onsa_syntax::FloatWidth::F64)),
                Lit::Int(x) => (x as f64, None),
                Lit::Bool(_) => return None,
                _ => unreachable!(),
            };
            let show = |n: f64| width.map_or_else(|| n.to_string(), |w| onsa_syntax::show_float(n, w));
            let message = if !x.is_finite() {
                format!("`default` must be finite, found {}", show(x))
            } else if let Some(lo) = min.filter(|&lo| x < lo) {
                format!("`default` ({}) is below `min` ({})", show(x), show(lo))
            } else if let Some(hi) = max.filter(|&hi| x > hi) {
                format!("`default` ({}) is above `max` ({})", show(x), show(hi))
            } else {
                return None;
            };
            let prefix = match index {
                Some(i) => format!("{path}.{i}: "),
                None if path != name => format!("{path}: "),
                _ => String::new(),
            };
            let mut d = Diagnostic::new(Stage::Build, Code::E0809, at, format!("{prefix}`@param` {message} (§11.7)"));
            if let Some(f) = field {
                d = d.with_note(f, "knob field");
            }
            Some(d)
        };
        let t = m.values.ty(v);
        match (shape, m.values.node(v)) {
            (KnobKind::Enum(_), Variant(..)) => {}
            (KnobKind::Leaf(_), Scalar(bits)) => {
                if let Some(d) = scalar(values::literal(t, *bits), None) {
                    return Some(d);
                }
            }
            (KnobKind::Array(_, n), Scalars(_)) => {
                let crate::TyKind::Array(elem, _) = *m.tys.kind(t) else { unreachable!() };
                for i in 0..*n as usize {
                    if let Some(d) = scalar(values::literal(elem, m.values.scalar(v, i)), Some(i)) {
                        return Some(d);
                    }
                }
            }
            (KnobKind::Array(t, _), Repeat(x, _)) => stack.push((*t, *x, attr, field, path.len(), ".0".into())),
            (KnobKind::Array(t, _), Parts(xs)) => {
                for (i, &x) in xs.iter().enumerate().rev() {
                    stack.push((*t, x, attr, field, path.len(), format!(".{i}")));
                }
            }
            (KnobKind::Struct(owner, ts), Parts(xs)) => {
                let Fields::Named(fs) = &defs[owner.0 as usize].as_struct().unwrap().fields else { unreachable!() };
                for ((f, &t), &x) in fs.iter().zip(ts).zip(xs).rev() {
                    let attr = f.param.as_ref().map(|a| a.span);
                    stack.push((t, x, attr, Some(f.span), path.len(), format!(".{}", f.name)));
                }
            }
            _ => unreachable!(),
        }
    }
    None
}

fn enum_values(def: DefId, defs: &Defs) -> EnumValues {
    let e = defs[def.0 as usize].as_enum().unwrap();
    let mut table = EnumValues { def, variants: vec![], min: 0, max: (e.variants.len() - 1) as u32, overlap: None };
    let mut labels = HashMap::new();
    for (tag, v) in e.variants.iter().enumerate() {
        let label = v
            .param
            .as_ref()
            .and_then(|p| p.values.iter().find(|p| p.key == ParamKey::Label))
            .and_then(|l| l.text.as_ref())
            .filter(|s| !s.is_empty())
            .unwrap_or(&v.name);
        if table.overlap.is_none()
            && let Some(first) = labels.insert(label.to_ascii_lowercase(), v.span)
        {
            table.overlap = Some((first, v.span));
        }
        table.variants.push(KnobVariant { name: v.name.clone(), label: label.clone(), id: tag as u32, span: v.span });
    }
    table
}
