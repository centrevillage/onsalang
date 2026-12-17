//! Placement after lowering and constant evaluation (§4.1, §12.4).

use crate::dump::source_type_name;
use crate::ir::{CTy, FloatKind, Module, TyKind, TypeDefKind, TypeId};
use crate::{Rule, VerifyError};
use onsa_diag::internal::bug;
use onsa_diag::{Code, Diagnostic, Span, Stage};
use onsa_sema::{
    Def, DefId, Package,
    def::{Fields, FlowTy},
};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy)]
pub struct Target {
    /// Pointer width in bytes.
    pub ptr: u32,
    pub bulk: bool,
}

impl Default for Target {
    fn default() -> Self {
        Self { ptr: 8, bulk: false }
    }
}

#[derive(Debug, Clone)]
pub struct Layouts {
    target: Target,
    of: Vec<Extent>,
    /// Struct field offsets by TypeId, in declaration order.
    offsets: Vec<Vec<u32>>,
    /// In the order of Module::flows.
    pub flows: Vec<FlowLayout>,
}

#[derive(Debug, Clone, Copy)]
struct Extent {
    size: u64,
    align: u32,
}

fn word(align: u32) -> Extent {
    Extent { size: align.into(), align }
}

// Saturate offsets until the enclosing size is checked.
fn narrow(n: u64) -> u32 {
    n.min(u32::MAX.into()) as u32
}

fn round_up(n: u64, align: u32) -> u64 {
    let a = u64::from(align);
    n.div_ceil(a).saturating_mul(a)
}

/// Place each type once, in the order in which lowering finished its facts
/// (parts first). Replacing a layout leaves the lowered module unchanged.
pub fn place_module(m: &mut Module, target: &Target) {
    m.layout = Some(place_types(m, target, &mut Vec::new()));
}

fn place_types(m: &Module, target: &Target, large: &mut Vec<CTy>) -> Layouts {
    let mut l = Layouts {
        target: *target,
        of: vec![word(1); m.tys.kinds().len()],
        offsets: vec![Vec::new(); m.types.len()],
        flows: Vec::new(),
    };
    for &t in &m.facts.order {
        l.of[t.index()] = l.place_type(m, t);
        if l.too_large(t) {
            large.push(t);
        }
    }
    l.flows = m.flows.iter().map(|f| l.flow_layout(m, f.fns.state)).collect();
    l
}

/// Place the module and report what is over the limit (§4.1). Only an
/// oversized type can contain an oversized value.
// SPEC-GAP(S-1370): the innermost user declaration, once across instances.
pub fn lay_out(m: &mut Module, target: &Target, defs: &[Def], pkg: &Package, ds: &mut Vec<Diagnostic>) {
    if target.bulk && m.flows.iter().flat_map(|fl| &fl.states).any(|(_, fs)| fs.iter().any(|x| x.bulk)) {
        crate::bulk::split(m, defs, pkg);
    }
    let mut large = Vec::new();
    m.layout = Some(place_types(m, target, &mut large));
    let l = m.layouts();
    if large.is_empty() {
        return;
    }
    let own = pkg.modules.iter().map(|m| m.file).collect();
    let mut told = vec![false; l.of.len()];
    let bulk: HashSet<_> = m.facts.bulk.values().map(|b| b.id).collect();
    let mut reported = HashSet::new();
    let mut reported_bulk = HashSet::new();
    let mut unnamed = false;
    let mut holders = Vec::new();
    for t in large {
        if m.value_parts(t).iter().any(|p| told[p.index()]) {
            told[t.index()] = true;
            continue;
        }
        let Some((id, decl)) = declaration(m, defs, &own, t) else {
            unnamed = true;
            continue;
        };
        told[t.index()] = true;
        holders.push(t);
        let region = if bulk.contains(&id) { &mut reported_bulk } else { &mut reported };
        if region.insert(decl) {
            ds.push(l.error(m, id, &defs[decl.0 as usize], &source_type_name(m, defs, t)));
        }
    }
    if unnamed {
        // Mark oversized value parts only after choosing declarations: two
        // declarations may independently contain the same anonymous type.
        while let Some(t) = holders.pop() {
            for p in m.value_parts(t) {
                if l.too_large(p) && !told[p.index()] {
                    told[p.index()] = true;
                    holders.push(p);
                }
            }
        }
        uses(m, defs, pkg, &own, &told, &reported, ds);
    }
}

fn declaration(m: &Module, defs: &[Def], own: &HashSet<onsa_diag::FileId>, t: CTy) -> Option<(TypeId, DefId)> {
    let (TyKind::Struct(id) | TyKind::Enum(id)) = *m.tys.kind(t) else { return None };
    let d = *m.type_decls.get(&id)?;
    let def = &defs[d.0 as usize];
    if !own.contains(&def.name_span.file) {
        return None;
    }
    match def.as_struct().and_then(|s| s.flow_ty) {
        Some(FlowTy::State) => Some((id, def.owner?)),
        Some(_) => None,
        None => Some((id, d)),
    }
}

fn oversized(span: Span, name: &str) -> Diagnostic {
    Diagnostic::new(
        Stage::Build,
        Code::E0409,
        span,
        format!("the size of `{name}` exceeds the U32 limit of {} bytes (§4.1)", u32::MAX),
    )
}

impl Layouts {
    pub fn too_large(&self, t: CTy) -> bool {
        self.of[t.index()].size > u64::from(u32::MAX)
    }

    fn error(&self, m: &Module, id: TypeId, def: &Def, name: &str) -> Diagnostic {
        let mut span = def.name_span;
        let d = oversized(span, name);
        // max_by_key takes the last maximum, so visit ties backwards.
        match &m.ty(id).kind {
            TypeDefKind::Struct { fields } => {
                let (i, (field, _)) = fields
                    .iter()
                    .enumerate()
                    .rev()
                    .max_by_key(|(_, (_, t))| self.of[t.index()].size)
                    .expect("oversized struct has fields");
                if let Some(Fields::Named(fs)) = def.as_struct().map(|s| &s.fields) {
                    span = fs[i].span;
                }
                d.with_note(span, format!("largest field: `{field}`"))
            }
            TypeDefKind::Enum { variants } => {
                let (v, _) = variants
                    .iter()
                    .rev()
                    .max_by_key(|(_, ts)| self.record(ts).size)
                    .expect("oversized enum has variants");
                d.with_note(span, format!("largest variant: `{v}`"))
            }
            TypeDefKind::Opaque => unreachable!(),
        }
    }
}

/// One use per unit, including all the functions generated for one flow.
fn uses(
    m: &Module,
    defs: &[Def],
    pkg: &Package,
    own: &HashSet<onsa_diag::FileId>,
    told: &[bool],
    reported: &HashSet<DefId>,
    ds: &mut Vec<Diagnostic>,
) {
    // A small handle or function signature can still mention an oversized
    // anonymous type. The parts of a form have lower ids (V-20).
    let mut used = vec![None; told.len()];
    for t in m.tys.ids() {
        if !told[t.index()] {
            used[t.index()] =
                if m.layouts().too_large(t) { Some(t) } else { m.tys.kind(t).parts().find_map(|p| used[p.index()]) };
        }
    }
    let over = |t: CTy| used[t.index()];
    let user = |d: DefId| own.contains(&defs[d.0 as usize].name_span.file);
    let mut first = std::collections::BTreeMap::new();
    let mut record = |unit: Span, at: Span, t| {
        let entry = first.entry(unit).or_insert((at, t));
        if at < entry.0 {
            *entry = (at, t);
        }
    };
    // A field may mention an oversized type behind a handle, too.
    for t in m.tys.ids() {
        let Some((_, d)) = declaration(m, defs, own, t) else { continue };
        if told[t.index()] || reported.contains(&d) {
            continue;
        }
        let def = &defs[d.0 as usize];
        let parts = m.value_parts(t).into_iter().rev();
        let field = if let Some(Fields::Named(fs)) = def.as_struct().map(|s| &s.fields) {
            fs.iter().zip(parts).find_map(|(f, p)| Some((f.ty_span, over(p)?)))
        } else if let Some(e) = def.as_enum() {
            e.variants.iter().flat_map(|v| &v.field_spans).zip(parts).find_map(|(&s, p)| Some((s, over(p)?)))
        } else {
            None
        };
        if let Some((at, p)) = field {
            record(def.span, at, p);
        }
    }
    let mut initializers = HashMap::new();
    for c in &m.consts {
        initializers.insert(c.span, c.decl);
        if let Some(t) = over(c.ty)
            && user(c.decl)
            && !reported.contains(&c.decl)
        {
            record(defs[c.decl.0 as usize].span, c.span, t);
        }
    }
    let sources: HashMap<_, _> = pkg.modules.iter().map(|m| (m.file, m)).collect();
    let mut owners = vec![None; m.fns.len()];
    for fl in &m.flows {
        for g in fl.fns.generated() {
            owners[g.0 as usize] = Some(fl.fns.flow);
        }
    }
    for (f, flow) in m.fns.iter().zip(owners) {
        let decl = flow.or(f.decl).or_else(|| initializers.get(&f.span).copied());
        // A derived member constructs the fields of its type, not a separate use.
        if decl.is_some_and(|d| {
            !user(d) || reported.contains(&d) || defs[d.0 as usize].as_fn().is_some_and(|f| f.derived.is_some())
        }) {
            continue;
        }
        let unit = decl.map_or(f.span, |d| defs[d.0 as usize].span);
        let mut signature = f.params.iter().map(|p| p.ty).chain([f.ret]).enumerate();
        if let Some((i, t)) = signature.find_map(|(i, ty)| Some((i, over(ty)?))) {
            // A closure shares its enclosing declaration, but not its signature.
            let at = decl.filter(|_| f.span == unit).and_then(|d| {
                let def = &defs[d.0 as usize];
                let ast = &sources[&def.name_span.file].parsed.ast;
                let onsa_syntax::ast::ItemKind::Fn(sig) = &ast.item(def.item?).kind else { return None };
                let ty = if i == f.params.len() { sig.ret } else { sig.params.get(i)?.ty };
                Some(ast.ty(ty?).span)
            });
            record(unit, at.unwrap_or(f.span), t);
        } else if let Some(body) = &f.body {
            crate::walk::walk_block(body, &mut |e| {
                if let Some(t) = over(e.ty)
                    && !matches!(&e.kind, crate::ExprKind::Field { base, .. } if told[base.ty.index()])
                {
                    record(unit, e.span, t);
                }
            });
        }
    }
    for (_, (at, t)) in first {
        ds.push(oversized(at, &source_type_name(m, defs, t)));
    }
}

impl Module {
    pub fn layouts(&self) -> &Layouts {
        self.layout.as_ref().unwrap_or_else(|| bug(None, "layout read before target placement"))
    }
}

pub fn size_align(m: &Module, ty: CTy) -> (u32, u32) {
    let e = m.layouts().of[ty.index()];
    (narrow(e.size), e.align)
}

/// The layout of a named type for the interface (§12.1).
#[derive(Debug)]
pub struct NamedLayout {
    pub size: u32,
    pub align: u32,
    pub offsets: Vec<u32>,
    pub pointer: bool,
    pub state: Option<FlowLayout>,
}

impl Layouts {
    pub(crate) fn named(&self, m: &Module, t: CTy, id: TypeId, def: &Def) -> Result<NamedLayout, Diagnostic> {
        if self.too_large(t) {
            return Err(self.error(m, id, def, &def.name));
        }
        let (size, align) = size_align(m, t);
        let state = (def.as_struct().and_then(|s| s.flow_ty) == Some(FlowTy::State)).then(|| self.flow_layout(m, id));
        Ok(NamedLayout {
            size,
            align,
            offsets: self.offsets[id.0 as usize].clone(),
            pointer: m.facts(t).pointer,
            state,
        })
    }
}

/// A variant's payload, from the recorded sizes of its parts.
pub fn record_extent(m: &Module, ts: &[CTy]) -> (u32, u32) {
    let e = m.layouts().record(ts);
    (narrow(e.size), e.align)
}

impl Layouts {
    fn record(&self, ts: &[CTy]) -> Extent {
        extent(ts.iter().map(|t| self.of[t.index()]), |_| {})
    }

    fn place_type(&mut self, m: &Module, t: CTy) -> Extent {
        let ptr = self.target.ptr;
        // An empty tuple or struct occupies one byte, an empty array one element (R-504).
        let held = |e: Extent| Extent { size: e.size.max(1), ..e };
        match m.tys.kind(t) {
            TyKind::Int(k) => word(k.bits() / 8),
            TyKind::Bool | TyKind::Unit => word(1),
            TyKind::Float(FloatKind::F32) | TyKind::Char => word(4),
            TyKind::Float(FloatKind::F64) => word(8),
            TyKind::FnPtr(_) | TyKind::Buf(_) | TyKind::Ref(_) => word(ptr),
            TyKind::Span(_) | TyKind::Closure(_) => Extent { size: 2 * u64::from(ptr), align: ptr },
            TyKind::Array(e, n) => {
                let e = self.of[e.index()];
                Extent { size: e.size.saturating_mul((*n).max(1).into()), ..e }
            }
            TyKind::Tuple(ts) => held(self.record(ts)),
            TyKind::Struct(id) | TyKind::Enum(id) => match &m.ty(*id).kind {
                TypeDefKind::Struct { fields } => {
                    let offsets = &mut self.offsets[id.0 as usize];
                    held(extent(fields.iter().map(|(_, t)| self.of[t.index()]), |o| offsets.push(o)))
                }
                TypeDefKind::Enum { variants } => {
                    let tag = word(crate::layout::tag_kind(variants.len()).bits() / 8);
                    let mut payload = Extent { size: 0, align: 1 };
                    for (_, ts) in variants {
                        let e = self.record(ts);
                        payload.size = payload.size.max(e.size);
                        payload.align = payload.align.max(e.align);
                    }
                    extent([tag, payload].into_iter(), |_| {})
                }
                TypeDefKind::Opaque => Extent { size: 0, align: 1 },
            },
        }
    }
}

/// Place parts in order at their natural alignment and pad the record.
fn extent(parts: impl Iterator<Item = Extent>, mut at: impl FnMut(u32)) -> Extent {
    let (mut size, mut align) = (0u64, 1);
    for e in parts {
        size = round_up(size, e.align);
        at(narrow(size));
        size = size.saturating_add(e.size);
        align = align.max(e.align);
    }
    Extent { size: round_up(size, align), align }
}

/// One field placed in a region.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldLayout {
    pub name: String,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

/// A record laid out in declaration order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordLayout {
    pub fields: Vec<FieldLayout>,
    pub size: u32,
    pub align: u32,
}

/// The two records of a flow (§12.4), copied from the type table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlowLayout {
    pub fast_fields: Vec<FieldLayout>,
    pub bulk_fields: Vec<FieldLayout>,
    pub size: u32,
    pub bulk_size: u32,
    pub bulk_align: u32,
    pub align: u32,
}

impl FlowLayout {
    /// End of the last fast field before the trailing padding.
    pub fn fast_end(&self) -> u32 {
        self.fast_fields.iter().map(|f| f.offset.saturating_add(f.size)).max().unwrap_or(0)
    }
}

impl Layouts {
    pub(crate) fn flow_layout(&self, m: &Module, state: TypeId) -> FlowLayout {
        let record = |id: TypeId| {
            let e = self.of[m.tys.find(&TyKind::Struct(id)).unwrap().index()];
            let offsets = &self.offsets[id.0 as usize];
            let fields = fields(m, id).unwrap();
            let part = |((name, t), &offset): (&(String, CTy), &u32)| {
                let v = self.of[t.index()];
                FieldLayout { name: name.clone(), offset, size: narrow(v.size), align: v.align }
            };
            let fs = fields.iter().zip(offsets).map(part).collect();
            (fs, narrow(e.size), e.align)
        };
        let (fast_fields, size, align) = record(state);
        let (bulk_fields, bulk_size, bulk_align) = m.facts.bulk.get(&state).map_or((vec![], 0, 1), |b| record(b.id));
        FlowLayout { fast_fields, bulk_fields, size, bulk_size, align, bulk_align }
    }
}

/// V-15 (§12.4). V-20 already checked the Core ids.
pub(crate) fn verify_layouts(m: &Module) -> Result<(), VerifyError> {
    let fail =
        |name: &str, msg: &str| VerifyError { rule: Rule::V15, fn_name: name.into(), span: None, message: msg.into() };
    let missing = || fail("the layouts", "layouts do not cover the type and flow tables");
    let l = m.layout.as_ref().ok_or_else(missing)?;
    if l.of.len() != m.tys.kinds().len() || l.offsets.len() != m.types.len() || l.flows.len() > m.flows.len() {
        return Err(missing());
    }
    if !m.facts.bulk.is_empty() {
        let is_ref = |t| matches!(m.tys.kind(t), TyKind::Ref(_));
        let held = m.tys.ids().any(|t| {
            let first = usize::from(m.bulk_of(t).is_some_and(|b| b.init.is_some()));
            m.value_parts(t).into_iter().rev().skip(first).chain(m.tys.kind(t).parts()).any(is_ref)
        });
        let local = m.fns.iter().any(|f| is_ref(f.ret) || f.locals.iter().any(|l| is_ref(l.ty)));
        if held || local || m.consts.iter().any(|c| is_ref(c.ty)) {
            return Err(fail("the types", "bulk reference outside state field zero"));
        }
    }
    for (kind, &e) in m.tys.kinds().iter().zip(&l.of) {
        // An opaque declaration has no storage of its own.
        let opaque = matches!(kind, TyKind::Struct(id) if matches!(m.ty(*id).kind, TypeDefKind::Opaque));
        if e.align == 0 || (e.size == 0 && !opaque) || (e.size != u64::MAX && e.size % u64::from(e.align) != 0) {
            return Err(fail(&crate::dump::kind_name(m, kind), "invalid size or alignment"));
        }
        if let TyKind::Struct(id) = *kind
            && let Some(fields) = fields(m, id)
        {
            let d = m.ty(id);
            let offsets = &l.offsets[id.0 as usize];
            if offsets.len() != fields.len() {
                return Err(fail(&d.name, "field offset count"));
            }
            let parts = offsets.iter().zip(fields).map(|(&o, f)| (o, l.of[f.1.index()]));
            verify_record(e, parts).map_err(|msg| fail(&d.name, msg))?;
        }
    }
    for (i, fl) in m.flows.iter().enumerate() {
        let error = |msg| VerifyError { span: Some(fl.name_span), ..fail(&m.ty(fl.fns.state).name, msg) };
        let layout = l.flows.get(i).ok_or_else(|| error("missing flow layout"))?;
        if *layout != l.flow_layout(m, fl.fns.state) {
            return Err(error("region fields, size or alignment"));
        }
    }
    Ok(())
}

pub(crate) fn fields(m: &Module, id: TypeId) -> Option<&[(String, CTy)]> {
    match &m.ty(id).kind {
        TypeDefKind::Struct { fields } => Some(fields),
        _ => None,
    }
}

// Offsets and region sizes saturate at U32.MAX until E0409.
fn verify_record(e: Extent, parts: impl Iterator<Item = (u32, Extent)>) -> Result<(), &'static str> {
    if e.size > u64::from(u32::MAX) {
        return Ok(());
    }
    let mut end = 0;
    for (offset, part) in parts {
        if part.align == 0 || part.align > e.align || offset % part.align != 0 {
            return Err("field alignment");
        }
        if u64::from(offset) < end {
            return Err("field overlap");
        }
        end = u64::from(offset).saturating_add(part.size);
        if end > e.size || e.size % u64::from(part.align) != 0 {
            return Err("record size");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    //! V-15 (§12.4): break one fact of a placed record at a time.

    use super::*;
    use crate::verify::target as verify;

    #[test]
    fn rejects_broken_layouts() {
        let mut m = crate::tests::core(
            "pub flow f(x: F32 at sample, a: F32 at block, b: F32 at block) -> F32 at sample {
  delay~(x, 4) * a + b
}
",
        );
        place_module(&mut m, &Target { ptr: 4, bulk: false });
        verify(&m).unwrap();
        let id = m.flows[0].fns.params;
        let t = m.tys.find(&TyKind::Struct(id)).unwrap();
        let reject = |change: &dyn Fn(&mut Layouts), message: &str| {
            let mut broken = m.clone();
            change(broken.layout.as_mut().unwrap());
            let (e, item) = verify(&broken).expect_err(message);
            assert_eq!(e.rule, Rule::V15);
            assert!(e.message.contains(message), "{e}");
            assert!(item.starts_with("type t.f."), "{item}");
        };
        reject(&|l| l.offsets[id.0 as usize][0] += 1, "alignment");
        reject(&|l| l.offsets[id.0 as usize][1] = 0, "overlap");
        reject(&|l| l.flows[0].size -= 4, "size");
        reject(&|l| l.of[t.index()].align = 2, "alignment");
        reject(&|l| l.flows.clear(), "missing flow layout");
    }
}
