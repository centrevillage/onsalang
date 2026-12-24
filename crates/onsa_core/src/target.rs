//! Placement after lowering and constant evaluation (§4.1, §12.4).

use crate::dump::source_type_name;
use crate::ir::{CTy, Callee, ExprKind, FloatKind, FnDef, FnId, Mode, Module, TyKind, TypeDefKind, TypeId};
use crate::lower::flow::States;
use crate::{Rule, VerifyError};
use onsa_diag::internal::bug;
use onsa_diag::{Code, Diagnostic, Span, Stage};
use onsa_sema::{
    Def, DefId, Defs, Package,
    def::{Fields, FlowTy},
};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy)]
pub struct Target {
    /// Pointer width in bytes.
    pub ptr: u32,
    pub bulk: bool,
    pub fast_budget: Option<i64>,
    pub bulk_budget: Option<i64>,
}

impl Target {
    /// The common size check uses this layout even for a selected target (§4.1).
    pub const UNSELECTED: Self = Self { ptr: 4, bulk: false, fast_budget: None, bulk_budget: None };

    pub(crate) fn is_base(&self) -> bool {
        self.ptr == Self::UNSELECTED.ptr && !self.bulk
    }
}

const SIZE_LIMIT: u64 = i32::MAX as u64;

impl Default for Target {
    fn default() -> Self {
        Self { ptr: 8, bulk: false, fast_budget: None, bulk_budget: None }
    }
}

#[derive(Debug, Clone)]
pub struct Layouts {
    pub target: Target,
    of: Vec<Extent>,
    /// Struct field offsets by TypeId, in declaration order.
    pub offsets: Vec<Vec<u32>>,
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
    m.layout = Some(place_types(m, target, None, None));
}

fn place_types(
    m: &Module,
    target: &Target,
    mut large: Option<&mut Vec<CTy>>,
    truncate: Option<&HashMap<TypeId, u32>>,
) -> Layouts {
    let mut l =
        Layouts { target: *target, of: vec![word(1); m.tys.kinds().len()], offsets: vec![Vec::new(); m.types.len()] };
    for &t in &m.facts.order {
        l.of[t.index()] = l.place_type(m, t, truncate);
        if let Some(large) = &mut large
            && l.too_large(t)
        {
            large.push(t);
        }
    }
    l
}

// S-1379: E0819 is counted as E0409 is (S-1370), E0820 once for each region, at the name of the flow.
/// Check ownership before changing any state or signature (§12.4).
/// On E0819 there is no target layout to verify.
pub fn lay_out(m: &mut Module, target: &Target, defs: &Defs, pkg: &Package, ds: &mut Vec<Diagnostic>) {
    let mut large = Vec::new();
    let base = if target.is_base() { target } else { &Target::UNSELECTED };
    m.layout = Some(place_types(m, base, Some(&mut large), None));
    // A shared child also enlarges unselected parents and types containing them.
    // Keep ordinary errors everywhere, and new overflows in the selected plans.
    if !large.is_empty() && !m.probe_start.is_empty() {
        let plain = place_types(m, base, None, Some(&m.probe_start));
        large.retain(|&t| {
            plain.too_large(t) || matches!(m.tys.kind(t), TyKind::Struct(id) if m.probe_start.contains_key(id))
        });
    }
    let before = ds.len();
    if !large.is_empty() {
        report(m, defs, pkg, large, None, ds);
        if ds.len() != before {
            return;
        }
    }
    if !target.is_base() {
        m.layout = None;
    }
    if target.bulk && m.flows.iter().any(|fl| marked(&fl.states)) {
        let roots = crate::export::roots(m);
        let owners = Owners::find(m, &roots, ds);
        let bad = m.facts.order.iter().copied().filter(|t| owners.state[t.index()].is_some());
        report(m, defs, pkg, bad, Some(&owners), ds);
        if ds.len() != before {
            return;
        }
        crate::bulk::split(m, roots, &owners.stale);
        place_module(m, target);
        report_regions(m, defs, owners.flows, ds);
        if ds.len() != before {
            return;
        }
    } else if !target.is_base() {
        place_module(m, target);
    }
    if target.fast_budget.is_some() || target.bulk_budget.is_some() {
        for &(_, i) in &m.exports.flows {
            let fl = &m.flows[i];
            let state = m.fn_(fl.fns.init).ret;
            let fast = size_align(m, state).0;
            let bulk = bulk_size_align(m, state).0;
            for (region, size, budget) in [("fast", fast, target.fast_budget), ("bulk", bulk, target.bulk_budget)] {
                if let Some(limit) = budget
                    && i64::from(size) > limit
                {
                    ds.push(
                        Diagnostic::new(
                            Stage::Build,
                            Code::E0820,
                            fl.name_span,
                            format!("the {region} region of `{}` exceeds its memory budget", fl.name),
                        )
                        .with_rule(format!("{size} bytes, {region}_budget = {limit} bytes")),
                    );
                }
            }
        }
    }
}

fn report_regions(m: &Module, defs: &Defs, reached: Vec<usize>, ds: &mut Vec<Diagnostic>) {
    // Children precede parents. Suppress a containing flow even when the
    // oversized child occurs inside a replica (§4.1, S-1370).
    let mut over = HashSet::new();
    for i in reached {
        let fl = &m.flows[i];
        let state = m.fn_(fl.fns.init).ret;
        let def = &defs[fl.fns.flow.flow.0 as usize];
        if let Some(d) = m.layouts().region_error(m, state, fl.fns.state, def) {
            let contains = fl.states.iter().any(|(id, _)| {
                fields(m, *id).unwrap().iter().any(|(_, t)| {
                    crate::bulk::child(m, *t).and_then(|(b, _)| b.init).is_some_and(|f| over.contains(&f))
                })
            });
            over.insert(fl.fns.init);
            if !contains {
                ds.push(d);
            }
        }
    }
}

fn ownership(m: &Module, state: CTy, at: Span) -> Diagnostic {
    let TyKind::Struct(id) = *m.tys.kind(state) else { unreachable!() };
    let name = &m.ty(id).name;
    Diagnostic::new(
        Stage::Build,
        Code::E0819,
        at,
        format!("`{name}` cannot be owned as a plain value on a target with `memory.bulk = true`"),
    )
    .with_rule("use a sub-instance or `par~` inside a flow (§12.4, §17.5)")
}

fn marked(states: &States) -> bool {
    states.iter().any(|(_, fs)| fs.iter().any(|x| x.bulk))
}

/// Before splitting, find a bulk state in each value (§12.4). The interface
/// uses all of them, the build keeps only those used by reached functions.
pub(crate) fn bulk_states<'a>(
    m: &Module,
    flows: impl Iterator<Item = (CTy, &'a States)>,
) -> (HashSet<CTy>, Vec<Option<CTy>>) {
    let mut state = vec![None; m.tys.kinds().len()];
    let mut states = HashSet::new();
    for (t, records) in flows {
        if marked(records) {
            state[t.index()] = Some(t);
        }
        states.insert(t);
    }
    // Parts first, including replica arrays. Name the outer state when
    // only a child has a mark.
    for &t in &m.facts.order {
        if let Some(p) = m.value_parts(t).iter().find_map(|p| state[p.index()]) {
            state[t.index()] = Some(if states.contains(&t) { t } else { p });
        }
    }
    (states, state)
}

struct Owners {
    live: crate::Reach,
    flows: Vec<usize>,
    stale: HashSet<FnId>,
    // A bulk state held by this value, only for types in reached functions.
    state: Vec<Option<CTy>>,
}

impl Owners {
    fn find(m: &Module, roots: &[FnId], ds: &mut Vec<Diagnostic>) -> Self {
        let mut live = crate::reach(m, roots);
        let (states, bulk) = bulk_states(m, m.flows.iter().map(|fl| (m.fn_(fl.fns.init).ret, &fl.states)));
        let mut generated = HashSet::new();
        let mut inits = HashSet::new();
        let mut pending = Vec::new();
        for fl in &m.flows {
            if fl.fns.generated().any(|f| live.fns.contains(&f)) {
                pending.push((m.fn_(fl.fns.init).ret, false));
            }
            generated.extend(fl.fns.generated());
            inits.insert(fl.fns.init);
        }
        inits.retain(|&g| bulk[m.fn_(g).ret.index()].is_some());
        // §15.2: a reference can come from an evaluated constant. Inspect
        // the value read by the build, not its initializer.
        let mut constants = HashMap::new();
        for &c in &live.consts {
            if let Some(v) = m.const_value(c)
                && let Some(g) = m.values.fns(v, &mut HashSet::new()).into_iter().find(|g| inits.contains(g))
            {
                constants.insert(c, g);
            }
        }
        live.fns.retain(|id| {
            let f = m.fn_(*id);
            // Parameters, including borrows and inout, have locals too.
            pending.extend(f.locals.iter().map(|l| (l.ty, false)));
            pending.push((f.ret, false));
            !generated.contains(id) && !inits.contains(id)
        });
        let mut stale = HashSet::new();
        for (i, f) in m.fns.iter().enumerate() {
            let id = FnId(i as u32);
            if generated.contains(&id) {
                continue;
            }
            let reached = live.fns.contains(&id);
            if reached {
                for (_, ty) in signature(f, true) {
                    pending.push((ty, true));
                }
            }
            if let Some(body) = &f.body {
                crate::walk::walk_block(body, &mut |e| {
                    if !reached {
                        // An unexported flow can keep a helper that still
                        // calls the old init. It cannot survive the split.
                        if let ExprKind::FnRef(g) | ExprKind::Call { callee: Callee::Fn(g), .. } = e.kind
                            && inits.contains(&g)
                        {
                            stale.insert(id);
                        }
                    } else if let Some(g) = match e.kind {
                        ExprKind::FnRef(g) if inits.contains(&g) => Some(g),
                        ExprKind::Const(c) | ExprKind::ConstOnPath(c) => constants.get(&c).copied(),
                        _ => None,
                    } {
                        ds.push(ownership(m, m.fn_(g).ret, e.span));
                    } else {
                        pending.push((e.ty, e.place_root().is_none()));
                    }
                });
            }
        }
        // §4.1 follows all named parts, including function signatures.
        // Only owned values propagate ownership to their fields (§12.4).
        let mut named = vec![false; bulk.len()];
        let mut state = vec![None; bulk.len()];
        while let Some((t, owned)) = pending.pop() {
            let i = t.index();
            let holds = owned && bulk[i].is_some() && state[i].is_none();
            if named[i] && !holds {
                continue;
            }
            named[i] = true;
            if holds {
                state[i] = bulk[i];
            }
            let kind = m.tys.kind(t);
            if matches!(kind, TyKind::FnPtr(_) | TyKind::Closure(_) | TyKind::Buf(_) | TyKind::Span(_)) {
                pending.extend(kind.parts().map(|p| (p, false)));
            } else {
                let fields_owned = holds && !states.contains(&t);
                pending.extend(m.value_parts(t).into_iter().map(|p| (p, fields_owned)));
            }
        }
        let flows = (0..m.flows.len()).filter(|&i| named[m.fn_(m.flows[i].fns.init).ret.index()]).collect();
        Self { live, flows, state, stale }
    }
}

// S-1370: the innermost user declaration, once across instances.
fn report(
    m: &Module,
    defs: &Defs,
    pkg: &Package,
    bad: impl IntoIterator<Item = CTy>,
    owners: Option<&Owners>,
    ds: &mut Vec<Diagnostic>,
) {
    let own = pkg.modules.iter().map(|m| m.file).collect();
    let mut told = vec![false; m.tys.kinds().len()];
    let mut reported = HashSet::new();
    let mut unnamed = false;
    let mut holders = Vec::new();
    for t in bad {
        if m.value_parts(t).iter().any(|p| told[p.index()]) {
            told[t.index()] = true;
            continue;
        }
        let Some((id, decl)) =
            declaration(m, defs, &own, t).filter(|_| owners.is_none_or(|o| o.state[t.index()] != Some(t)))
        else {
            unnamed = true;
            continue;
        };
        told[t.index()] = true;
        holders.push(t);
        if reported.insert(decl) {
            let def = &defs[decl.0 as usize];
            ds.push(match owners {
                Some(o) => ownership(m, o.state[t.index()].unwrap(), def.name_span),
                None => m.layouts().error(m, id, def, &source_type_name(m, defs, t)),
            });
        }
    }
    if unnamed {
        // Mark the offending value parts only after choosing declarations: two
        // declarations may independently contain the same anonymous type.
        while let Some(t) = holders.pop() {
            for p in m.value_parts(t) {
                if !told[p.index()] && owners.map_or_else(|| m.layouts().too_large(p), |o| o.state[p.index()].is_some())
                {
                    told[p.index()] = true;
                    holders.push(p);
                }
            }
        }
        for (_, (at, t)) in uses(m, defs, pkg, &own, &told, &reported, owners) {
            ds.push(if owners.is_some() { ownership(m, t, at) } else { oversized(at, &source_type_name(m, defs, t)) });
        }
    }
}

fn declaration(m: &Module, defs: &Defs, own: &HashSet<onsa_diag::FileId>, t: CTy) -> Option<(TypeId, DefId)> {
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
        format!(
            "the size of `{name}` exceeds the limit of {SIZE_LIMIT} bytes with 4-byte pointers and bulk memory disabled (§4.1)"
        ),
    )
}

impl Layouts {
    /// A failure leaves the base layout in place, including for the
    /// decision about a constant's step limit (S-1372).
    pub fn too_large(&self, t: CTy) -> bool {
        self.target.is_base() && self.of[t.index()].size > SIZE_LIMIT
    }

    fn region_error(&self, m: &Module, t: CTy, id: TypeId, def: &Def) -> Option<Diagnostic> {
        let b = m.bulk_of(t)?;
        let limit = if self.target.ptr == 4 { SIZE_LIMIT } else { u64::from(u32::MAX) };
        for (region, ty, id) in [("fast", t, id), ("bulk", b.ty, b.id)] {
            if self.of[ty.index()].size > limit {
                let d = Diagnostic::new(
                    Stage::Build,
                    Code::E0409,
                    def.name_span,
                    format!("the {region} region of `{}` exceeds the limit of {limit} bytes (§4.1)", def.name),
                );
                return Some(self.largest(m, id, def, d));
            }
        }
        None
    }

    pub(crate) fn error(&self, m: &Module, id: TypeId, def: &Def, name: &str) -> Diagnostic {
        self.largest(m, id, def, oversized(def.name_span, name))
    }

    fn largest(&self, m: &Module, id: TypeId, def: &Def, d: Diagnostic) -> Diagnostic {
        let mut span = def.name_span;
        // max_by_key takes the last maximum, so visit ties backwards.
        match &m.ty(id).kind {
            TypeDefKind::Struct { fields } | TypeDefKind::Event { inputs: fields } => {
                let (i, (field, _)) = fields
                    .iter()
                    .enumerate()
                    .rev()
                    .max_by_key(|(_, (_, t))| self.of[t.index()].size)
                    .expect("oversized struct has fields");
                if let Some(Fields::Named(fs)) = def.as_struct().map(|s| &s.fields) {
                    span = fs[i].span;
                }
                if let Some(flow) = m.flows.iter().find(|f| f.fns.state == id)
                    && let Some((signal, _)) =
                        flow.probes.iter().find(|(_, p)| p.is_ok_and(|(v, mark, _)| v == i as u32 || mark == i as u32))
                {
                    return d.with_note(signal.span, format!("largest field: `{}`", signal.names.join(".")));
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

fn unreported(m: &Module, told: &[bool], owners: Option<&Owners>) -> Vec<Option<CTy>> {
    // A small handle or function signature can still mention an oversized
    // anonymous type. The parts of a form have lower ids (V-20).
    let mut used = vec![None; told.len()];
    for t in m.tys.ids() {
        if !told[t.index()] {
            used[t.index()] = if let Some(o) = owners {
                o.state[t.index()]
            } else if m.layouts().too_large(t) {
                Some(t)
            } else {
                m.tys.kind(t).parts().find_map(|p| used[p.index()])
            };
        }
    }
    used
}

fn signature(f: &FnDef, owned: bool) -> impl Iterator<Item = (usize, CTy)> {
    f.params
        .iter()
        .enumerate()
        .filter(move |(_, p)| !owned || p.mode == Mode::Move)
        .map(|(i, p)| (i, p.ty))
        .chain([(f.params.len(), f.ret)])
}

/// One use per unit, including all the functions generated for one flow.
fn uses(
    m: &Module,
    defs: &Defs,
    pkg: &Package,
    own: &HashSet<onsa_diag::FileId>,
    told: &[bool],
    reported: &HashSet<DefId>,
    owners: Option<&Owners>,
) -> std::collections::BTreeMap<Span, (Span, CTy)> {
    let used = unreported(m, told, owners);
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
    for t in m.tys.ids().filter(|_| owners.is_none()) {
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
    for c in m.consts.iter().filter(|_| owners.is_none()) {
        initializers.insert(c.span, c.decl);
        if let Some(t) = over(c.ty)
            && user(c.decl)
            && !reported.contains(&c.decl)
        {
            record(defs[c.decl.0 as usize].span, c.span, t);
        }
    }
    let sources: HashMap<_, _> = pkg.modules.iter().map(|m| (m.file, m)).collect();
    let mut generated = vec![None; m.fns.len()];
    for fl in &m.flows {
        for g in fl.fns.generated() {
            generated[g.0 as usize] = Some(fl.fns.flow.flow);
        }
    }
    for (i, (f, flow)) in m.fns.iter().zip(generated).enumerate() {
        if owners.is_some_and(|o| !o.live.fns.contains(&FnId(i as u32))) {
            continue;
        }
        let decl = flow.or(f.decl).or_else(|| initializers.get(&f.span).copied());
        // A derived member constructs the fields of its type, not a separate use.
        if decl.is_some_and(|d| {
            !user(d) || reported.contains(&d) || defs[d.0 as usize].as_fn().is_some_and(|f| f.derived.is_some())
        }) {
            continue;
        }
        let unit = decl.map_or(f.span, |d| defs[d.0 as usize].span);
        if let Some((i, t)) = signature(f, owners.is_some()).find_map(|(i, ty)| Some((i, over(ty)?))) {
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
                    && (owners.is_none() || e.place_root().is_none())
                    && !matches!(&e.kind, crate::ExprKind::Field { base, .. } if told[base.ty.index()])
                {
                    record(unit, e.span, t);
                }
            });
        }
    }
    first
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

/// Size and alignment of the bulk region, including the absent case (§14.2).
pub fn bulk_size_align(m: &Module, state: CTy) -> (u32, u32) {
    m.bulk_of(state).map_or((0, 1), |b| size_align(m, b.ty))
}

/// The layout of a named type for the interface (§12.1).
#[derive(Debug)]
pub struct NamedLayout {
    pub size: u32,
    pub align: u32,
    pub offsets: Vec<u32>,
    pub pointer: bool,
    pub depends_on_bulk: bool,
    /// The bulk pointer, if present, then one entry per field of the plan.
    pub state: Option<Vec<FieldLayout>>,
    pub bulk_size: u32,
    pub bulk_align: u32,
}

impl Layouts {
    pub(crate) fn named(
        &self,
        m: &Module,
        t: CTy,
        id: TypeId,
        def: &Def,
        bulk_state: Option<CTy>,
    ) -> Result<NamedLayout, Diagnostic> {
        let is_state = def.as_struct().and_then(|s| s.flow_ty) == Some(FlowTy::State);
        if self.target.bulk
            && !is_state
            && let Some(s) = bulk_state
        {
            return Err(ownership(m, s, def.name_span));
        }
        if let Some(d) = self.region_error(m, t, id, def) {
            return Err(d);
        }
        let (size, align) = size_align(m, t);
        let state = is_state.then(|| {
            let (pointer, fields) = self.state_fields(m, t);
            pointer.into_iter().chain(fields.into_iter().map(|f| f.layout)).collect()
        });
        let (bulk_size, bulk_align) = bulk_size_align(m, t);
        Ok(NamedLayout {
            size,
            align,
            offsets: self.offsets[id.0 as usize].clone(),
            pointer: m.facts(t).pointer,
            depends_on_bulk: bulk_state.is_some(),
            state,
            bulk_size,
            bulk_align,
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
        self.record_at(ts, |_| {})
    }

    fn record_at(&self, ts: &[CTy], at: impl FnMut(u32)) -> Extent {
        extent(ts.iter().map(|t| self.of[t.index()]), at)
    }

    /// Field offsets of a tuple or the fields of a variant, in declaration order.
    pub fn record_offsets(&self, ts: &[CTy]) -> Vec<u32> {
        let mut offsets = Vec::with_capacity(ts.len());
        self.record_at(ts, |o| offsets.push(o));
        offsets
    }

    /// Offset of the final part (the union) of an enum or event.
    pub fn payload_offset(&self, m: &Module, t: CTy) -> u32 {
        let (TyKind::Enum(id) | TyKind::Struct(id)) = *m.tys.kind(t) else { unreachable!() };
        let mut offset = 0;
        self.tagged(&m.ty(id).kind, |o| offset = o);
        offset
    }

    fn tagged(&self, kind: &TypeDefKind, at: impl FnMut(u32)) -> Extent {
        match kind {
            TypeDefKind::Enum { variants } => {
                let tag = word(crate::layout::tag_kind(variants.len()).bits() / 8);
                let payload = payload_extent(variants.iter().map(|(_, ts)| self.record(ts)));
                extent([tag, payload].into_iter(), at)
            }
            TypeDefKind::Event { inputs } => {
                let values = inputs.iter().filter(|&&(_, t)| t != crate::Types::UNIT);
                let payload = payload_extent(values.map(|&(_, t)| self.of[t.index()]));
                extent([word(4), word(4), payload].into_iter(), at)
            }
            _ => unreachable!(),
        }
    }

    fn place_type(&mut self, m: &Module, t: CTy, truncate: Option<&HashMap<TypeId, u32>>) -> Extent {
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
                    let n = truncate.and_then(|starts| starts.get(id)).map_or(fields.len(), |&n| n as usize);
                    let fields = &fields[..n];
                    let offsets = &mut self.offsets[id.0 as usize];
                    held(extent(fields.iter().map(|(_, t)| self.of[t.index()]), |o| offsets.push(o)))
                }
                kind @ (TypeDefKind::Enum { .. } | TypeDefKind::Event { .. }) => self.tagged(kind, |_| {}),
                TypeDefKind::Opaque => Extent { size: 0, align: 1 },
            },
        }
    }
}

/// Space and alignment for any one of the alternatives, or no payload.
fn payload_extent(parts: impl Iterator<Item = Extent>) -> Extent {
    parts.fold(Extent { size: 0, align: 1 }, |a, b| Extent { size: a.size.max(b.size), align: a.align.max(b.align) })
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
    pub bulk: bool,
    /// Bulk offset, size and alignment of a child or replica array in both regions.
    pub peer: Option<(u32, u32, u32)>,
    pub array_len: Option<u32>,
    pub name: String,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

/// A state field with its module-local type and physical slot (V-26).
pub struct PlacedField {
    pub layout: FieldLayout,
    pub ty: CTy,
    pub slot: (TypeId, u32),
}

impl Layouts {
    /// A flow or replica in plan order. Only a flow has a leading bulk pointer.
    pub fn state_fields(&self, m: &Module, t: CTy) -> (Option<FieldLayout>, Vec<PlacedField>) {
        use crate::bulk::Slot;
        let TyKind::Struct(id) = *m.tys.kind(t) else { unreachable!("state record") };
        let placed =
            |id, i: u32, layout| PlacedField { layout, ty: fields(m, id).unwrap()[i as usize].1, slot: (id, i) };
        let fast = self.field_layouts(m, id, false);
        let Some(b) = m.bulk_of(t) else {
            return (None, (0..).zip(fast).map(|(i, f)| placed(id, i, f)).collect());
        };
        let bulk = self.field_layouts(m, b.id, true);
        let pointer = fields(m, id)
            .unwrap()
            .first()
            .filter(|(_, ty)| matches!(m.tys.kind(*ty), TyKind::Ref(_)))
            .map(|_| fast[0].clone());
        let mut out = Vec::with_capacity(b.slots.len());
        for slot in &b.slots {
            out.push(match *slot {
                Slot::Moved(i, ..) => placed(b.id, i, bulk[i as usize].clone()),
                Slot::Fast(i) => {
                    let mut field = fast[i as usize].clone();
                    field.peer = b.peer[i as usize].map(|k| {
                        let other = &bulk[k as usize];
                        (other.offset, other.size, other.align)
                    });
                    placed(id, i, field)
                }
            });
        }
        (pointer, out)
    }

    pub(crate) fn field_layouts(&self, m: &Module, id: TypeId, bulk: bool) -> Vec<FieldLayout> {
        let offsets = &self.offsets[id.0 as usize];
        fields(m, id)
            .unwrap()
            .iter()
            .zip(offsets)
            .map(|((name, t), &offset)| {
                let (size, align) = size_align(m, *t);
                let array_len = match m.tys.kind(*t) {
                    TyKind::Array(_, n) => Some(*n),
                    _ => None,
                };
                FieldLayout { name: name.clone(), offset, size, align, bulk, peer: None, array_len }
            })
            .collect()
    }
}

/// V-15 (§12.4). V-20 already checked the Core ids.
pub(crate) fn verify_layouts(m: &Module) -> Result<(), VerifyError> {
    let fail =
        |name: &str, msg: &str| VerifyError { rule: Rule::V15, fn_name: name.into(), span: None, message: msg.into() };
    let missing = || fail("the layouts", "layouts do not cover the type tables");
    let l = m.layout.as_ref().ok_or_else(missing)?;
    if l.of.len() != m.tys.kinds().len() || l.offsets.len() != m.types.len() {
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

    const TAP: &str = "flow tap(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 3)
  d
}
";

    fn diagnostics(src: &str, target: Target) -> Vec<Diagnostic> {
        let (_, pkg, a) = crate::tests::checked(src);
        let mut m = crate::lower_with(&pkg, &a, &Default::default()).unwrap();
        let mut ds = Vec::new();
        lay_out(&mut m, &target, &a.defs, &pkg, &mut ds);
        if ds.iter().any(|d| d.code == Code::E0819) {
            assert!(m.layout.is_none() && m.facts.bulk.is_empty());
        }
        if ds.is_empty() {
            verify(&m).unwrap();
        }
        ds
    }

    #[test]
    fn named_bulk_layout_matches_lowered_flows() {
        let src = "pub flow tap(x: F64 at sample) -> F64 at sample {
  @mem(bulk) let d = delay~(x, 3)
  d
}
pub flow pair(x: F64 at sample) -> F64 at sample {
  let a = par~ i in 0 ..< 2 { tap~(x) }
  a[0] + a[1]
}
pub flow top(x: F64 at sample) -> F64 at sample {
  @mem(bulk) let d = delay~(x, 2)
  pair~(x) + d
}";
        let (_, pkg, a) = crate::tests::checked(src);
        for ptr in [4, 8] {
            let target = Target { ptr, bulk: true, ..Default::default() };
            let mut m = crate::lower_with(&pkg, &a, &Default::default()).unwrap();
            let mut ds = Vec::new();
            lay_out(&mut m, &target, &a.defs, &pkg, &mut ds);
            assert!(ds.is_empty(), "{ds:?}");
            let ids: Vec<_> = m.flows.iter().rev().map(|fl| m.type_decls[&fl.fns.state]).collect();
            assert_eq!(ids.len(), 3);
            let layouts = crate::lower::type_layouts(&pkg, &a, &ids, &target, &Default::default());
            for fl in &m.flows {
                let id = fl.fns.state;
                let l = layouts[&m.type_decls[&id]].as_ref().unwrap();
                let t = m.fn_(fl.fns.init).ret;
                let b = m.bulk_of(t).unwrap();
                assert_eq!((l.size, l.align), size_align(&m, t));
                assert_eq!((l.bulk_size, l.bulk_align), size_align(&m, b.ty));
                if a.def(fl.fns.flow.flow).name == "tap" {
                    assert_eq!((l.size, l.bulk_size, l.align, l.bulk_align), (ptr + 8, 24, ptr, 8));
                }
                let fields = l.state.as_ref().unwrap();
                assert_eq!((&*fields[0].name, fields[0].size, fields[0].offset), ("_bulk", ptr, 0));
                let plan = &a.plan(fl.fns.flow).unwrap().fields;
                assert!(fields[1..].iter().map(|f| &f.name).eq(plan.iter().map(|f| &f.name)));
                let mut fast = m.layouts().field_layouts(&m, id, false).into_iter();
                let mut bulk = m.layouts().field_layouts(&m, b.id, true).into_iter().peekable();
                for field in fields {
                    let mut expected = if field.bulk { bulk.next() } else { fast.next() }.unwrap();
                    if let Some(other) = bulk.next_if(|f| f.name == expected.name) {
                        expected.peer = Some((other.offset, other.size, other.align));
                    }
                    assert_eq!(field, &expected);
                }
                assert!(fast.next().is_none() && bulk.next().is_none());
            }
        }
    }

    #[test]
    fn named_bulk_errors_are_local() {
        let src = format!(
            "{TAP}
struct Voice {{ s: tap.State }}
struct Rack {{ voices: [Option[Voice]; 2] }}
flow huge(x: F32 at sample) -> F32 at sample {{
  @mem(bulk) let d = delay~(x, 1073741824)
  d
}}
struct Near {{ x: F64 }}"
        );
        let (_, pkg, a) = crate::tests::checked(&src);
        let ids = ["Rack", "huge.State", "Near"].map(|name| {
            (0..a.defs.len() as u32)
                .map(DefId)
                .find(|&d| a.modules.is_own(a.def(d).module) && a.shown_name(d) == name)
                .unwrap()
        });
        let target = Target { bulk: true, ..Default::default() };
        let layouts = crate::lower::type_layouts(&pkg, &a, &ids, &target, &Default::default());
        let [rack, huge, near] = ids.map(|d| layouts[&d].as_ref());
        let err = rack.unwrap_err();
        assert_eq!((err.code, err.span), (Code::E0819, a.def(ids[0]).name_span));
        assert!(err.message.contains("tap.State"));
        let err = huge.unwrap_err();
        assert_eq!(err.code, Code::E0409);
        assert!(err.notes[0].message.contains("d.buf"));
        assert_eq!(near.unwrap().size, 8);
    }

    #[test]
    fn bulk_owners() {
        let on = Target { bulk: true, ..Default::default() };
        for (before, body, at) in [
            ("", "let _ = tap.init", "tap.init"),
            ("", "let o: Option[tap.State] = None\n  let _ = move o", "None"),
            ("fn take(move s: tap.State) {}", "let _ = take", "tap.State"),
            ("fn make() -> tap.State { tap.init(1.0) }", "let _ = make", "tap.State"),
            (
                "struct Rig { s: tap.State, }\nstruct Boxed { r: Rig, }",
                "let _ = Boxed { r: Rig { s: tap.init(1.0) } }",
                "Rig",
            ),
            ("enum Rig { Voice(tap.State), }", "let _ = Rig.Voice(tap.init(1.0))", "Rig"),
            (
                "struct Rig[T: ?Dup] { v: T, }",
                "let _ = Rig { v: tap.init(1.0) }\n  let _ = Rig { v: [tap.init(1.0)] }",
                "Rig",
            ),
            (
                "fn watch(s: tap.State) { let _ = s }\nfn clear(inout s: tap.State) { tap.reset(inout s) }",
                "let _ = watch\n  let _ = clear",
                "",
            ),
            ("pub fn unused() { let _ = tap.init }\ntest \"own\" { let _ = tap.init(1.0) }", "", ""),
            (
                "fn make(x: F32) -> F32 { var s = tap.init(x)\n tap.reset(inout s)\n x }\n\
              pub flow orphan(x: F32 at sample) -> F32 at sample { x + make(sample_rate()) }",
                "",
                "",
            ),
            ("", "let _ = tap.render([0.0], 1.0)", ""),
        ] {
            let src = format!("{TAP}{before}\n@export\npub fn entry() uses {{Alloc}} {{ {body} }}\n");
            let ds = diagnostics(&src, on);
            assert_eq!(ds.len(), usize::from(!at.is_empty()), "{src}\n{ds:?}");
            for d in ds {
                assert_eq!(d.code, Code::E0819);
                assert_eq!(d.span.text_in(&src), at, "{src}");
                assert!(d.message.contains("tap.State") && d.message.contains("memory.bulk = true"));
                assert!(d.notes[0].message.contains("par~") && d.fixes.is_empty());
            }
        }
    }

    /// The state the value holds is named, when only a child of it has the mark.
    #[test]
    fn bulk_owner_of_a_child() {
        let src = format!(
            "{TAP}flow outer(x: F32 at sample) -> F32 at sample {{ tap~(x) }}\n\
            @export\npub fn entry() {{ let _ = outer.init(1.0) }}\n"
        );
        let ds = diagnostics(&src, Target { bulk: true, ..Default::default() });
        assert!(matches!(&ds[..], [d] if d.code == Code::E0819 && d.message.contains("outer.State")), "{ds:?}");
    }

    #[test]
    fn init_value_positions() {
        let src = format!(
            "{TAP}pub fn unused() {{ let _ = tap.init }}\n\
            @export\npub fn entry() {{ let _ = tap.init }}\n\
            @export\npub fn second() {{ let _ = tap.init }}\n"
        );
        let ds = diagnostics(&src, Target { bulk: true, ..Default::default() });
        let mut offsets: Vec<_> = ds.iter().map(|d| d.span.start as usize).collect();
        offsets.sort();
        assert_eq!(offsets, src.match_indices("tap.init").skip(1).map(|(i, _)| i).collect::<Vec<_>>());
    }

    #[test]
    fn region_budgets() {
        let src = format!("@export\npub {TAP}");
        for (bulk, fast, slow, regions) in [
            (true, 16, 12, &[][..]),
            (true, 15, 12, &["fast"]),
            (true, 16, 11, &["bulk"]),
            (true, 15, 11, &["fast", "bulk"]),
            (false, 20, 0, &[]),
            (false, 19, 0, &["fast"]),
        ] {
            let target = Target { ptr: 8, bulk, fast_budget: Some(fast), bulk_budget: Some(slow) };
            let ds = diagnostics(&src, target);
            assert_eq!(ds.len(), regions.len(), "{target:?}: {ds:?}");
            for (d, region) in ds.iter().zip(regions) {
                assert_eq!(d.code, Code::E0820);
                assert_eq!(d.span.text_in(&src), "tap");
                assert!(d.message.contains(region) && d.notes[0].message.contains("bytes"));
            }
        }
    }

    #[test]
    fn record_and_payload_offsets() {
        use crate::{IntKind, Types};
        let mut m = crate::tests::core("pub enum E { A, B(U8, F64) }\npub fn f(x: E) {}\n");
        let event = TypeId(m.types.len() as u32);
        m.types.push(crate::TypeDef {
            name: "Event".into(),
            kind: TypeDefKind::Event { inputs: vec![("x".into(), Types::BOOL)] },
        });
        let event = m.tys.intern(TyKind::Struct(event));
        place_module(&mut m, &Target::UNSELECTED);
        let l = m.layouts();
        let ts = [Types::BOOL, Types::float(FloatKind::F64), Types::int(IntKind::U16)];
        assert_eq!(l.record_offsets(&ts), [0, 8, 16]);
        assert!(l.record_offsets(&[]).is_empty());
        assert_eq!(l.payload_offset(&m, m.fns[0].params[0].ty), 8);
        assert_eq!(l.payload_offset(&m, event), 8);
    }

    #[test]
    fn rejects_broken_layouts() {
        let mut m = crate::tests::core(
            "pub flow f(x: F32 at sample, a: F32 at param, b: F32 at param) -> F32 at sample {
  delay~(x, 4) * a + b
}
",
        );
        place_module(&mut m, &Target { ptr: 4, ..Default::default() });
        verify(&m).unwrap();
        let id = m.flows[0].fns.params.unwrap();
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
        reject(&|l| l.of[t.index()].size -= 4, "size");
        reject(&|l| l.of[t.index()].align = 2, "alignment");
    }
}
