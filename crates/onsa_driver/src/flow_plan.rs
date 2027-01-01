//! A selected flow's state after placement (§12.4, tools §2).
pub mod probes;
mod sites;
use crate::interface::StateTypes;
use crate::{Analyzed, InternalError};
use onsa_core::{CTy, Module, TyKind, size_align, target::bulk_size_align};
use onsa_sema::clock::Ratio;
use onsa_sema::flow::{Counter, Field, FieldOf, Part, Port};
use onsa_sema::flow_names::Modifier;
use onsa_sema::{ClockStage, FlowId, PlanKind, PlanNode};
use serde::{Deserialize, Serialize};
pub use sites::{Callee, Key, Step};
use sites::{Sites, Source};
use std::collections::HashMap;

#[derive(Debug, Serialize, Deserialize)]
pub struct FlowPlan {
    pub id: String,
    /// Body zero is the selected flow. All body references index this array.
    pub bodies: Vec<Body>,
}

impl FlowPlan {
    /// Check references on the way back from the browser, including disconnected bodies.
    pub fn check_indices(&self) -> Result<(), &'static str> {
        let mut marks = vec![0; self.bodies.len()];
        if marks.is_empty() {
            return Err("missing root body");
        }
        // A second visit closes a body after all its children (iterative DFS).
        let mut stack: Vec<_> = (0..marks.len()).map(|i| (i, false)).collect();
        while let Some((i, done)) = stack.pop() {
            let mark = marks.get_mut(i).ok_or("body index out of range")?;
            if done {
                *mark = 2;
                continue;
            }
            match *mark {
                2 => continue,
                1 => return Err("cyclic plan"),
                _ => *mark = 1,
            }
            stack.push((i, true));
            let body = &self.bodies[i];
            let mut counts = vec![(0, 0, 0); body.rows.len()];
            for (j, row) in body.rows.iter().enumerate() {
                if let Some((s, n)) = row.text
                    && s.checked_add(n).is_none_or(|end| end > body.tokens.len())
                {
                    return Err("token range out of bounds");
                }
                if let Kind::Node(_, links) = &row.kind {
                    if let Some((k, _)) = row.kind.child() {
                        stack.push((k, false));
                    }
                    let guards = links.iter().filter(|l| matches!(l, Link::When(_) | Link::Branch(_))).count();
                    let bounds = links.iter().filter(|l| matches!(l, Link::Boundary { .. })).count();
                    let width = links.iter().filter(|l| !matches!(l, Link::Branch(_))).count();
                    counts[j] = (guards, bounds, width);
                    for link in links {
                        match link {
                            Link::When(k) | Link::Branch(k) if *k as usize >= guards => {
                                return Err("guard index out of range");
                            }
                            Link::Boundary { bound, .. } if *bound as usize >= bounds => {
                                return Err("boundary index out of range");
                            }
                            _ => {}
                        }
                    }
                }
            }
            for row in &body.rows {
                let Kind::Piece(j, part) = row.kind else { continue };
                let Some(Kind::Node(head, _)) = body.rows.get(j).map(|r| &r.kind) else {
                    return Err("invalid head index");
                };
                let (guards, bounds, width) = counts[j];
                let valid = match part {
                    Part::On(k) | Part::Count(k) | Part::Held(k) => (k as usize) < guards,
                    Part::Back(k) => (k as usize) < width,
                    Part::Deal(k) => (k as usize) < bounds,
                    Part::Gather { bound, port } => {
                        let width = match (port, head) {
                            (Port::Cond(_), _) => width,
                            (Port::Input(_), Head::Child(k)) => self.bodies.get(*k).map_or(0, |b| b.inputs.len()),
                            _ => 0,
                        };
                        let (Port::Cond(k) | Port::Input(k)) = port;
                        (bound as usize) < bounds && (k as usize) < width
                    }
                    _ => true,
                };
                if !valid {
                    return Err("piece index out of range");
                }
            }
        }
        Ok(())
    }
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Body {
    /// Qualified declaration and input stages. A replica has neither.
    #[serde(deserialize_with = "Option::deserialize")]
    pub flow: Option<String>,
    pub inputs: Vec<Stage>,
    pub counter: Counter,
    pub(crate) has_counts: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(crate) inner_lets: bool,
    /// Widths of one instance in the two regions, including padding.
    pub fast: u32,
    pub bulk: u32,
    /// Code tokens (kind, spelling) shared by all text ranges in this body.
    pub tokens: Vec<(String, String)>,
    pub rows: Vec<Row>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Row {
    /// Generated name local to this body (§11.6), for display only.
    pub name: String,
    pub kind: Kind,
    /// Pieces take their position from their head.
    #[serde(deserialize_with = "Option::deserialize")]
    pub key: Option<Key>,
    pub path: Vec<Step>,
    /// First token and length, in this body.
    #[serde(deserialize_with = "Option::deserialize")]
    pub text: Option<(usize, usize)>,
    /// Canonical type definition of a value. Children and replicas refer to bodies.
    #[serde(deserialize_with = "Option::deserialize")]
    pub shape: Option<String>,
    pub ty: String,
    pub bulk: bool,
    pub offset: u32,
    pub size: u32,
    /// The second region of a split child or replica array.
    #[serde(deserialize_with = "Option::deserialize")]
    pub bulk_offset: Option<u32>,
    /// Child's _initialized byte in this body's fast region, if init can skip it.
    #[serde(deserialize_with = "Option::deserialize")]
    pub ready: Option<u32>,
    /// Exclusive upper bound. The width of the unsigned value is `size`.
    #[serde(deserialize_with = "Option::deserialize")]
    pub below: Option<u32>,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Kind {
    Tick,
    TickHi,
    // Stage of the value and whether it is kept for a faster read (§11.3).
    Input(Stage, bool),
    Let(Stage, bool),
    Hoist(Stage, bool),
    /// Own field (the buffer for a ring). The chain is inner first: the
    /// first when or boundary drives the head, the parent drives the outside.
    /// Each link’s position is its index in the chain.
    Node(Head, Vec<Link>),
    /// Row of the head in this body and role in that node.
    Piece(usize, Part),
}

impl Kind {
    pub(crate) fn child(&self) -> Option<(usize, u32)> {
        match *self {
            Self::Node(Head::Child(id), _) => Some((id, 1)),
            Self::Node(Head::Par { body, count, .. }, _) => Some((body, count)),
            _ => None,
        }
    }

    pub(crate) fn component(&self) -> bool {
        matches!(self, Self::Node(..)) && !matches!(self, Self::Node(Head::Par { state: false, .. }, _))
    }
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Head {
    Prev,
    Delay(String),
    Vdelay(String),
    Child(usize),
    Par { body: usize, count: u32, state: bool },
}

/// Indices are local to the chain, as in `Part::Count`, `Gather` and `Deal`.
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Link {
    When(u32),
    Branch(u32),
    Boundary { bound: u32, modifier: Modifier, ratio: Ratio },
    ResetIf,
}

fn chain(node: &PlanNode) -> Vec<Link> {
    let mut links: Vec<_> = node.chain.iter().map(|_| Link::ResetIf).collect();
    for (i, guard) in (0..).zip(&node.guards) {
        if guard.cond.is_some() {
            links[guard.at as usize] = Link::When(i);
        } else {
            links.push(Link::Branch(i));
        }
    }
    for (i, b) in (0..).zip(&node.bounds) {
        let at = b.at as usize;
        links[at] = Link::Boundary { bound: i, modifier: node.chain[at].modifier, ratio: b.ratio };
    }
    links
}

/// No event-source numbers from the analysis survive into a plan.
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stage {
    Init,
    Param,
    Tick(Ratio),
    Event,
}

impl From<ClockStage> for Stage {
    fn from(s: ClockStage) -> Self {
        match s {
            ClockStage::Init => Self::Init,
            ClockStage::Param => Self::Param,
            ClockStage::Tick(r) => Self::Tick(r),
            ClockStage::Event(_) => Self::Event,
        }
    }
}

/// Plan a declaration by its graph/play name, even if its ports cannot be exported.
pub fn plan_loaded(loaded: &mut crate::Loaded, name: &str) -> Result<Option<FlowPlan>, InternalError> {
    let (analyzed, checked) = crate::checked_loaded(loaded, crate::Purpose::Check)?;
    let Some(module) = checked.core() else { return Ok(None) };
    crate::guard(|| {
        let Ok(id) = crate::graph::find_flow(&analyzed, name, loaded.focus_module().as_deref()) else {
            return Ok(None);
        };
        let root = module.flows.iter().position(|f| f.fns.flow == FlowId::decl(id)).unwrap_or_else(|| {
            onsa_diag::internal::bug(Some(analyzed.analysis.def(id).span), "missing lowered flow declaration")
        });
        flow_plan(&analyzed, module, root).map(Some)
    })?
}

/// `root` indexes `module.flows`.
pub fn flow_plan(analyzed: &Analyzed, module: &Module, root: usize) -> Result<FlowPlan, InternalError> {
    with_probes(analyzed, module, root, None).map(|(p, _)| p)
}

/// Pass the sources for an audition lowered with probes.
pub fn with_probes(
    analyzed: &Analyzed,
    module: &Module,
    root: usize,
    sources: Option<&onsa_diag::SourceMap>,
) -> Result<(FlowPlan, Vec<probes::ProbeBody>), InternalError> {
    crate::guard(|| {
        let mut table = vec![];
        let meta = sources.map(|s| (s, module.flows.iter().map(|f| (f.fns.flow, f)).collect::<HashMap<_, _>>()));
        let f = &module.flows[root].fns;
        let state = module.fn_(f.init).ret;
        let mut pending = Pending { ids: HashMap::new(), work: Vec::new() };
        pending.add(state, f.flow, None);
        let bounds = onsa_core::bounds::state_bounds(module);
        let mut bodies = Vec::new();
        let mut sources = HashMap::new();
        let mut positions = HashMap::new();
        let mut shapes = HashMap::new();
        let mut initialized = HashMap::new();
        while let Some(&(ty, id, replica)) = pending.work.get(bodies.len()) {
            let a = &analyzed.analysis;
            let info = a.plan(id).expect("lowered flow");
            let types = StateTypes { a, module: a.def(id.flow).module };
            let (src, ast) = sources.entry(types.module).or_insert_with(|| {
                let m = a
                    .ast(&analyzed.pkg, types.module)
                    .unwrap_or_else(|| onsa_diag::internal::bug(Some(a.def(id.flow).span), "missing flow source"));
                (Source::new(m), &m.parsed.ast)
            });
            let sites = positions.entry(id).or_insert_with(|| Sites::new(src, a, info));
            let (flow, inputs, counter) = match replica {
                Some(_) => (None, vec![], Counter::None),
                None => {
                    let inputs = info.inputs.iter().map(|&l| info.own_stage(l).expect("input stage").into()).collect();
                    (Some(declaration(a, id.flow)), inputs, info.counter())
                }
            };
            let mut rows = vec![];
            let mut head = None;
            let (_, placed) = module.layouts().state_fields(module, ty);
            // Walk only planned fields: probes may follow them (D-18).
            for (i, field) in replica.unwrap_or(&info.fields).iter().enumerate() {
                let slot = &placed[i];
                let p = &slot.layout;
                let of = field.of;
                let mut name = None;
                let mut ready = None;
                let kind = match of {
                    FieldOf::SampleRate | FieldOf::Latency | FieldOf::Poisoned | FieldOf::Initialized => continue,
                    FieldOf::Tick => Kind::Tick,
                    FieldOf::TickHi => Kind::TickHi,
                    FieldOf::Input(l) => {
                        Kind::Input(info.own_stage(l).expect("stored local").into(), info.starts_default(of))
                    }
                    FieldOf::Let(l) => {
                        Kind::Let(info.own_stage(l).expect("stored local").into(), info.starts_default(of))
                    }
                    FieldOf::Hoist(h) => Kind::Hoist(info.hoist(h).stage.into(), info.starts_default(of)),
                    FieldOf::Node(n, Part::Own | Part::Buf) => {
                        head = Some(rows.len());
                        let node = info.node(n);
                        if let PlanKind::Instance { callee, .. } = node.kind
                            && info.part_at(ast, node.expr, ClockStage::Init)
                        {
                            let offset = initialized.entry(slot.ty).or_insert_with(|| {
                                let child = a.plan(callee).expect("lowered flow");
                                let i = child.field_at(FieldOf::Initialized).expect("initialized field");
                                module.layouts().state_fields(module, slot.ty).1[i as usize].layout.offset
                            });
                            ready = Some(p.offset + *offset);
                        }
                        let mut delay = || {
                            let (field, ty) = types.delay(info, node);
                            name = Some(field);
                            ty
                        };
                        let item = match &node.kind {
                            PlanKind::Prev { .. } => Head::Prev,
                            PlanKind::Delay { .. } => Head::Delay(delay()),
                            PlanKind::Vdelay { .. } => Head::Vdelay(delay()),
                            PlanKind::Instance { callee, .. } => Head::Child(pending.add(slot.ty, *callee, None)),
                            PlanKind::Par { fields, count, state, .. } => {
                                let TyKind::Array(elem, _) = *module.tys.kind(slot.ty) else { unreachable!() };
                                let body = pending.add(elem, id, Some(fields));
                                Head::Par { body, count: *count, state: *state }
                            }
                        };
                        Kind::Node(item, chain(node))
                    }
                    FieldOf::Node(_, part) => Kind::Piece(head.expect("part after head"), part),
                };
                let shape = kind
                    .child()
                    .is_none()
                    .then(|| shapes.entry(slot.ty).or_insert_with(|| definition(a, module, slot.ty)).clone());
                let mut row = Row {
                    name: name.unwrap_or_else(|| field.name.clone()),
                    key: None,
                    path: vec![],
                    text: None,
                    shape,
                    kind,
                    ty: types.field(info, Some(of), Some(p)),
                    bulk: p.bulk,
                    offset: p.offset,
                    size: p.size,
                    bulk_offset: p.peer.map(|b| b.0),
                    ready,
                    below: bounds.get(&slot.slot).copied(),
                };
                sites.set(info, of, &mut row);
                rows.push(row);
            }
            if let Some((s, flows)) = &meta {
                let signals = if replica.is_some() {
                    vec![]
                } else {
                    probes::signals(s, module, &types, flows[&id], &placed, ast)
                };
                table.push(probes::ProbeBody::new(signals, &rows));
            }
            let tokens = src.tokens(&mut rows);
            let fast = size_align(module, ty).0;
            let bulk = bulk_size_align(module, ty).0;
            let inner_lets = info.has_inner_lets();
            bodies.push(Body { flow, inputs, counter, fast, bulk, tokens, rows, has_counts: false, inner_lets });
        }
        // Propagate counts to all parents, including shared bodies and replicas.
        let mut parents = vec![vec![]; bodies.len()];
        let mut counted = vec![];
        for (i, b) in bodies.iter().enumerate() {
            if b.counter == Counter::Tick || b.rows.iter().any(|r| matches!(r.kind, Kind::Piece(_, Part::Count(_)))) {
                counted.push(i);
            }
            for (k, _) in b.rows.iter().filter_map(|r| r.kind.child()).filter(|&(_, n)| n > 0) {
                parents[k].push(i);
            }
        }
        while let Some(i) = counted.pop() {
            if !bodies[i].has_counts {
                bodies[i].has_counts = true;
                counted.extend(&parents[i]);
            }
        }
        (FlowPlan { id: plan_id(&bodies), bodies }, table)
    })
}

// Hash the plan in field order by name, referring to heads by name too.
// DefaultHasher::new uses fixed keys, independent of the analysis tables.
fn plan_id(bodies: &[Body]) -> String {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let mut hash = DefaultHasher::new();
    for Body { flow, inputs, counter, fast, bulk, tokens, rows, .. } in bodies {
        let mut fields: Vec<_> = rows
            .iter()
            .map(|r| {
                let Row { name, kind, key, path, text, shape, ty, bulk, offset, size, bulk_offset, ready, below } = r;
                let head = match kind {
                    Kind::Piece(i, p) => (None, Some((&rows[*i].name, p))),
                    _ => (Some(kind), None),
                };
                (name, head, key, path, text, shape, ty, bulk, offset, size, bulk_offset, ready, below)
            })
            .collect();
        fields.sort_unstable_by_key(|f| f.0);
        let body = (flow, inputs, counter, fast, bulk, tokens, fields);
        serde_json::to_vec(&body).expect("plan serializes").hash(&mut hash);
    }
    format!("{:016x}", hash.finish())
}

/// Number state types on first use, without expanding the call tree.
struct Pending<'a> {
    ids: HashMap<CTy, usize>,
    work: Vec<(CTy, FlowId, Option<&'a [Field]>)>,
}

impl<'a> Pending<'a> {
    fn add(&mut self, ty: CTy, flow: FlowId, replica: Option<&'a [Field]>) -> usize {
        *self.ids.entry(ty).or_insert_with(|| {
            self.work.push((ty, flow, replica));
            self.work.len() - 1
        })
    }
}

// qualified_name alone cannot distinguish dsp.smooth in the user package
// from the declaration in std. Use the same root for every body in the plan.
fn declaration(a: &onsa_sema::Analysis, id: onsa_sema::DefId) -> String {
    let m = a.def(id).module;
    let name = a.qualified_name(id);
    if a.modules.is_own(m) { name } else { format!("{}.{name}", a.modules.names[a.modules.pkg_of(m)]) }
}

struct TypeQueue {
    ids: HashMap<CTy, usize>,
    order: Vec<CTy>,
}

impl TypeQueue {
    fn new(root: CTy) -> Self {
        Self { ids: HashMap::from([(root, 0)]), order: vec![root] }
    }

    fn index(&mut self, ty: CTy) -> usize {
        *self.ids.entry(ty).or_insert_with(|| {
            self.order.push(ty);
            self.order.len() - 1
        })
    }
}

// Number types locally, in first-use order starting at the value. A shared
// subtree (e.g. a pair of pairs) is described once, regardless of its size.
fn definition(a: &onsa_sema::Analysis, m: &Module, root: CTy) -> String {
    use onsa_core::{GenericArg, TypeDefKind};
    use std::fmt::Write;
    let mut queue = TypeQueue::new(root);
    let mut out = String::new();
    let mut i = 0;
    while let Some(&ty) = queue.order.get(i) {
        i += 1;
        let mut index = |t| queue.index(t);
        match m.tys.kind(ty) {
            TyKind::Array(t, n) => write!(out, "[{n};{}]", index(*t)).unwrap(),
            TyKind::Tuple(ts) => write!(out, "tuple{:?}", ts.iter().copied().map(index).collect::<Vec<_>>()).unwrap(),
            TyKind::Struct(id) | TyKind::Enum(id) => {
                let def = m.ty(*id);
                let name = declaration(a, m.type_decls[id]);
                write!(out, "{name:?}[").unwrap();
                for arg in m.type_args.get(id).into_iter().flatten() {
                    match arg {
                        GenericArg::Ty(t) => write!(out, "t{},", index(*t)),
                        GenericArg::Const(n) => write!(out, "c{n},"),
                    }
                    .unwrap();
                }
                out.push(']');
                match &def.kind {
                    TypeDefKind::Struct { fields } | TypeDefKind::Event { inputs: fields } => {
                        out.push(if matches!(def.kind, TypeDefKind::Struct { .. }) { 's' } else { 'u' });
                        for (name, t) in fields {
                            write!(out, "{name:?}:{};", index(*t)).unwrap();
                        }
                    }
                    TypeDefKind::Enum { variants } => {
                        out.push('e');
                        for (name, ts) in variants {
                            write!(out, "{name:?}{:?}", ts.iter().copied().map(&mut index).collect::<Vec<_>>())
                                .unwrap();
                        }
                    }
                    TypeDefKind::Opaque => out.push('o'),
                }
            }
            k @ (TyKind::Int(_) | TyKind::Float(_) | TyKind::Char | TyKind::Bool | TyKind::Unit) => {
                write!(out, "{k:?}").unwrap()
            }
            _ => unreachable!("non-value flow field"),
        }
        out.push('|');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slow_ticks_in_branch() {
        let src = include_str!("../../../tests/spec/flow_branch/slow_ticks_in_branch_values.onsa");
        let mut loaded = crate::Loaded::from_input(crate::PackageInput::single_file("m.onsa", src)).unwrap();
        plan_loaded(&mut loaded, "quarter_in_a_branch").unwrap().unwrap().check_indices().unwrap();
    }

    #[test]
    fn id_ignores_row_order() {
        let src = "flow f(x: F32 at sample) -> F32 at sample { prev~(x) + delay~(x, 3) }";
        let mut loaded = crate::Loaded::from_input(crate::PackageInput::single_file("m.onsa", src)).unwrap();
        let a = crate::analyze_loaded(&mut loaded).unwrap();
        let m = crate::audition(&loaded, &a, "f", crate::AuditionForm::Wasm).unwrap().module;
        let mut p = flow_plan(&a, &m, m.exports.flows[0].1).unwrap();
        let rows = &mut p.bodies[0].rows;
        rows.rotate_left(1);
        let Kind::Piece(head, Part::W) = &mut rows[1].kind else { panic!() };
        *head = 0;
        assert_eq!(p.id, plan_id(&p.bodies));
    }
}
