//! A selected flow's state after placement (§12.4, tools §2).
mod sites;
use crate::interface::StateTypes;
use crate::{Analyzed, InternalError};
use onsa_core::{CTy, Module, TyKind, size_align, target::bulk_size_align};
use onsa_sema::clock::Ratio;
use onsa_sema::flow::{Counter, Field, FieldOf, Part};
use onsa_sema::flow_names::Modifier;
use onsa_sema::{ClockStage, FlowId, PlanKind, PlanNode};
use serde::{Deserialize, Serialize};
pub use sites::{Callee, Key, Step};
use sites::{Sites, Source};
use std::collections::HashMap;

#[derive(Debug, Serialize, Deserialize)]
pub struct FlowPlan {
    /// Body zero is the selected flow. All body references index this array.
    pub bodies: Vec<Body>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Body {
    /// Qualified declaration and input stages. A replica has neither.
    pub flow: Option<String>,
    pub inputs: Vec<Stage>,
    pub counter: Counter,
    /// Widths of one instance in the two regions, including padding.
    pub fast: u32,
    pub bulk: u32,
    /// Code tokens (kind, spelling) shared by all text ranges in this body.
    pub tokens: Vec<(String, String)>,
    pub rows: Vec<Row>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Row {
    pub kind: Kind,
    /// Pieces take their position from their head.
    pub key: Option<Key>,
    pub path: Vec<Step>,
    /// First token and length, in this body.
    pub text: Option<(usize, usize)>,
    /// Canonical type definition of a value. Children and replicas refer to bodies.
    pub shape: Option<String>,
    pub ty: String,
    pub bulk: bool,
    pub offset: u32,
    pub size: u32,
    /// The second region of a split child or replica array.
    pub bulk_offset: Option<u32>,
    /// Exclusive upper bound. The width of the unsigned value is `size`.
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
    Boundary { bound: u32, modifier: Modifier, ratio: Ratio },
    ResetIf,
}

fn chain(node: &PlanNode) -> Vec<Link> {
    let mut links: Vec<_> = node.chain.iter().map(|_| Link::ResetIf).collect();
    for (i, guard) in (0..).zip(&node.guards) {
        links[guard.at as usize] = Link::When(i);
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

/// `root` is the flow index selected in `module.exports.flows` by audition.
pub fn flow_plan(analyzed: &Analyzed, module: &Module, root: usize) -> Result<FlowPlan, InternalError> {
    crate::guard(|| {
        let f = &module.flows[root].fns;
        let state = module.fn_(f.init).ret;
        let mut pending = Pending { ids: HashMap::new(), work: Vec::new() };
        pending.add(state, f.flow, None);
        let bounds = onsa_core::bounds::state_bounds(module);
        let mut bodies = Vec::new();
        let mut sources = HashMap::new();
        let mut positions = HashMap::new();
        let mut shapes = HashMap::new();
        while let Some(&(ty, id, replica)) = pending.work.get(bodies.len()) {
            let a = &analyzed.analysis;
            let info = a.plan(id).expect("lowered flow");
            let types = StateTypes { a, module: a.def(id.flow).module };
            let src = sources.entry(types.module).or_insert_with(|| {
                let m = a
                    .ast(&analyzed.pkg, types.module)
                    .unwrap_or_else(|| onsa_diag::internal::bug(Some(a.def(id.flow).span), "missing flow source"));
                Source::new(m)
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
                        let delay = || node.delay_state_name(|t| types.ty(t));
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
                let shape = match kind {
                    Kind::Node(Head::Child(_) | Head::Par { .. }, _) => None,
                    _ => Some(shapes.entry(slot.ty).or_insert_with(|| definition(a, module, slot.ty)).clone()),
                };
                let mut row = Row {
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
                    below: bounds.get(&slot.slot).copied(),
                };
                sites.set(info, of, &mut row);
                rows.push(row);
            }
            let tokens = src.tokens(&mut rows);
            let fast = size_align(module, ty).0;
            let bulk = bulk_size_align(module, ty).0;
            bodies.push(Body { flow, inputs, counter, fast, bulk, tokens, rows });
        }
        FlowPlan { bodies }
    })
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

// Number types locally, in first-use order starting at the value. A shared
// subtree (e.g. a pair of pairs) is described once, regardless of its size.
fn definition(a: &onsa_sema::Analysis, m: &Module, root: CTy) -> String {
    use onsa_core::{GenericArg, TypeDefKind};
    use std::fmt::Write;
    let mut ids = HashMap::from([(root, 0)]);
    let mut queue = vec![root];
    let mut out = String::new();
    let mut i = 0;
    while let Some(&ty) = queue.get(i) {
        i += 1;
        let mut index = |t| {
            *ids.entry(t).or_insert_with(|| {
                queue.push(t);
                queue.len() - 1
            })
        };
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
