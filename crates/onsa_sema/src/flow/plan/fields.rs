//! The fields of the state of a flow (S-05, S-06, §12.4): of its `State`
//! ([`FlowInfo::fields`]) and of the replica of each `par` with state
//! ([`PlanKind::Par`]), in their order and with their names. The lowering
//! gives them their Core types and reads their places by what they hold
//! ([`FlowInfo::field_at`]); it does not name, order or choose them.

use super::*;
use crate::flow_names::FixedField;

/// A field of a node (S-06).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Part {
    /// The node's own: the value of `prev~`, the state of an instance, the
    /// replicas of a `par`.
    Own,
    /// The `init` of a delay whose `init` is an `Init`-rate expression
    /// ([`InitArg::Init`]): `reset` reads it.
    Init,
    /// The ring of `delay~` / `vdelay~`.
    Buf,
    /// The write index of the ring.
    W,
    /// The integer and fractional parts of a distance kept across ticks.
    K,
    F,
    /// The ring that gathers the port `port` at the boundary `bound` of
    /// the chain of an instance ([`NodeShape::bounds`], §11.9, S-1208).
    Gather {
        bound: u32,
        port: Port,
    },
    /// The array that deals the output at the boundary of the chain.
    Deal(u32),
    /// Of the guard of the chain (`.when~`, §11.10, S-1209, S-1220): the
    /// condition it read at its last tick of W, the count of the ticks it
    /// ran, and its held output.
    On(u32),
    Count(u32),
    Held(u32),
    /// Of a delay with a `.when~` in its chain: it ran at this tick, so it
    /// stores (§11.4, §11.10, S-1220).
    Ran,
    /// Of a delay with a late reset ([`PlanNode::late`], §11.3, S-1250): between its
    /// place and its store; the late reset at this place of its chain waits for that store.
    Open,
    Back(u32),
}

impl PlanBound {
    /// The rings then the array of this boundary (§11.9).
    pub(super) fn parts(&self, bound: u32) -> impl Iterator<Item = Part> + '_ {
        let rings = self.gathers.iter().map(move |&(port, _)| Part::Gather { bound, port });
        rings.chain(self.deals.then_some(Part::Deal(bound)))
    }
}

/// What a field of the state holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FieldOf {
    SampleRate,
    /// The counter of the phase (§11.9, §12.4, S-1179).
    Tick,
    /// The upper word of the time (§11.4, §12.4, S-1211, [`FlowInfo::wide`]).
    TickHi,
    Input(LocalId),
    Let(LocalId),
    Node(NodeId, Part),
    Hoist(HoistId),
    Latency,
    Poisoned,
    Initialized,
}

impl FieldOf {
    pub fn fixed(self) -> Option<FixedField> {
        match self {
            Self::SampleRate => Some(FixedField::SampleRate),
            Self::Tick => Some(FixedField::Tick),
            Self::TickHi => Some(FixedField::TickHi),
            Self::Latency => Some(FixedField::Latency),
            Self::Poisoned => Some(FixedField::Poisoned),
            Self::Initialized => Some(FixedField::Initialized),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(test, derive(PartialEq))]
pub struct Field {
    pub name: String,
    pub of: FieldOf,
    /// An aggregate placed by its enclosing `@mem(bulk)` let (§12.4).
    pub bulk: bool,
}

/// The stored type, before lowering or formatting (§11.6, §12.4).
pub enum FieldTy<'a> {
    F32,
    U32,
    Bool,
    Value(TyId),
    /// The node and part determine the length.
    Array(&'a PlanNode, Part, TyId),
    State(FlowId),
    Replicas(&'a str, &'a [Field], u32),
}

impl FlowInfo {
    /// The type of a planned field (S-05, S-06). An error means an inconsistent plan.
    pub fn field_ty(&self, a: &Analysis, of: FieldOf) -> Result<FieldTy<'_>, String> {
        use FieldTy::*;
        Ok(match of {
            FieldOf::SampleRate => F32,
            FieldOf::Tick | FieldOf::TickHi | FieldOf::Latency => U32,
            FieldOf::Poisoned | FieldOf::Initialized => Bool,
            FieldOf::Input(l) | FieldOf::Let(l) => Value(self.body.locals[l.0 as usize].ty),
            FieldOf::Hoist(h) => {
                let ty = self.body.expr_types.get(&self.hoist(h).expr).ok_or("a hoisted field of no type")?;
                Value(*ty)
            }
            FieldOf::Node(id, part) => {
                let n = self.node(id);
                match (&n.kind, part) {
                    (_, Part::On(_) | Part::Ran | Part::Open | Part::Back(_)) => Bool,
                    (_, Part::Count(_)) => U32,
                    (PlanKind::Vdelay { ty, .. }, Part::F)
                    | (PlanKind::Prev { ty, .. }, Part::Own | Part::Init | Part::Held(_))
                    | (PlanKind::Delay { ty, .. } | PlanKind::Vdelay { ty, .. }, Part::Init | Part::Held(_)) => {
                        Value(*ty)
                    }
                    (PlanKind::Delay { ty, .. } | PlanKind::Vdelay { ty, .. }, Part::Buf) => Array(n, part, *ty),
                    (PlanKind::Vdelay { .. }, Part::K)
                    | (PlanKind::Delay { .. } | PlanKind::Vdelay { .. }, Part::W) => U32,
                    (PlanKind::Instance { callee, .. }, Part::Own) => State(*callee),
                    (PlanKind::Instance { callee, .. }, Part::Held(_)) => {
                        Value(a.def(callee.flow).as_flow().ok_or("a held output of no flow")?.out)
                    }
                    // Gather an input or condition, deal the output (§11.9, §11.10).
                    (PlanKind::Instance { callee, .. }, Part::Gather { .. } | Part::Deal(_)) => {
                        let flow = a.def(callee.flow).as_flow();
                        let ty = match part {
                            Part::Gather { port: Port::Input(i), .. } => {
                                flow.and_then(|f| f.inputs.get(i as usize)).map(|i| i.ty)
                            }
                            Part::Gather { port: Port::Cond(_), .. } => a.types.find(&Ty::Bool),
                            _ => flow.map(|f| f.out),
                        };
                        let ty = ty.ok_or_else(|| format!("a ring or an array {part:?} of no port"))?;
                        Array(n, part, ty)
                    }
                    (PlanKind::Par { fields, count, .. }, Part::Own) => Replicas(&n.path, fields, *count),
                    _ => return Err(format!("no field {part:?} of the node {}", n.path)),
                }
            }
        })
    }

    /// The fields of the struct that holds the nodes of `owner`: the
    /// `State` of the flow, or the replica of a `par`.
    pub fn fields_of(&self, owner: Owner) -> &[Field] {
        match self.replica(owner) {
            None => &self.fields,
            Some(p) => match &self.node(p).kind {
                PlanKind::Par { fields, .. } => fields,
                _ => &[],
            },
        }
    }

    /// The place of the field that holds `of` in the struct that holds it
    /// (that of its node, or the `State`); `None` when the state does not
    /// keep it. Of the table the fields are made with: no search (R-498).
    pub fn field_at(&self, of: FieldOf) -> Option<u32> {
        self.places.get(&of).copied()
    }

    /// The name of the field that holds `of`, in the struct that holds it;
    /// `None` when the state does not keep it.
    pub fn field(&self, of: FieldOf) -> Option<&str> {
        let fields = match of {
            FieldOf::Node(id, _) => self.fields_of(self.node(id).owner),
            FieldOf::Let(v) => self.fields_of(Owner::Let(*self.let_of_local().get(&v)? as u32)),
            FieldOf::Hoist(h) if matches!(self.hoist(h).owner, Owner::Par(_)) => self.fields_of(self.hoist(h).owner),
            _ => &self.fields,
        };
        Some(fields.get(self.field_at(of)? as usize)?.name.as_str())
    }
}

/// The fields of the state of `info` (S-05, §12.4): `_sample_rate` when it
/// is kept, `_tick` when the flow counts the time (S-1179) and `_tick_hi`
/// when it takes the upper word of the time (S-1211), the kept inputs in their order, then for each `let` in its
/// order its kept locals and the fields of its nodes, the fields of the
/// nodes of the output, the hoisted fields of the `let`s and the output in
/// their order, the declared latency if any, `_poisoned` and `_initialized`; and the fields of the
/// replica of each `par`: of its `children`, then those hoisted in its
/// body (S-1140). The names are of [`names`] and [`FixedField`].
pub(super) fn build(a: &mut Analysis, key: FlowId, latency: bool, check: Option<&Package>) {
    let info = a.plan(key).expect("flow being closed");
    let n = info.nodes.len();
    let mut s = Structs { info, at: vec![None; n], pars: vec![Vec::new(); n] };
    let p = s.info;
    let mut top = Vec::new();
    let field = |of: FieldOf, name: &str| Field { name: name.to_string(), of, bulk: false };
    let fixed = |of: FieldOf| field(of, of.fixed().unwrap().name());
    let input = |v| field(FieldOf::Input(v), p.signal_path(v));
    if p.stored(Kept::SampleRate) {
        top.push(fixed(FieldOf::SampleRate));
    }
    if p.counts_time() {
        top.push(fixed(FieldOf::Tick));
    }
    if p.wide() {
        top.push(fixed(FieldOf::TickHi));
    }
    top.extend(p.inputs.iter().filter(|&&v| p.stored(Kept::Local(v))).map(|&v| input(v)));
    for (k, _) in p.direct_lets() {
        s.contents(Owner::Let(k as u32), &mut top);
    }
    s.contents(Owner::Output, &mut top);
    let hoists = p.hoists.iter().enumerate().filter(|(_, x)| !matches!(x.owner, Owner::Par(_)));
    top.extend(hoists.map(|(h, x)| field(FieldOf::Hoist(HoistId(h as u32)), &x.path)));
    if latency {
        top.push(fixed(FieldOf::Latency));
    }
    top.push(fixed(FieldOf::Poisoned));
    top.push(fixed(FieldOf::Initialized));
    let (at, mut pars) = (s.at, s.pars);
    let mut diag = None;
    if info.all_lets().iter().any(|l| l.mem.is_some()) {
        let fields = top.iter_mut().chain(pars.iter_mut().flatten());
        let module = check.map(|pkg| crate::module_of_def(pkg, a, key.flow).expect("flow module"));
        diag = bulk(a, info, fields, module);
    }
    let mut places = HashMap::default();
    for fs in pars.iter().chain([&top]) {
        unique(info, fs);
        // What a field holds is one in all the structs: a node's fields are its.
        for (k, f) in fs.iter().enumerate() {
            let before = places.insert(f.of, k as u32);
            debug_assert!(before.is_none(), "two fields hold {:?}", f.of);
        }
    }
    a.diagnostics.extend(diag);
    let info = a.flows.plan_mut(key).expect("flow being closed");
    info.places = places;
    for (node, (at, fs)) in info.nodes.iter_mut().zip(at.into_iter().zip(pars)) {
        node.field = at;
        if let PlanKind::Par { fields, .. } = &mut node.kind {
            *fields = fs;
        }
    }
    info.fields = top;
    let mut pars = HashSet::default();
    defaulting(info, &info.fields, &mut pars);
    info.default_pars = pars;
}

/// §12.4. Walk the fields of every replica too, each under the outer let.
/// Only the declaration checks the attribute, after all its fields are marked.
fn bulk<'f>(
    a: &Analysis,
    info: &FlowInfo,
    fields: impl Iterator<Item = &'f mut Field>,
    module: Option<&Module>,
) -> Option<Diagnostic> {
    let owners = info.node_owners();
    let locals = info.let_of_local();
    let mut kept = vec![KeptFields::default(); info.all_lets().len()];
    for (k, l) in info.all_lets().iter().enumerate() {
        kept[k].marked = l.mem.is_some() || l.parent.is_some_and(|p| kept[p].marked);
    }
    for f in fields {
        let k = match f.of {
            FieldOf::Let(v) => locals[&v],
            FieldOf::Node(id, _) => owners[id.0 as usize],
            FieldOf::Hoist(h) => match info.hoist(h).owner {
                Owner::Let(k) => k as usize,
                Owner::Par(id) => owners[id.0 as usize],
                Owner::Output => continue,
            },
            _ => continue,
        };
        if kept.get(k).is_none_or(|f| !f.marked) {
            continue;
        }
        let kept = &mut kept[k];
        if matches!(f.of, FieldOf::Hoist(_)) {
            kept.hoist = true;
            continue;
        }
        f.bulk = match info.field_ty(a, f.of) {
            Ok(FieldTy::Array(..)) => true,
            Ok(FieldTy::Value(t)) => matches!(a.types.get(t), Ty::Array(..) | Ty::Tuple(..) | Ty::Named(..)),
            Ok(FieldTy::State(_)) => {
                kept.child = true;
                continue;
            }
            Ok(FieldTy::Replicas(..)) => continue,
            Ok(_) => false,
            Err(e) => onsa_diag::internal::bug(Some(info.let_at(k).span), e),
        };
        kept.moved |= f.bulk;
        kept.scalar |= !f.bulk;
    }
    let module = module?;
    // Parents precede their children. Collect the reasons too, for E0818.
    for (k, l) in info.all_lets().iter().enumerate().rev() {
        if let Some(p) = l.parent {
            kept[p].moved |= kept[k].moved;
            kept[p].child |= kept[k].child;
            kept[p].scalar |= kept[k].scalar;
            kept[p].hoist |= kept[k].hoist;
        }
    }
    for (l, kept) in info.all_lets().iter().zip(kept) {
        let Some(stmt) = l.mem else { continue };
        let StmtKind::Let { attrs, .. } = &module.parsed.ast.stmt(stmt).kind else { unreachable!() };
        let attr = &attrs[0];
        if let Some(mut d) = MemSite::FlowLet.error(attr, &module.text) {
            if !kept.moved {
                d.fixes.clear();
            }
            return Some(d);
        }
        if kept.moved {
            continue;
        }
        let note = if kept.scalar {
            "the only values this binding keeps outside child states and hoists are scalars"
        } else if kept.child {
            "a child flow places its own state"
        } else if kept.hoist {
            "hoisted expressions stay in fast memory"
        } else if l.stage == Clock::Const {
            "this value is constant and has no state field"
        } else {
            "this value is only read at its own stage"
        };
        let msg = "this `let` has no state field to place in bulk memory (§12.4)";
        let d = Diagnostic::new(Stage::Flow, Code::E0818, attr.span, msg);
        return Some(d.with_found(attr.span.text_in(&module.text)).with_note(l.span, note));
    }
    None
}

#[derive(Clone, Default)]
struct KeptFields {
    marked: bool,
    moved: bool,
    scalar: bool,
    child: bool,
    hoist: bool,
}

/// Whether one of `fields` starts at `T.default()` ([`FlowInfo::starts_default`]),
/// in a replica too, with the `par`s among them whose replica has one put
/// in `pars` ([`FlowInfo::starts_default_in`]). The field of a `par` is in
/// one struct, so the walk from the `State` is linear in the fields.
fn defaulting(info: &FlowInfo, fields: &[Field], pars: &mut HashSet<NodeId>) -> bool {
    let mut any = false;
    for f in fields {
        let inner = match f.of {
            FieldOf::Node(id, Part::Own) => match &info.node(id).kind {
                PlanKind::Par { fields, .. } => defaulting(info, fields, pars).then_some(id),
                _ => None,
            },
            _ => None,
        };
        pars.extend(inner);
        any |= info.starts_default(f.of) || inner.is_some();
    }
    any
}

/// Two fields of one struct of the state never have one name: the names
/// the processor makes are of a form no user writes, and the user's names
/// are apart (§11.6, S-1138). An internal error at the later of the two.
fn unique(info: &FlowInfo, fields: &[Field]) {
    let span = |of: FieldOf| match of {
        FieldOf::Node(id, _) => Some(info.node(id).span),
        FieldOf::Input(l) | FieldOf::Let(l) => Some(info.body.locals[l.0 as usize].span),
        FieldOf::Hoist(h) => Some(info.hoist(h).span),
        FieldOf::SampleRate
        | FieldOf::Tick
        | FieldOf::TickHi
        | FieldOf::Latency
        | FieldOf::Poisoned
        | FieldOf::Initialized => None,
    };
    let mut seen: HashMap<&str, FieldOf> = HashMap::default();
    for f in fields {
        if let Some(first) = seen.insert(&f.name, f.of) {
            let at = span(f.of).or_else(|| span(first));
            onsa_diag::internal::bug(at, format!("two fields `{}` in a struct of the state of a flow", f.name));
        }
    }
}

/// The structs of the state while they are made: the place of the first
/// field of each node, and the fields of each `par`.
struct Structs<'a> {
    info: &'a FlowInfo,
    at: Vec<Option<u32>>,
    pars: Vec<Vec<Field>>,
}

impl Structs<'_> {
    /// §12.4: the node named by the binding, its nested bindings, then
    /// its anonymous nodes. This order is independent of phase work.
    fn contents(&mut self, owner: Owner, out: &mut Vec<Field>) {
        let info = self.info;
        if let Owner::Let(k) = owner {
            let l = info.let_at(k as usize);
            if l.state {
                // SPEC-GAP(S-1637): even a stateless par keeps its inner values per replica.
                for &v in &l.locals {
                    if info.position(l.init).is_some() && !info.stored(Kept::Local(v)) {
                        continue;
                    }
                    let name = info.relative(owner, info.signal_path(v)).to_owned();
                    out.push(Field { name, of: FieldOf::Let(v), bulk: false });
                }
            }
        }
        // A whole call precedes every node of its arguments.
        let mut nodes = info.roots(owner);
        if let [first, rest @ ..] = nodes
            && info.node(*first).whole
        {
            self.node(*first, out);
            nodes = rest;
        }
        for &k in info.child_lets(owner) {
            self.contents(Owner::Let(k), out);
        }
        for &id in nodes {
            self.node(id, out);
        }
    }

    /// The fields of the node `id` (S-06) after `out`, of the struct that
    /// holds it: `n` of `prev~` and of an instance, `n.buf` and `n.w` of
    /// `delay~` / `vdelay~` (plus `n.k` and `n.f` if kept), then `n.init` of a delay whose `init` is an
    /// `Init`-rate expression; after `n` of an instance the rings and the
    /// array of each boundary of its chain; of either, those its guards
    /// read, of a delay with a guard `n._ran`, its flags (S-1250); `n` of a `par` whose replicas have fields
    /// (of its nodes, then its hoisted ones by their names), and none of
    /// one with no state.
    fn node(&mut self, id: NodeId, out: &mut Vec<Field>) {
        let info = self.info;
        // S-1594. Fields for values read only by an omitted part remain in the state.
        if info.gone(id) {
            return;
        }
        let n = info.node(id);
        if matches!(n.kind, PlanKind::Par { .. }) {
            let mut inner = Vec::new();
            self.contents(Owner::Par(id), &mut inner);
            let hoists = info.hoists.iter().enumerate().filter(|(_, x)| x.owner == Owner::Par(id));
            let hoist = |(h, x): (usize, &Hoist)| Field {
                name: info.relative(x.owner, &x.path).to_owned(),
                of: FieldOf::Hoist(HoistId(h as u32)),
                bulk: false,
            };
            inner.extend(hoists.map(hoist));
            // S-1593. Omit the `par` field for empty replicas but keep its original name if only hoists remain.
            if inner.is_empty() {
                return;
            }
            self.pars[id.0 as usize] = inner;
        }
        self.at[id.0 as usize] = Some(out.len() as u32);
        let own = n.field_name(info);
        n.parts(|part, outermost| {
            out.push(Field { name: names::part(own, part, outermost), of: FieldOf::Node(id, part), bulk: false })
        });
    }
}

impl PlanNode {
    /// The same parts occupy names (§11.6) and receive fields (§12.4).
    pub(super) fn parts(&self, mut emit: impl FnMut(Part, Option<u32>)) {
        let n = self;
        // Of a guard, the name of its held output reads which is the outermost.
        let read = guard_parts(n);
        let outermost = read.iter().copied().filter_map(|p| if let Part::Held(g) = p { Some(g) } else { None }).max();
        let mut push = |part| emit(part, outermost);
        // §11.6 (S-1208, S-1220): after its state, by the modifiers of its chain inner
        // first, the rings then the array of a boundary, of a guard what its table reads.
        let mut parts = Vec::new();
        for (b, at) in (0u32..).zip(&n.bounds) {
            parts.extend(at.parts(b).map(|part| (at.at, part)));
        }
        for (g, at) in (0u32..).zip(&n.guards) {
            let of = [Part::On(g), Part::Count(g), Part::Held(g)];
            parts.extend(of.into_iter().filter(|p| read.contains(p)).map(|p| (at.at, p)));
        }
        parts.sort_by_key(|p| p.0);
        let chain = parts.into_iter().map(|p| p.1);
        let init = match &n.kind {
            PlanKind::Prev { init, .. } => {
                push(Part::Own);
                Some(init)
            }
            PlanKind::Delay { init, .. } | PlanKind::Vdelay { init, .. } => {
                push(Part::Buf);
                push(Part::W);
                if let PlanKind::Vdelay { split: VdelaySplit::Keep(_), .. } = n.kind {
                    push(Part::K);
                    push(Part::F);
                }
                Some(init)
            }
            PlanKind::Instance { .. } | PlanKind::Par { .. } => {
                push(Part::Own);
                None
            }
        };
        if let Some(InitArg::Init(_)) = init {
            push(Part::Init);
        }
        chain.for_each(&mut push);
        // The store of a delay is of the ticks it ran (§11.10).
        if n.runs_guarded() {
            push(Part::Ran);
        }
        n.late_flags().into_iter().for_each(&mut push);
    }
}

/// The fields of the guards of the chain of `n` its table reads (§11.10,
/// S-1220): [`Part::On`] of a guard read where its condition is not, its
/// [`Part::Count`] of one that counts, its [`Part::Held`] of one that holds.
fn guard_parts(n: &PlanNode) -> Vec<Part> {
    let mut read = Vec::new();
    for e in &n.entries {
        Op::walk(&e.ops, &mut |op| match *op {
            Op::When { guard, cond, due, advance, .. } => {
                read.extend((cond == CondRead::Kept).then_some(Part::On(guard)));
                read.extend((advance || due.is_some()).then_some(Part::Count(guard)));
            }
            Op::Hold { guard, .. } => read.push(Part::Held(guard)),
            _ => {}
        });
    }
    read
}

#[cfg(test)]
mod tests;
