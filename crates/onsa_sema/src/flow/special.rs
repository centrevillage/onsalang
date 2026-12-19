//! A flow plan is identified by its declaration and the stages of its inputs.

use super::*;

/// The plan of a flow. Zero is the declaration as written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FlowId {
    pub flow: DefId,
    at: u32,
}

impl FlowId {
    pub fn decl(flow: DefId) -> Self {
        Self { flow, at: 0 }
    }

    pub fn is_decl(self) -> bool {
        self.at == 0
    }
}

/// A declaration lookup exposes only the typed body, never the plan.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct FlowBody {
    pub body: BodyInfo,
}

impl std::ops::Deref for FlowInfo {
    type Target = FlowBody;

    fn deref(&self) -> &FlowBody {
        &self.decl
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Flows {
    /// Declaration rows alone. A special's id indexes the separate dense table.
    pub(crate) plans: HashMap<FlowId, FlowInfo>,
    specials: Vec<Special>,
}

impl Flows {
    pub fn get(&self, def: &DefId) -> Option<&FlowBody> {
        self.plans.get(&FlowId::decl(*def)).map(|f| f.decl.as_ref())
    }

    pub fn iter(&self) -> impl Iterator<Item = (&DefId, &FlowBody)> {
        self.plans.iter().map(|(id, f)| (&id.flow, f.decl.as_ref()))
    }

    pub fn plans_mut(&mut self) -> impl Iterator<Item = (&FlowId, &mut FlowInfo)> {
        self.plans.iter_mut().chain(self.specials.iter_mut().map(|s| (&s.id, &mut s.info)))
    }
}

impl std::ops::Index<&DefId> for Flows {
    type Output = FlowBody;

    fn index(&self, def: &DefId) -> &FlowBody {
        self.get(def).expect("flow body")
    }
}

impl Analysis {
    pub fn plan(&self, id: FlowId) -> Option<&FlowInfo> {
        if id.is_decl() { self.flows.plans.get(&id) } else { self.flows.special(id).map(|s| &s.info) }
    }
}

// SPEC-GAP(S-1423): each distinct non-declaration plan counts once (§4.5).
pub const INSTANCE_LIMIT: u32 = 65536;

pub fn instance_limit_diagnostic(span: Span, limit: u32) -> Diagnostic {
    let msg = format!("the package makes more than {limit} instances of its items (§4.5)");
    Diagnostic::new(Stage::Build, Code::E0423, span, msg)
}

#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Specialization {
    Off,
    SampleBlock,
    All,
}

const DEFAULT: Specialization = Specialization::Off;
thread_local! { static ENABLED: std::cell::Cell<Specialization> = const { std::cell::Cell::new(DEFAULT) }; }

impl Specialization {
    /// Call inside `onsa_diag::stack::run` because the thread-local setting has no effect from outside it.
    pub fn with<T>(self, run: impl FnOnce() -> T) -> T {
        struct Restore(Specialization);
        impl Drop for Restore {
            fn drop(&mut self) {
                ENABLED.set(self.0);
            }
        }
        let _restore = Restore(ENABLED.replace(self));
        run()
    }
}

fn enabled() -> Specialization {
    ENABLED.get()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
enum ParamStage {
    Init,
    Block,
}

impl ParamStage {
    fn clock(self) -> Clock {
        match self {
            Self::Init => Clock::Init,
            Self::Block => Clock::Block,
        }
    }
}

type Stages = Arc<[Option<ParamStage>]>;

#[derive(Debug, Clone, Serialize, Deserialize)]
struct Special {
    id: FlowId,
    stages: Stages,
    info: FlowInfo,
}

impl Flows {
    pub fn instance_count(&self) -> u32 {
        self.specials.len() as u32
    }

    fn special(&self, id: FlowId) -> Option<&Special> {
        self.specials.get(id.at.checked_sub(1)? as usize).filter(|s| s.id == id)
    }

    pub(super) fn plan_mut(&mut self, id: FlowId) -> Option<&mut FlowInfo> {
        if id.is_decl() {
            return self.plans.get_mut(&id);
        }
        self.specials.get_mut((id.at - 1) as usize).filter(|s| s.id == id).map(|s| &mut s.info)
    }
}

impl Analysis {
    /// Core's qualified name (§11.6).
    pub fn plan_name(&self, id: FlowId, base: &str) -> String {
        let Some(s) = self.flows.special(id) else { return base.into() };
        let code: String = s
            .stages
            .iter()
            .map(|p| match p {
                None => 'x',
                Some(ParamStage::Init) => 'i',
                Some(ParamStage::Block) => 'b',
            })
            .collect();
        format!("{base}.__at_{code}")
    }

    /// The pseudo-type of the state in the interface (§12.4).
    pub fn state_name(&self, id: FlowId, base: &str) -> String {
        let Some(s) = self.flows.special(id) else { return format!("{base}.State") };
        let inputs = &self.def(id.flow).as_flow().expect("flow signature").inputs;
        let parts: Vec<_> = inputs
            .iter()
            .zip(s.stages.iter())
            .filter_map(|(i, p)| Some(format!("{}: {}", i.name, p.as_ref()?.clock().shown(i.span))))
            .collect();
        format!("{base}.State[{}]", parts.join(", "))
    }
}

/// The whole argument and its port as declared, before rebasing and gathering (§11.3, §11.9, S-1286).
fn stage(arg: Option<Clock>, port: Clock) -> Option<ParamStage> {
    let s = match arg? {
        Clock::Const | Clock::Init => ParamStage::Init,
        Clock::Block => ParamStage::Block,
        _ => return None,
    };
    match port {
        Clock::Block if s == ParamStage::Init => Some(s),
        Clock::Tick(k) if k == Ratio(0) || k.slower_than_body() && enabled() == Specialization::All => Some(s),
        _ => None,
    }
}

#[derive(Default)]
pub(super) struct Requests {
    ids: HashMap<(DefId, Stages), FlowId>,
    queue: Vec<(FlowId, Stages)>,
}

impl Requests {
    fn calls(&mut self, a: &Analysis, info: &mut FlowInfo, limit: u32) -> Option<Diagnostic> {
        for n in &mut info.nodes {
            let PlanKind::Instance { callee, .. } = n.kind else { continue };
            if !a.plan(callee).is_some_and(FlowInfo::planned) {
                continue;
            }
            let inputs = &a.def(callee.flow).as_flow().expect("flow signature").inputs;
            let mut stages: Vec<_> = inputs
                .iter()
                .enumerate()
                .map(|(i, p)| stage(info.clocks.stage(n.args[i].expr), p.caller_clock()))
                .collect();
            // A single pass even if the boundary gathers every input.
            for &(port, _) in n.bounds.iter().flat_map(|b| &b.gathers) {
                if let Port::Input(i) = port {
                    stages[i as usize] = None;
                }
            }
            if stages.iter().all(Option::is_none) {
                continue;
            }
            for (r, p) in n.args.iter_mut().zip(stages.iter()) {
                if let Some(s) = p {
                    (r.at, r.stage) = (s.clock(), None);
                }
            }
            let stages: Stages = stages.into();
            let id = *self.ids.entry((callee.flow, stages.clone())).or_insert_with(|| {
                let id = FlowId { flow: callee.flow, at: self.queue.len() as u32 + 1 };
                self.queue.push((id, stages));
                id
            });
            if id.at > limit {
                return Some(self.limit(a, n.span, limit));
            }
            if let PlanKind::Instance { callee, .. } = &mut n.kind {
                *callee = id;
            }
        }
        None
    }

    fn limit(&self, a: &Analysis, span: Span, limit: u32) -> Diagnostic {
        let mut counts = BTreeMap::new();
        for (id, _) in &self.queue {
            *counts.entry(id.flow).or_insert(0) += 1;
        }
        let (top, count) = counts.into_iter().max_by_key(|&(d, n)| (n, std::cmp::Reverse(d))).unwrap();
        let d = a.def(top);
        instance_limit_diagnostic(span, limit)
            .with_rule("pass arguments of the same stages to corresponding inputs across calls")
            .with_note(d.name_span, format!("`{}` has the most sets of input stages: {count}", d.name))
    }
}

impl FlowInfo {
    fn for_plan(&self) -> FlowInfo {
        // Copy only inputs of the body plan and start with empty output tables.
        FlowInfo {
            decl: self.decl.clone(),
            clocks: ClockInfo {
                exprs: self.clocks.exprs.clone(),
                locals: self.clocks.locals.clone(),
                ..Default::default()
            },
            non_rt: self.non_rt.clone(),
            inputs: self.inputs.clone(),
            lets: self.lets.clone(),
            nodes: self.nodes.clone(),
            node_of: self.node_of.clone(),
            modifiers: self.modifiers.clone(),
            roots: self.roots.clone(),
            edges: self.edges.clone(),
            sample_rate_calls: self.sample_rate_calls.clone(),
            sample_tick_calls: self.sample_tick_calls.clone(),
            tilde_matches: self.tilde_matches.clone(),
            store_bindings: self.store_bindings.clone(),
            output: self.output,
            out_stage: self.out_stage,
            derived_port: self.derived_port,
            complete: true,
            ..Default::default()
        }
    }
}

/// Requests start in declaration order. Only the first use appends a key,
/// so nested calls visit each body once per group, without recursion.
fn expand(pkg: &Package, a: &Analysis) -> Result<Flows, Box<Diagnostic>> {
    let mut flows = Flows::default();
    let mut requests = Requests::default();
    let mut roots: Vec<_> = a.flows.plans.keys().copied().collect();
    roots.sort();
    let mut roots = roots.into_iter();
    loop {
        let (id, stages) = if let Some(id) = roots.next() {
            (id, Arc::from([]))
        } else if let Some(next) = requests.queue.get(flows.specials.len()) {
            next.clone()
        } else {
            break;
        };
        let d = a.plan(FlowId::decl(id.flow)).expect("declared plan");
        if id.is_decl() && (!d.complete || !d.nodes.iter().any(|n| matches!(n.kind, PlanKind::Instance { .. }))) {
            flows.plans.insert(id, d.clone());
            continue;
        }
        let mut info = d.for_plan();
        for (&l, p) in info.inputs.iter().zip(stages.iter()) {
            if let Some(s) = p {
                info.clocks.local_stages.insert(l, s.clock());
            }
        }
        let module = crate::module_of_def(pkg, a, id.flow).expect("flow module");
        if let Some(diag) = build(a, id.flow, module, &mut info, None, Some(&mut requests)) {
            if diag.code == Code::E0423 {
                return Err(Box::new(diag));
            }
            onsa_diag::internal::bug(Some(diag.span), format!("diagnostic replanning a flow: {diag:?}"));
        }
        if id.is_decl() {
            flows.plans.insert(id, info);
        } else {
            flows.specials.push(Special { id, stages, info });
        }
    }
    Ok(flows)
}

pub(crate) fn walk_entries(pkg: &Package, a: &mut Analysis) {
    let expanded = (enabled() != Specialization::Off).then(|| expand(pkg, a));
    // SPEC-GAP(S-1424): check the complete declaration paths, including
    // ticks that disappear several calls below the offending boundary.
    plan::entries::walk(pkg, a, true);
    let flows = match expanded {
        Some(Ok(f)) if !f.specials.is_empty() => f,
        Some(Err(d)) => return a.diagnostics.push(*d),
        _ => return,
    };
    if a.flows.plans.values().any(|f| f.unticked) {
        return;
    }
    a.flows = flows;
    let before = a.diagnostics.len();
    plan::entries::walk(pkg, a, false);
    if let Some(d) = a.diagnostics.get(before) {
        onsa_diag::internal::bug(Some(d.span), format!("diagnostic closing a flow plan: {d:?}"));
    }
}

/// Arguments of a call in a partial walk, even if it has no node.
pub(super) type Missing = HashMap<ExprId, Vec<ArgRead>>;
type PartialWalk = (HashMap<ExprId, Option<ExprId>>, Missing);

/// Indexes of the recorded body, shared by the stage and marking passes.
pub(super) struct Inputs {
    pub nodes: HashMap<ExprId, Option<ExprId>>,
    pub sample_rate: HashSet<ExprId>,
    pub sample_tick: HashSet<ExprId>,
    pub let_of_local: HashMap<LocalId, usize>,
}

/// Plan the body from its fixed clocks. No call to the clock walk here.
pub(super) fn build(
    a: &Analysis,
    id: DefId,
    module: &Module,
    info: &mut FlowInfo,
    partial: Option<PartialWalk>,
    requests: Option<&mut Requests>,
) -> Option<Diagnostic> {
    let ast = &module.parsed.ast;
    let (nodes, missing) = match partial {
        Some((nodes, args)) => (nodes, Some(args)),
        None => {
            let calls = info.nodes.iter().filter(|n| !matches!(n.kind, PlanKind::Par { .. })).map(|n| (n.expr, None));
            (calls.chain(info.modifiers.iter().map(|(&e, &r)| (e, Some(r)))).collect(), None)
        }
    };
    let inputs = Inputs {
        nodes,
        sample_rate: info.sample_rate_calls.iter().copied().collect(),
        sample_tick: info.sample_tick_calls.iter().copied().collect(),
        let_of_local: info.lets.iter().enumerate().flat_map(|(k, l)| l.locals.iter().map(move |&v| (v, k))).collect(),
    };
    clocks::stages::of_walk(info, ast, &inputs);
    if let Some(requests) = requests
        && let Some(d) = requests.calls(a, info, INSTANCE_LIMIT)
    {
        return Some(d);
    }
    // Only now are the stages through lets known (§11.3).
    for node in &mut info.nodes {
        if let PlanKind::Prev { init, .. } | PlanKind::Delay { init, .. } | PlanKind::Vdelay { init, .. } =
            &mut node.kind
            && let InitArg::Init(e) = *init
            && info.clocks.stage(e) == Some(Clock::Const)
        {
            *init = InitArg::Const(e);
        }
    }
    let m = reads::mark_all((a, id), (ast, &module.text), info, &inputs, missing.as_ref());
    (info.read_at, info.bound_at, info.sample_rate_at) = (m.read_at, m.bound_at, m.sample_rate_at);
    (info.eval_at, info.time_at, info.work) = (m.eval_at, m.time_at, m.work);
    (info.late, info.back) = (m.late, m.back);
    info.complete &= m.diag.is_none();
    let state: Vec<bool> = info.lets.iter().map(|l| l.locals.iter().any(|&v| info.stored(Kept::Local(v)))).collect();
    info.lets.iter_mut().zip(state).for_each(|(l, s)| l.state = s);
    if info.complete {
        plan::build(info, ast, m.hoisted);
        (info.checks, info.konsts) = (m.checks, m.konsts);
    }
    m.diag
}

#[cfg(test)]
mod tests;
