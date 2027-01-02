//! A flow plan is identified by its declaration and the stages of its inputs.

use super::reads::{Cause, Reason, by};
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

    fn special_index(self) -> Option<usize> {
        self.at.checked_sub(1).map(|i| i as usize)
    }
}

/// A declaration lookup exposes only the typed body, never the plan.
#[derive(Clone, Default, Serialize, Deserialize)]
pub struct FlowBody {
    pub body: BodyInfo,
    pub(super) scopes: lets::Scopes,
    pub(super) uses: lets::Uses,
    /// The checker's index, shared across all stages of this declaration.
    #[serde(skip)]
    pub(super) let_of_local: std::sync::OnceLock<HashMap<LocalId, usize>>,
}

// Show the same declaration before and after the index is populated from a base.
impl std::fmt::Debug for FlowBody {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FlowBody").field("body", &self.body).finish()
    }
}

impl std::ops::Deref for FlowInfo {
    type Target = FlowBody;

    fn deref(&self) -> &FlowBody {
        &self.decl
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Flows {
    #[serde(skip)]
    pub(crate) plans: crate::DefTable<FlowInfo>,
    /// The keys in number order. The plans themselves are in the module
    /// chunks of the base followed by this run's dense suffix.
    specials: Vec<(FlowId, Stages)>,
    #[serde(skip)]
    made: Vec<FlowInfo>,
    pub(super) paths: HashMap<DefId, plan::entries::Paths>,
}

impl Flows {
    pub fn get(&self, def: &DefId) -> Option<&FlowBody> {
        self.plans.get(def).map(|f| f.decl.as_ref())
    }

    pub fn read_all(&self) -> impl Iterator<Item = (&DefId, &FlowBody)> {
        self.plans.read_all().map(|(d, f)| (d, f.decl.as_ref()))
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
        if id.is_decl() {
            return self.flows.plans.get(&id.flow);
        }
        self.flows.special(id)?;
        match self.flows.made_index(id) {
            Some(i) => self.flows.made.get(i),
            None => self.std_tables()?.special(id.flow, id.at),
        }
    }

    pub(super) fn is_new_plan(&self, id: FlowId) -> bool {
        if id.is_decl() { self.is_new(id.flow) } else { id.at > self.start.specials }
    }
}

// S-1423: each distinct non-declaration plan counts once (§4.5).
pub const INSTANCE_LIMIT: u32 = 65536;

pub fn instance_limit_diagnostic(span: Span, limit: u32) -> Diagnostic {
    let msg = format!("the package makes more than {limit} instances of its items (§4.5)");
    Diagnostic::new(Stage::Build, Code::E0423, span, msg)
}

#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Specialization {
    Off,
    All,
}

const DEFAULT: Specialization = Specialization::All;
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
    Param,
}

impl ParamStage {
    fn clock(self) -> Clock {
        match self {
            Self::Init => Clock::Init,
            Self::Param => Clock::Param,
        }
    }
}

type Stages = Arc<[Option<ParamStage>]>;

impl Flows {
    pub fn instance_count(&self) -> u32 {
        self.specials.len() as u32
    }

    fn special(&self, id: FlowId) -> Option<&Stages> {
        self.specials.get(id.special_index()?).filter(|s| s.0 == id).map(|s| &s.1)
    }

    /// Only the suffix after the base has a plan in `made`.
    fn made_index(&self, id: FlowId) -> Option<usize> {
        id.special_index()?.checked_sub(self.base_count())
    }

    fn base_count(&self) -> usize {
        self.specials.len() - self.made.len()
    }

    pub(crate) fn take_specials(&mut self) -> impl Iterator<Item = (DefId, u32, FlowInfo)> {
        self.specials.iter().zip(self.made.drain(..)).map(|((id, _), info)| (id.flow, id.at, info))
    }

    pub fn plan_mut(&mut self, id: FlowId) -> Option<&mut FlowInfo> {
        if id.is_decl() {
            return self.plans.get_mut(&id.flow);
        }
        let Some(i) = self.made_index(id) else {
            onsa_diag::internal::bug(None, format!("a write of a specialized plan of std: {id:?}"))
        };
        self.special(id)?;
        self.made.get_mut(i)
    }
}

impl Analysis {
    /// Core's qualified name (§11.6).
    pub fn plan_name(&self, id: FlowId, base: &str) -> String {
        let Some(s) = self.flows.special(id) else { return base.into() };
        let code: String = s
            .iter()
            .map(|p| match p {
                None => 'x',
                Some(ParamStage::Init) => 'i',
                Some(ParamStage::Param) => 'p',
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
            .zip(s.iter())
            .filter_map(|(i, p)| Some(format!("{}: {}", i.name, p.as_ref()?.clock().shown(i.span))))
            .collect();
        format!("{base}.State[{}]", parts.join(", "))
    }
}

impl PlanNode {
    /// The pseudo-type of a delay with a ring in the interface (§11.6).
    pub fn delay_state_name(&self, show: impl FnOnce(TyId) -> String) -> String {
        let (delay, ty, n) = match self.kind {
            PlanKind::Delay { ty, n, .. } => (Delay::Fixed, ty, n),
            PlanKind::Vdelay { ty, max, .. } => (Delay::Variable, ty, max),
            _ => unreachable!("node without an own field"),
        };
        let mut name = format!("{}[{}, {n}]", delay.name(), show(ty));
        if let PlanKind::Vdelay { split: VdelaySplit::Keep(s), .. } = self.kind {
            name.push_str(&format!("[d: {}]", s.shown(self.span)));
        }
        name
    }
}

/// The whole argument and its port as declared, before rebasing and gathering (§11.3, §11.9, S-1286).
fn stage(arg: Option<Clock>, port: Clock) -> Option<ParamStage> {
    let s = match arg? {
        Clock::Const | Clock::Init => ParamStage::Init,
        Clock::Param => ParamStage::Param,
        _ => return None,
    };
    match port {
        Clock::Param if s == ParamStage::Init => Some(s),
        Clock::Tick(k) if k == Ratio(0) || k.slower_than_body() => Some(s),
        _ => None,
    }
}

#[derive(Default)]
pub(super) struct Requests {
    ids: HashMap<(DefId, Stages), FlowId>,
    queue: Vec<(FlowId, Stages)>,
    /// First call for each new group, in the order of Expanded::made.
    origins: Vec<(FlowId, Span)>,
    used: bool,
}

impl Requests {
    fn calls(&mut self, a: &Analysis, parent: FlowId, info: &mut FlowInfo, limit: u32) -> Option<Diagnostic> {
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
            self.used = true;
            let stages: Stages = stages.into();
            let id = *self.ids.entry((callee.flow, stages.clone())).or_insert_with(|| {
                let id = FlowId { flow: callee.flow, at: self.queue.len() as u32 + 1 };
                self.queue.push((id, stages));
                self.origins.push((parent, n.span));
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
            initial: self.initial.clone(),
            clocks: ClockInfo {
                exprs: self.clocks.exprs.clone(),
                returned: self.clocks.returned.clone(),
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
            output: self.output,
            out_stage: self.out_stage,
            derived_port: self.derived_port,
            complete: true,
            ..Default::default()
        }
    }
}

#[derive(Default)]
struct Expanded {
    plans: Vec<(DefId, FlowInfo)>,
    made: Vec<FlowInfo>,
    requests: Requests,
}

/// Requests start in declaration order. Only the first use appends a key,
/// so nested calls visit each body once per group, without recursion.
fn expand(pkg: &Package, a: &Analysis, roots: &[FlowId]) -> Result<Expanded, Box<Diagnostic>> {
    let mut flows = Expanded::default();
    let requests = &mut flows.requests;
    for (id, stages) in &a.flows.specials {
        requests.ids.insert((id.flow, stages.clone()), *id);
        requests.queue.push((*id, stages.clone()));
    }
    let mut roots = roots.iter().copied();
    loop {
        let (id, stages) = if let Some(id) = roots.next() {
            (id, Arc::from([]))
        } else if let Some(next) = requests.queue.get(a.start.specials as usize + flows.made.len()) {
            next.clone()
        } else {
            break;
        };
        let d = a.plan(FlowId::decl(id.flow)).expect("declared plan");
        if id.is_decl() && (!d.complete || !d.nodes.iter().any(|n| matches!(n.kind, PlanKind::Instance { .. }))) {
            flows.plans.push((id.flow, d.clone()));
            continue;
        }
        let mut info = d.for_plan();
        for (&l, p) in info.inputs.iter().zip(stages.iter()) {
            if let Some(s) = p {
                info.clocks.local_stages.insert(l, s.clock());
            }
        }
        let module = crate::module_of_def(pkg, a, id.flow).expect("flow module");
        if let Some(mut diag) = build(a, id.flow, module, &mut info, None, Some((requests, id))) {
            let mut origin = id;
            while !origin.is_decl() && diag.feature == Some(Feature::InnerLet) {
                let i = origin.special_index().unwrap();
                let (parent, span) = requests.origins[i - a.start.specials as usize];
                let (id, stages) = &requests.queue[i];
                origin = parent;
                let caller = &a.def(parent.flow).name;
                let inputs = &a.def(id.flow).as_flow().expect("flow signature").inputs;
                let mut changes = Vec::new();
                for (input, stage) in inputs.iter().zip(stages.iter()) {
                    let Some(s) = stage else { continue };
                    let (at, declared) = (s.clock().shown(span), input.caller_clock().shown(span));
                    changes.push(format!("input `{}` at `{at}` instead of `{declared}`", input.name));
                }
                diag = diag.with_note(span, format!("this call in `{caller}` reads {}", changes.join(", ")));
            }
            if diag.code == Code::E0423 || onsa_diag::unsupported::is_unsupported(&diag) {
                return Err(Box::new(diag));
            }
            onsa_diag::internal::bug(Some(diag.span), format!("diagnostic replanning a flow: {diag:?}"));
        }
        if id.is_decl() {
            flows.plans.push((id.flow, info));
        } else {
            flows.made.push(info);
        }
    }
    Ok(flows)
}

pub(crate) fn walk_entries(pkg: &Package, a: &mut Analysis) {
    let roots: Vec<_> = a.new_defs().filter(|d| a.flows.plans.contains_key(d)).map(FlowId::decl).collect();
    if roots.is_empty() {
        return;
    }
    let expanded = (enabled() != Specialization::Off).then(|| expand(pkg, a, &roots));
    // §11.9, S-1424: check the complete declaration paths, including
    // ticks that disappear several calls below the offending boundary.
    // A flow the walk finds in error (E0815, S-1237) keeps its declaration table.
    let planned = |a: &Analysis| roots.iter().filter(|id| a.flows.plans[&id.flow].planned()).count();
    let before = planned(a);
    plan::entries::walk(pkg, a, &roots, true);
    let flows = match expanded {
        // A request in this turn may reuse a number from the base.
        Some(Ok(f)) if f.requests.used => f,
        Some(Err(d)) => return a.diagnostics.push(*d),
        _ => return,
    };
    if planned(a) < before {
        return;
    }
    a.flows.plans.extend(flows.plans);
    a.flows.specials = flows.requests.queue;
    a.flows.made.extend(flows.made);
    let before = a.diagnostics.len();
    plan::entries::walk(pkg, a, &roots, false);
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
}

/// Plan the body from its fixed clocks. No call to the clock walk here.
pub(super) fn build(
    a: &Analysis,
    id: DefId,
    module: &Module,
    info: &mut FlowInfo,
    partial: Option<PartialWalk>,
    requests: Option<(&mut Requests, FlowId)>,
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
    };
    let declaration = requests.is_none();
    clocks::stages::of_walk(info, ast, &inputs);
    if let Some((requests, parent)) = requests
        && let Some(d) = requests.calls(a, parent, info, INSTANCE_LIMIT)
    {
        return Some(d);
    }
    // Only now are the stages through lets known (§11.3).
    for node in &mut info.nodes {
        // The declaration is marked before Requests::calls specializes the
        // ports. A param port cannot be gathered: use the same §11.3 stage
        // for its argument's branch guards already here (R-693).
        if matches!(node.kind, PlanKind::Instance { .. }) {
            for r in &mut node.args {
                if r.at == Clock::Param
                    && let Some(s) = stage(info.clocks.stage(r.expr), r.at)
                {
                    r.stage = s.clock().stage();
                }
            }
        }
        // Split d at its value stage, also in a specialized body.
        // Keep k and f at init or param as tickless values across resets (§11.4, §11.10).
        if let PlanKind::Vdelay { d, split, .. } = &mut node.kind {
            *split = match info.clocks.stage(*d) {
                Some(Clock::Const) => VdelaySplit::Const,
                Some(Clock::Init) => VdelaySplit::Keep(ClockStage::Init),
                Some(Clock::Param) => VdelaySplit::Keep(ClockStage::Param),
                _ => VdelaySplit::Read,
            };
            if let VdelaySplit::Keep(s) = *split
                && let Some(r) = node.args.iter_mut().find(|r| r.expr == *d)
            {
                r.stage = Some(s);
            }
        }
        if let PlanKind::Prev { init, .. } | PlanKind::Delay { init, .. } | PlanKind::Vdelay { init, .. } =
            &mut node.kind
            && let InitArg::Init(e) = *init
            && info.clocks.stage(e) == Some(Clock::Const)
        {
            *init = InitArg::Const(e);
        }
    }
    // The marking needs the sources of the events to tell which branches guard them.
    info.events = plan::sources(info);
    let m = reads::mark_all((a, id), (ast, &module.text), info, &inputs, missing.as_ref());
    if declaration && !info.events.is_empty() {
        info.initial.demand = Some(Arc::new(initial::close(a, id, ast, info, m.initial, &inputs.sample_tick)));
    }
    info.positions = m.positions;
    info.aliases = m.aliases;
    info.saved = m.saved;
    (info.read_at, info.sample_rate_at) = (m.read_at, m.sample_rate_at);
    (info.eval_at, info.time_at, info.work) = (m.eval_at, m.time_at, m.work);
    (info.late, info.back) = (m.late, m.back);
    info.complete &= m.diag.is_none();
    let state: Vec<bool> =
        info.all_lets().iter().map(|l| l.locals.iter().any(|&v| info.stored(Kept::Local(v)))).collect();
    info.lets.all_mut().iter_mut().zip(state).for_each(|(l, s)| l.state = s);
    if info.complete {
        info.mark_gone(id, &a.inputs.never);
        info.checks = m.checks;
        if let Some((span, cause)) = pending_inner(ast, info, &m.hoisted, m.blocked, &m.statements, m.later) {
            #[cfg(test)]
            tests::PENDING.with(|p| p.borrow_mut().push((id, cause.reason)));
            info.complete = false;
            if let Some(mut d) = reads::unused(a, id, ast, info) {
                // SPEC-GAP(S-1639): renaming this binding to `_` would leave E0200.
                if cause.reason == Reason::Later && span.contains(d.span.start) && !d.fixes.is_empty() {
                    d.fixes.clear();
                    d.message = "this binding is never read (§5.1)".into();
                    d = d.with_rule("renaming this binding to `_` would leave a statement that runs later than the enclosing value, which this version cannot handle. Move the statement outside the block if it must run");
                }
                return Some(d);
            }
            return Some(cause.diagnostic(span));
        }
        plan::build(info, ast, m.hoisted);
        (info.konsts, info.decided) = (m.konsts, m.decided);
        info.fallen = m.fallen;
        info.event_arms = m.event_arms;
        info.folds = super::never::folds(info, ast);
    }
    m.diag
}

/// Require one evaluation per statement. The roots
/// are numbered before their children, including inside replicas.
fn pending_inner(
    ast: &onsa_syntax::ast::Ast,
    info: &FlowInfo,
    hoisted: &[hoist::Marked],
    mut closed: HashMap<usize, Cause>,
    statements: &HashMap<ExprId, Reason>,
    later: Option<Span>,
) -> Option<(Span, Cause)> {
    if let Some(span) = later {
        return Some((span, Reason::Later.at(span)));
    }
    let inner = |l: &FlowLet| !info.scopes.direct(l.block);
    let rows = info.all_lets().iter().enumerate().filter(|(_, l)| inner(l));
    let (_, first) = rows.clone().next()?;
    if rows.clone().count() != info.positions.len() {
        // A refused initializer can leave its children unvisited. Keep
        // the diagnostic at the first statement, as for any count mismatch.
        let reason = rows.clone().find_map(|(k, _)| closed.get(&info.work_root(k)));
        return Some((first.span, reason.copied().unwrap_or(Reason::Unplaced.at(first.span))));
    }
    let mut allowed = HashSet::default();
    let mut conditions = HashSet::default();
    for (node, &k) in info.nodes.iter().zip(info.node_owners()) {
        let root = info.work_root(k);
        if let PlanKind::Vdelay { split: VdelaySplit::Keep(s), .. } = node.kind {
            allowed.insert((root as u32, s));
        }
        conditions.extend(node.chain.iter().filter_map(|m| m.cond));
    }
    let checks = info.checks.iter().map(|(&e, &s)| (e, s));
    for (e, s) in hoisted.iter().map(|&(e, s, ..)| (e, s)).chain(checks) {
        let k = info.innermost_let(e).map_or(info.output_index(), |k| info.work_root(k));
        if !(conditions.contains(&e)
            || hoist::GUARDED.contains(&s)
            || s.slow_tick()
            || matches!(s, ClockStage::Event(_)))
        {
            Reason::UnsupportedStage.at(ast.expr(e).span).keep_first(&mut closed, k);
        }
        allowed.insert((k as u32, s));
    }
    for &(k, _) in info.work.difference(&allowed) {
        closed.entry(k as usize).or_insert(Reason::Unplaced.at(first.span));
    }
    for (k, l) in rows {
        let root = info.work_root(k);
        if let Some(cause) = statements.get(&l.init).map(|r| r.at(l.span)).or_else(|| closed.get(&root).copied()) {
            return Some((l.span, cause));
        }
        let Some(p) = info.position(l.init) else { return Some((l.span, Reason::Unplaced.at(l.span))) };
        let replica = match info.scopes.replica.get(&k) {
            Some(e) => info.node_of.get(e).is_some_and(|&id| p.pars.last() == Some(&id)),
            None => p.pars.is_empty(),
        };
        let available = match p.place {
            hoist::Place::Const => l.stage == Clock::Const,
            hoist::Place::Here | hoist::Place::Alias => {
                l.stage.stage().is_some_and(|s| by(s, p.at))
                    && l.locals.iter().all(|v| info.read_at.get(v).is_some_and(|s| s.iter().all(|&at| by(p.at, at))))
            }
            _ => false,
        };
        if !replica || !available || p.root != root {
            return Some((l.span, Reason::Unplaced.at(l.span)));
        }
    }
    None
}

#[cfg(test)]
mod tests;
