//! A flow plan is identified by its declaration and the stages of its inputs.

use super::*;

/// The plan of a flow. Zero is the declaration as written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct FlowId {
    pub flow: DefId,
    at: u32,
}

impl FlowId {
    pub fn decl(flow: DefId) -> Self {
        Self { flow, at: 0 }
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
    pub(crate) plans: HashMap<FlowId, FlowInfo>,
}

impl Flows {
    pub fn get(&self, def: &DefId) -> Option<&FlowBody> {
        self.plans.get(&FlowId::decl(*def)).map(|f| &f.decl)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&DefId, &FlowBody)> {
        self.plans.iter().map(|(id, f)| (&id.flow, &f.decl))
    }

    pub fn plans_mut(&mut self) -> impl Iterator<Item = (&FlowId, &mut FlowInfo)> {
        self.plans.iter_mut()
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
        self.flows.plans.get(&id)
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
