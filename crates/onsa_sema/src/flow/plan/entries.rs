//! The table of the entries of the stages (§11.9, S-1088): of each flow,
//! the work of each instance in its own stages ([`PlanNode::entries`],
//! [`steps`]), its stages with those
//! ([`FlowInfo::stages`]), the words of the time each of its stages takes
//! ([`FlowInfo::time`]), then the fields of its state, which these
//! decide. The same walk checks the N of `.down~` and `.up~` on the paths
//! through flows (S-1089) and the clocks they compose (S-1216), E0808 of
//! the flow stage, and the loops of calls nothing outside them ticks
//! (S-1237), E0815.
//!
//! Walk the declaration paths first. If there are specialized plans, close
//! the new tables in the same order without rechecking paths. The callees
//! before their callers: depth first with a stack of its own (a body never
//! runs out the stack of `check`), each flow open while its callees are
//! walked and done after. A callee open (a loop of calls, which the names
//! stage reports, E0817), not done or with no table (in error) gives its
//! caller nothing: no run and no count. Each flow once, its nodes for the path check and the entries:
//! O(flows + nodes + runs), a run per stage of the callee (32 at most).

use std::collections::{BTreeMap, BTreeSet};

use onsa_diag::{Code, Diagnostic, Stage};
use onsa_syntax::ast::Ast;

use super::*;
use crate::Package;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mark {
    Open,
    Done,
}

/// The most of the exponents of the N on a path from the body of a flow
/// (S-1089) and the first step of that path with an N, the flow and its
/// node (none of a path with no N); none when it is not counted: of no
/// table, past 2^24 in it, or through a callee not counted.
type NExp = Option<(u32, Option<(DefId, NodeId)>)>;

/// Facts of a declaration path. Rebuilding for argument stages can
/// remove slow ticks, but a later package still checks the original path.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(in crate::flow) struct Paths {
    most: NExp,
    slow: Vec<Ratio>,
}

/// The place of an E0808 of a path (S-1089), the exponent of its N and the
/// node of its first step.
type Past = (Span, u32, NodeId);

/// A clock past `U32` a chain composes ([`unmade`]): its node, its modifier,
/// its exponent and what it is of.
type Unmade = (NodeId, Span, Ratio, Over);

/// The walk of the table of every flow of `a` (the module docs), in the
/// order of their [`DefId`]s, so that the diagnostics come in one order.
pub(in crate::flow) fn walk(pkg: &Package, a: &mut Analysis, roots: &[FlowId], check_paths: bool) {
    let mut marks: HashMap<FlowId, Mark> = HashMap::default();
    for &root in roots {
        if marks.contains_key(&root) {
            continue;
        }
        marks.insert(root, Mark::Open);
        // Each flow open with the next of its nodes to look at.
        let mut stack = vec![(root, 0usize)];
        while let Some(top) = stack.last_mut() {
            let f = top.0;
            let Some(n) = a.plan(f).and_then(|info| info.nodes.get(top.1)) else {
                stack.pop();
                if check_paths {
                    branch_parts(pkg, a, f, &marks);
                    let path = paths(pkg, a, f.flow, &marks);
                    a.flows.paths.insert(f.flow, path);
                }
                close(pkg, a, f, &marks);
                marks.insert(f, Mark::Done);
                continue;
            };
            top.1 += 1;
            if let PlanKind::Instance { callee, .. } = n.kind
                && a.is_new_plan(callee)
                && a.plan(callee).is_some()
                && !marks.contains_key(&callee)
            {
                marks.insert(callee, Mark::Open);
                stack.push((callee, 0));
            }
        }
    }
}

/// E0808 is a check of the declaration paths, not of a rebuilt plan.
/// Report the first path past 2^24, else each clock past U32.
fn paths(pkg: &Package, a: &mut Analysis, f: DefId, marks: &HashMap<FlowId, Mark>) -> Paths {
    let Some(info) = a.plan(FlowId::decl(f)).filter(|info| info.planned()) else {
        return Paths { most: None, slow: Vec::new() };
    };
    // Before close these are the declaration's own stages. A callee in
    // an earlier package may already have lost ticks in its rebuilt plan.
    let tick = |s| match s {
        ClockStage::Tick(k) if k.slower_than_body() && k.made_n().is_some() => Some(k),
        _ => None,
    };
    let mut slow: BTreeSet<_> = info.stages.iter().copied().filter_map(tick).collect();
    let (mut count, mut counted) = ((0, None), true);
    let mut past_at: Option<Past> = None;
    let mut unmade_at = Vec::new();
    for (i, n) in info.nodes.iter().enumerate() {
        let id = NodeId(i as u32);
        let PlanKind::Instance { callee, .. } = n.kind else { continue };
        if done(a, marks, FlowId::decl(callee.flow)).is_none() {
            // S-1212: a callee in error leaves the whole flow not counted.
            counted = false;
            continue;
        };
        let path = &a.flows.paths[&callee.flow];
        if n.chain.is_empty() {
            slow.extend(&path.slow);
        } else {
            let (entries, _) = instance(n, path.slow.iter().copied().map(ClockStage::Tick), None);
            slow.extend(entries.into_iter().filter_map(|e| tick(e.caller)));
        }
        unmade_at.extend(unmade(n, &path.slow).map(|(at, k, over)| (id, at, k, over)));
        let Some((inner, via)) = path.most else {
            counted = false;
            continue;
        };
        let total = inner.saturating_add(n.size);
        if total <= MOST_N_EXP {
            if total > count.0 {
                // A step of no N goes on to the first one with an N in the callee.
                count = (total, if n.size > 0 { Some((f, id)) } else { via });
            }
            continue;
        }
        counted = false;
        // `inner` is 2^24 or less, so the N past it are of this chain.
        let Some(modifier) = past(&n.chain, inner) else {
            onsa_diag::internal::bug(Some(n.span), "a path past 2^24 with no modifier past the limit")
        };
        let at = modifier.name;
        if past_at.is_none_or(|(first, ..)| (at.start, at.end) < (first.start, first.end)) {
            past_at = Some((at, total, id));
        }
    }
    // The E0808 of the path first, one of the flow, as before S-1216.
    let found: Vec<Diagnostic> = match past_at {
        Some(p) => vec![past_path(pkg, a, f, p)],
        None => unmade_at.into_iter().map(|u| past_u32(pkg, a, f, u)).collect(),
    };
    a.diagnostics.extend(found);
    Paths { most: counted.then_some(count), slow: slow.into_iter().collect() }
}

/// Of the declaration `key`, before its paths: the E0200 of this version of
/// the first part in a branch ([`FlowInfo::branch_parts`]) whose callee does
/// not run at `init`, `param` and the tick of its call alone (§11.5): one with
/// an input or the output at an event clock, or with a stage slower than its
/// `sample` in its table, which has those of its callees and of its chains.
/// An event it makes and reads inside is of the work of its tick. The flow is
/// then in error, not planned, so that its specialized plans are not taken
/// (`special::walk_entries`). Its callees are done, closed before it whatever
/// their order in the file; one with no table (in error, in a loop of calls)
/// has its own error. Linear in the parts.
fn branch_parts(pkg: &Package, a: &mut Analysis, key: FlowId, marks: &HashMap<FlowId, Mark>) {
    let Some(info) = a.plan(key).filter(|info| info.planned()) else { return };
    let off = |e: &ExprId| {
        let Some(&PlanKind::Instance { callee, .. }) = info.node_of.get(e).map(|&id| &info.node(id).kind) else {
            return false;
        };
        let f = a.def(callee.flow).as_flow();
        f.is_some_and(|f| f.event_port().is_some()) || done(a, marks, callee).is_some_and(|g| !g.stages.is_empty())
    };
    let first = info.branch_parts.iter().filter(|(e, _)| off(e)).map(|&(_, span)| span).min_by_key(|s| s.start);
    let Some(span) = first else { return };
    let Some(module) = crate::module_of_def(pkg, a, key.flow) else {
        onsa_diag::internal::bug(Some(span), "a flow of no module")
    };
    let text = module.text.as_str();
    let d = Feature::BranchParts.diagnostic(Stage::Flow, span, &[]).with_found(span.text_in(text).to_string());
    a.diagnostics.push(d);
    if let Some(info) = a.flows.plan_mut(key) {
        info.complete = false;
    }
}

fn done<'a>(a: &'a Analysis, marks: &HashMap<FlowId, Mark>, g: FlowId) -> Option<&'a FlowInfo> {
    a.plan(g).filter(|t| (!a.is_new_plan(g) || marks.get(&g) == Some(&Mark::Done)) && t.planned())
}

/// A call runs the slow stages and sample of its callee. The destination
/// of its output affects the ops, not their caller stages.
fn instance(n: &PlanNode, slow: impl Iterator<Item = ClockStage>, to: Option<(ClockStage, Out)>) -> (Vec<Entry>, Read) {
    let heads: Vec<_> = slow.chain([ClockStage::SAMPLE]).collect();
    steps::table(n, &heads, to)
}

/// Close a plan from its own stages and its callees' tables.
fn close(pkg: &Package, a: &mut Analysis, key: FlowId, marks: &HashMap<FlowId, Mark>) {
    let f = key.flow;
    let info = a.plan(key).expect("flow being closed");
    let mut time = own_time(info);
    // A flow in error, whose entries nothing reads.
    if !info.planned() {
        if let Some(info) = a.flows.plan_mut(key) {
            info.time = time;
        }
        return;
    }
    let mut tables = Vec::with_capacity(info.nodes.len());
    let mut stages: BTreeSet<ClockStage> = info.stages.iter().copied().collect();
    for n in &info.nodes {
        let PlanKind::Instance { callee, .. } = n.kind else {
            // A delay with a chain runs at its one stage (§11.10), a stage of this flow.
            let stage = n.clock.stage().filter(|_| n.chained_delay());
            let mut table = stage.map(|s| steps::table(n, &[s], Some((s, Out::Value))));
            table.iter_mut().for_each(|t| events::entries(n, None, &mut t.0));
            tables.push(table);
            continue;
        };
        let Some(g) = done(a, marks, callee) else {
            tables.push(None);
            continue;
        };
        let (mut entries, read) = instance(n, g.stages.iter().copied(), events::out(g));
        events::entries(n, Some(g), &mut entries);
        callee_time(&mut time, info, n, g, &entries);
        tables.push(Some((entries, read)));
    }
    let fd = a.def(f).as_flow();
    let gives = fd.is_some_and(FlowDef::gives_events);
    let latency = fd.is_some_and(|f| f.latency.is_some());
    let limits_of = |g| a.plan(g).map_or((1, 0), |g| (g.burst, g.out_per_frame));
    let ast = || match crate::module_of_def(pkg, a, f) {
        Some(m) => &m.parsed.ast,
        None => onsa_diag::internal::bug(None, "a flow of no module"),
    };
    let ticked = match events::table(info, gives, &tables, limits_of, &mut time) {
        Ok(ticked) => ticked,
        // Before `late_resets` and the walk of `emit`, which go up the parents of no loop.
        Err(ring) => {
            let (d, time) = (unticked(a, info, ast(), &ring, &tables), own_time(info));
            a.diagnostics.push(d);
            let info = a.flows.plan_mut(key).expect("flow being closed");
            (info.unticked, info.time) = (true, time);
            return;
        }
    };
    let ast = (!ticked.events.is_empty()).then(ast);
    let callers = tables.iter().flatten().flat_map(|t| &t.0).map(|e| e.caller);
    stages.extend(callers.filter(|s| s.slow_tick()));
    let Some(flow) = a.flows.plan_mut(key) else { onsa_diag::internal::bug(None, "a flow closed out of the table") };
    let set = |n: &mut PlanNode, (e, read)| (n.entries, n.read) = (e, read);
    flow.nodes.iter_mut().zip(tables).for_each(|(n, t)| t.into_iter().for_each(|t| set(n, t)));
    (flow.stages, flow.time) = (stages.into_iter().collect(), time);
    (flow.events, flow.emit, flow.burst) = (ticked.events, ticked.emit, ticked.burst);
    flow.out_per_frame = ticked.out_per_frame;
    if let Some(ast) = ast {
        let late: Vec<Vec<u32>> = (0..flow.nodes.len() as u32).map(|id| flow.late_resets(ast, NodeId(id))).collect();
        flow.nodes.iter_mut().zip(late).for_each(|(n, late)| n.late = late);
    }
    node_work(flow);
    fields::build(flow, latency);
}

#[cfg(test)]
pub(in crate::flow) fn reclose(pkg: &Package, a: &mut Analysis, plans: &mut [(FlowId, FlowInfo)]) {
    let marks = plans.iter().map(|(id, _)| (*id, Mark::Done)).collect();
    for (id, f) in plans {
        std::mem::swap(a.flows.plans.get_mut(&id.flow).unwrap(), f);
        close(pkg, a, *id, &marks);
        std::mem::swap(a.flows.plans.get_mut(&id.flow).unwrap(), f);
    }
}

/// The E0815 of the loop `ring` of calls of `info` that nothing outside it
/// ticks (§11.11, S-1237; [`events::table`]), at the argument of its first
/// call that ticks its output: a note at that of each other call, and one at
/// the input of the first callee that gives its events out. Of the tables of
/// the nodes, `tables`.
fn unticked(a: &Analysis, info: &FlowInfo, ast: &Ast, ring: &[NodeId], tables: &[events::Table]) -> Diagnostic {
    // The input whose events the callee gives out: of the stage its run that gives runs.
    let arg = |id: NodeId| {
        let n = info.node(id);
        let PlanKind::Instance { callee, .. } = n.kind else { onsa_diag::internal::bug(Some(n.span), "no call") };
        let body = tables.get(id.0 as usize).and_then(Option::as_ref).and_then(|t| events::giving(&t.0));
        let i = a.plan(callee).zip(body).and_then(|(g, (_, body))| {
            match g.events.get(events::find(&g.events, Some(body))?)?.from {
                EventFrom::Input(i) => Some(i as usize),
                EventFrom::Call(_) => None,
            }
        });
        let found = i.and_then(|i| Some((n.args.get(i)?, a.def(callee.flow).as_flow()?.inputs.get(i)?)));
        let Some((arg, input)) = found else {
            onsa_diag::internal::bug(Some(n.span), "a call in a loop of events not at an input")
        };
        (ast.expr(arg.expr).span, callee.flow, input)
    };
    let (at, callee, input) = arg(ring[0]);
    let msg = if ring.len() == 1 {
        "nothing outside the call ticks this argument: it is at the events of the output of the call it is given to, so the call never gives an event (§11.11)"
    } else {
        "nothing outside the loop ticks this argument: it is at the events of a loop of calls that only their own outputs tick, so none of them gives an event (§11.11)"
    };
    // Each call of the loop is ticked by the next.
    let mut others: Vec<_> = (1..ring.len()).map(|k| (arg(ring[k]).0, arg(ring[(k + 1) % ring.len()]).1)).collect();
    others.sort_by_key(|(s, _)| (s.start, s.end));
    let mut d = Diagnostic::new(Stage::Flow, Code::E0815, at, msg);
    for (at, by) in others {
        d = d.with_note(at, format!("this argument is at the events of `{}~`, in the loop", a.def(by).name));
    }
    let (name, of) = (&a.def(callee).name, &input.name);
    d.with_note(input.span, format!("the output of `{name}` gives its events at those of its input `{of}`"))
}

/// Adds the work of the nodes of `flow` to [`FlowInfo::work`]: of each
/// instance its stages (`init`, `param`, its entries), of a delay `init`, at
/// the `let` or the output that holds it, which a function of another stage
/// walks (that of its own stage evaluates it).
fn node_work(flow: &mut FlowInfo) {
    let own: Vec<_> = flow.lets.iter().map(|l| l.stage.stage()).chain([flow.out_stage]).collect();
    let own: Vec<_> = own.into_iter().map(|s| s.map(|s| flow.run_stage(s))).collect();
    for (n, k) in flow.nodes.iter().zip(flow.outer()) {
        let made: &[ClockStage] = match n.kind {
            PlanKind::Instance { .. } => &[ClockStage::Init, ClockStage::Param],
            PlanKind::Prev { .. } | PlanKind::Delay { .. } | PlanKind::Vdelay { .. } => &[ClockStage::Init],
            PlanKind::Par { .. } => &[],
        };
        let stages = made.iter().copied().chain(n.entries.iter().map(|e| e.caller));
        flow.work.extend(stages.filter(|&s| own[k] != Some(s)).map(|s| (k as u32, s)));
    }
}

/// What a chain composes past `U32` ([`unmade`]): of an input of the callee
/// by its index, of its output, or of a stage of it by its ratio.
enum Over {
    Input(usize),
    Output,
    Stage(Ratio),
}

/// The first clock past `U32` ([`Ratio::made_n`]) the chain of the instance
/// `n` of the callee `g` composes (§11.9, S-1216), inner first, with its
/// modifier: of a port of the part a boundary wraps, or a stage of `g` (not
/// one past it, told in `g`), moved to that boundary ([`PlanBound::outside`]).
fn unmade(n: &PlanNode, slow: &[Ratio]) -> Option<(Span, Ratio, Over)> {
    let past = |k: Ratio| k.made_n().is_none();
    let mut stages: Vec<_> = slow.iter().map(|&k| (k, k)).collect();
    for b in &n.bounds {
        stages.iter_mut().for_each(|s| s.1 = b.outside(s.1));
        let ins = (0..).zip(&b.ins).filter_map(|(i, k)| Some((b.outside((*k)?), Over::Input(i))));
        let mut over = ins
            .chain(b.out.map(|k| (b.outside(k), Over::Output)))
            .chain(stages.iter().map(|s| (s.1, Over::Stage(s.0))));
        if let Some((k, over)) = over.find(|p| past(p.0)) {
            let Some(m) = n.chain.get(b.at as usize) else {
                onsa_diag::internal::bug(Some(n.span), "a boundary of no modifier of its chain")
            };
            return Some((m.name, k, over));
        }
    }
    None
}

/// The E0808 of the clock `k` past `U32` the chain of the node `id` of `f`
/// composes at its modifier `at` ([`unmade`]): the notes of the path
/// ([`down_path`]) down to the flow that declares the N, and one of the
/// clock it declares.
fn past_u32(pkg: &Package, a: &Analysis, f: DefId, (id, at, k, mut over): Unmade) -> Diagnostic {
    let op = if k.faster_than_body() { "*" } else { "/" };
    let msg =
        format!("this chain makes the clock `sample {op} 2^{}`, past `U32`: an N is 2^31 at most (§11.9)", k.0.abs());
    let (d, callee) = down_path(a, e0808(pkg, a, f, at, msg), (f, id), |g| match over {
        Over::Stage(s) => {
            let (id, o) = source(a.plan(FlowId::decl(g)).expect("a closed declaration"), s)?;
            over = o;
            Some((g, id))
        }
        _ => None,
    });
    let def = a.def(callee);
    let Some(g) = def.as_flow() else {
        onsa_diag::internal::bug(Some(def.name_span), "the callee on the path of an E0808 is no flow")
    };
    let (span, what, c) = match over {
        Over::Input(i) => {
            (g.inputs[i].span, format!("the input `{}` of", g.inputs[i].name), g.inputs[i].caller_clock())
        }
        Over::Output => (def.name_span, "the output of".into(), g.out_clock),
        Over::Stage(s) => (def.name_span, "a stage of".into(), Clock::Tick(s)),
    };
    d.with_note(span, format!("{what} `{}` is at `{}`", def.name, c.shown(span)))
}

/// The instance of `g` whose chain moves a stage of its callee slower than its
/// `sample` to the stage of `g` of the ratio `s` ([`Entry::runs`]), with it
/// (not a delay, whose run is of its own stage).
fn source(g: &FlowInfo, s: Ratio) -> Option<(NodeId, Over)> {
    let run = |(body, at)| match body {
        ClockStage::Tick(k) if at == ClockStage::Tick(s) && k.slower_than_body() => Some(Over::Stage(k)),
        ClockStage::Init | ClockStage::Param | ClockStage::Event(_) | ClockStage::Tick(_) => None,
    };
    let instances = (0u32..).zip(&g.nodes).filter(|(_, n)| matches!(n.kind, PlanKind::Instance { .. }));
    instances.into_iter().find_map(|(i, n)| Some((NodeId(i), Entry::runs(&n.entries).into_iter().find_map(run)?)))
}

/// The time of the stages of `info` that read `sample_tick()` (§11.4,
/// S-1217): `t` at the [`FlowInfo::run_stage`] of each stage the marking
/// evaluates one at ([`FlowInfo::time_at`]), a slower one of its
/// [`FlowInfo::stages`], which have the stages it evaluates at.
fn own_time(info: &FlowInfo) -> BTreeMap<ClockStage, Words> {
    info.time_at.iter().map(|&s| (info.run_stage(s), Words::One)).collect()
}

/// The time the runs of the entries `entries` of the instance `n` of the
/// callee `g` take in `info`, into `time` (§11.4, S-1217): of each run of
/// a stage of `g` that takes it ([`Entry::runs`]), at its
/// [`FlowInfo::run_stage`] here, its words, two under a `.down~`, which
/// divides the count before it is cut to `U32` (§12.4).
fn callee_time(time: &mut BTreeMap<ClockStage, Words>, info: &FlowInfo, n: &PlanNode, g: &FlowInfo, entries: &[Entry]) {
    let down = n.chain.iter().any(|m| m.ratio.is_some_and(Ratio::slower_than_body));
    for (body, caller) in Entry::runs(entries) {
        let words = match g.time.get(&body) {
            None => continue,
            Some(_) if down => Words::Two,
            Some(&w) => w,
        };
        let at = time.entry(info.run_stage(caller)).or_insert(words);
        *at = (*at).max(words);
    }
}

/// The E0808 of the N past 2^24 (`total` the exponent) on the path from
/// the body of `f` through its node `id`, at the modifier `at` of its chain
/// (§11.9, S-1089), with a note at each step of the path with a chain of N
/// (25 at most, each of an N of 2 or more): the node and the N of its chain.
fn past_path(pkg: &Package, a: &Analysis, f: DefId, (at, total, id): Past) -> Diagnostic {
    let msg = format!(
        "the N of the `.down~` and `.up~` on the path from the body of `{}` multiply to 2^{total}, past 2^24 (§11.9)",
        a.def(f).name
    );
    let next = |callee| a.flows.paths.get(&callee).and_then(|p| p.most).and_then(|(_, via)| via);
    down_path(a, e0808(pkg, a, f, at, msg), (f, id), next).0
}

/// The E0808 of `f` at `at` with the message `msg`.
fn e0808(pkg: &Package, a: &Analysis, f: DefId, at: Span, msg: String) -> Diagnostic {
    let found = crate::module_of_def(pkg, a, f).map(|m| at.text_in(&m.text).to_string()).unwrap_or_default();
    Diagnostic::new(Stage::Flow, Code::E0808, at, msg).with_found(found)
}

/// `d` with the notes of the path of an E0808 (S-1089, S-1216) down from a
/// node (callees closed first): of each step of a chain of N, its callee and
/// chain; `next` gives a callee's next step. Returns the last step's callee.
fn down_path(
    a: &Analysis,
    mut d: Diagnostic,
    (mut caller, mut id): (DefId, NodeId),
    mut next: impl FnMut(DefId) -> Option<(DefId, NodeId)>,
) -> (Diagnostic, DefId) {
    loop {
        let n = a.plan(FlowId::decl(caller)).expect("path of a flow").node(id);
        let PlanKind::Instance { callee, .. } = n.kind else {
            onsa_diag::internal::bug(Some(n.span), "a step of the path of an E0808 that is no instance")
        };
        if !n.bounds.is_empty() {
            let (name, called) = (&a.def(caller).name, &a.def(callee.flow).name);
            d = d.with_note(n.span, format!("on the path: in `{name}`, `{called}` runs under `{}`", shown(&n.chain)));
        }
        let Some(step) = next(callee.flow) else { return (d, callee.flow) };
        (caller, id) = step;
    }
}
