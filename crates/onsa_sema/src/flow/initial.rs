//! Initial values of events (§11.11). Demand is local to the declaration,
//! shared by all its plans, even when it writes no `default`.

use onsa_syntax::ast::Ast;

use super::*;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub(super) struct Initial {
    pub(super) first_default: Option<Span>,
    pub(super) demand: Option<Arc<Demand>>,
}

#[derive(Debug, Serialize, Deserialize)]
pub(super) struct Demand {
    roots: Vec<Root>,
    // In signature order. A written default cuts the path to the caller.
    inputs: Vec<bool>,
}

#[derive(Debug, Serialize, Deserialize)]
struct Root {
    expr: ExprId,
    span: Span,
    missing: Option<Leaf>,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
enum Leaf {
    Input(LocalId),
    Output(ExprId),
}

impl Leaf {
    fn ty(self, info: &FlowInfo) -> TyId {
        match self {
            Self::Input(l) => info.body.locals[l.0 as usize].ty,
            Self::Output(e) => info.body.expr_types[&e],
        }
    }
}

fn omitted(kind: &PlanKind) -> Option<ExprId> {
    match *kind {
        PlanKind::Prev { arg, init: InitArg::Default, .. }
        | PlanKind::Delay { arg, init: InitArg::Default, .. }
        | PlanKind::Vdelay { arg, init: InitArg::Default, .. } => Some(arg),
        _ => None,
    }
}

/// The first missing bound in operand order, but demand *all* the inputs.
/// Memoize shared right sides and the first arguments also visited as delay
/// roots. Enter a placeholder before descending: a loop without a default
/// is checked separately. No recursion along names or expansion of replicas.
pub(super) fn close(
    a: &Analysis,
    id: DefId,
    ast: &Ast,
    info: &FlowInfo,
    reads: Vec<ExprId>,
    time: &HashSet<ExprId>,
) -> Demand {
    enum Step {
        Visit(ExprId),
        Shared(ExprId),
        Finish(ExprId, Option<Leaf>),
    }
    use Step::*;
    let mut inputs = HashMap::default();
    for event in &info.events {
        if let EventFrom::Input(i) = event.from {
            inputs.insert(info.inputs[i as usize], i as usize);
        }
    }
    for (i, _) in a.def(id).input_defaults(ast) {
        inputs.remove(&info.inputs[i]);
    }
    let mut demand = Demand { roots: Vec::new(), inputs: vec![false; info.inputs.len()] };
    let delays = info.nodes.iter().filter(|n| n.clock.is_event() && omitted(&n.kind).is_some());
    let mut memo = HashMap::default();
    let mut stack = Vec::new();
    let bounds = crate::bounds::Bounds { a, generics: &[] };
    for expr in reads.into_iter().chain(delays.map(|n| n.expr)) {
        let mut missing = None;
        stack.push(Visit(expr));
        while let Some(step) = stack.pop() {
            let e = match step {
                Finish(e, outer) => {
                    memo.insert(e, missing);
                    missing = outer.or(missing);
                    continue;
                }
                Shared(e) => {
                    if let Some(&result) = memo.get(&e) {
                        missing = missing.or(result);
                        continue;
                    }
                    memo.insert(e, None);
                    stack.push(Finish(e, missing.take()));
                    e
                }
                Visit(e) => e,
            };
            if !info.clocks.stage(e).is_some_and(Clock::is_event) || time.contains(&e) {
                continue;
            }
            let leaf = if let Some(&Target::Local(l)) = info.body.targets.get(&e) {
                if let Some(&k) = info.let_of_local().get(&l) {
                    let l = info.let_at(k);
                    if matches!(ast.stmt(l.stmt).kind, StmtKind::Let { default: None, .. }) {
                        stack.push(Shared(l.init));
                    }
                    continue;
                }
                let Some(&i) = inputs.get(&l) else { continue };
                demand.inputs[i] = true;
                Leaf::Input(l)
            } else if let Some(&receiver) = info.modifiers.get(&e) {
                stack.push(Visit(receiver));
                continue;
            } else if let Some(&node) = info.node_of.get(&e) {
                match &info.node(node).kind {
                    PlanKind::Instance { .. } => Leaf::Output(e),
                    PlanKind::Par { body, .. } => {
                        stack.push(Visit(*body));
                        continue;
                    }
                    kind => {
                        stack.extend(omitted(kind).map(Shared));
                        continue;
                    }
                }
            } else if let ExprKind::Call { callee, ref args, .. } = ast.expr(e).kind {
                // The callee has no clock. The receiver has one.
                stack.extend(args.iter().rev().map(|a| Visit(a.expr)));
                stack.extend(crate::names::body::receiver(ast, callee).map(Visit));
                continue;
            } else {
                stack.extend(ast.value_exprs(e).into_iter().rev().map(Visit));
                continue;
            };
            if missing.is_none() && !bounds.satisfies(leaf.ty(info), crate::def::Bound::Default) {
                missing = Some(leaf);
            }
        }
        demand.roots.push(Root { expr, span: ast.expr(expr).span, missing });
    }
    demand
}

impl FlowInfo {
    pub(super) fn initial_error(&self, a: &Analysis, module: &Module) -> Option<Diagnostic> {
        let roots = &self.initial.demand.as_ref()?.roots;
        let bare = module.parsed.ast.bare();
        let (span, leaf) = roots
            .iter()
            .filter_map(|r| Some((r.span, r.missing?)))
            .reduce(|x, y| if Diagnostic::place_before(y.0, x.0, bare) { y } else { x })?;
        let (what, rule) = match leaf {
            Leaf::Input(l) => {
                let name = &self.body.locals[l.0 as usize].name;
                (
                    format!("before its first event, the event input `{name}`"),
                    "write `default` on this input or bind the event value with `let v default ... = ...`",
                )
            }
            Leaf::Output(e) => {
                let PlanKind::Instance { callee, .. } = self.node(self.node_of[&e]).kind else { unreachable!() };
                (
                    format!("before its first event, the event output of `{}`", a.def(callee.flow).name),
                    "write `default` on the `let` that receives this output (`let v default ... = ...`)",
                )
            }
        };
        let d = crate::signal::no_default_signal(a, leaf.ty(self), span, &what, "§11.11")?;
        Some(d.with_found(span.text_in(&module.text)).with_rule(rule))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn demand_before_the_default_diagnostic_is_enabled() {
        let src = "pub struct M { x: F32 }
pub flow f(m: M at event, v: F32 at event, w: F32 at event) -> F32 at sample {
  let y = prev~(v)
  let z = prev~(w, 1.0)
  let a = { let x = m.x
    (x at sample) + (x at sample) }
  a + (y at sample) + (z at sample)
}
pub flow emit(m: M at event) -> F32 at event { Some(m.x) }
pub flow plain(x: F32 at sample) -> F32 at sample { x }";
        let a = crate::tests::check(src);
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        let flow = |name| a.plan(FlowId::decl(crate::tests::own_def(&a, name))).unwrap();
        let f = flow("f");
        let demand = f.initial.demand.as_ref().unwrap();
        assert_eq!(demand.inputs, [true, true, false]);
        let missing: Vec<_> = demand.roots.iter().filter_map(|r| r.missing.map(|_| r.span.text_in(src))).collect();
        assert_eq!(missing, ["x", "x"]);
        let emit = flow("emit").initial.demand.as_ref().unwrap();
        assert!(emit.roots.is_empty());
        assert_eq!(emit.inputs, [false]);
        assert!(flow("plain").initial.demand.is_none());
    }
}
