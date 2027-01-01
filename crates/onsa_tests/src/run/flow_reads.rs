//! Compare the IDE's reads with the plan at the level of a let or output
//! (S-1530). Edges merge repeated reads. Only inputs and outer lets are
//! sources, never nodes, par indices or arm bindings.
use std::collections::{HashMap, HashSet};

use onsa_driver::flows::{Flow, declarations};
use onsa_driver::{Analyzed, Loaded};
use onsa_sema::flow::{PlanKind, Vertex, has_read_cycle};
use onsa_sema::{FlowId, FlowInfo};

pub(super) fn check(loaded: &Loaded, analyzed: &Analyzed, drawn: usize) -> Vec<String> {
    compare(analyzed, declarations(loaded, analyzed), drawn)
}

fn compare(analyzed: &Analyzed, flows: Vec<Flow>, drawn: usize) -> Vec<String> {
    let a = &analyzed.analysis;
    let mut problems = Vec::new();
    let mut compared = 0;
    let mut diagrams: HashMap<_, _> = flows.iter().map(|f| (f.path.as_str(), f)).collect();
    for (id, _) in a.own_defs().filter(|(_, d)| d.as_flow().is_some()) {
        let Some(plan) = a.plan(FlowId::decl(id)).filter(|p| p.planned()) else { continue };
        let path = a.qualified_name(id);
        let Some(flow) = diagrams.remove(path.as_str()) else {
            problems.push(format!("flow `{path}`: missing diagram"));
            continue;
        };
        if let Err(problem) = check_flow(flow, plan) {
            problems.push(format!("flow `{path}`: {problem}"));
        }
        compared += 1;
    }
    // run/all.rs already requires a nonzero total drawn over the suite.
    if compared != drawn || flows.len() != drawn {
        problems.push(format!("flow reads: {compared} compared, {drawn} drawn, {} declarations", flows.len()));
    }
    problems
}

fn check_flow(f: &Flow, p: &FlowInfo) -> Result<(), String> {
    let local = |id: &onsa_sema::LocalId| p.body.locals[id.0 as usize].name.as_str();
    if !f.read || f.lets.len() != p.direct_lets().count() || f.output.is_some() != p.output.is_some() {
        return Err("body, let count or output differs from plan".into());
    }
    if f.inputs.iter().map(|i| i.name.as_str()).ne(p.inputs.iter().map(local)) {
        return Err("inputs differ from plan".into());
    }
    let mut bindings = HashMap::new();
    let mut locals: HashSet<_> = p.inputs.iter().copied().collect();
    // The IDE groups all reads in a nested initializer with its outermost box.
    let mut boxes = vec![f.lets.len(); p.output_index() + 1];
    for (k, (binding, (i, l))) in f.lets.iter().zip(p.direct_lets()).enumerate() {
        boxes[i] = k;
        if binding.names.iter().map(String::as_str).ne(l.locals.iter().map(local)) {
            return Err(format!("names of let {k} differ from plan"));
        }
        locals.extend(&l.locals);
        bindings.extend(binding.names.iter().map(|name| (name.as_str(), k)));
    }

    for (i, l) in p.all_lets().iter().enumerate() {
        if let Some(parent) = l.parent {
            boxes[i] = boxes[parent];
        }
    }
    let outer = p.node_owners();
    let mut expected = HashSet::new();
    // The plan enters a node before its children. Only par passes the
    // enclosing delay on to its body. Calls read their own arguments.
    let mut delayed = HashSet::new();
    for edge in p.edges.iter() {
        let back = edge.lookback || delayed.contains(&edge.to);
        if let Vertex::Node(n) = edge.from
            && back
            && matches!(p.node(n).kind, PlanKind::Par { .. })
        {
            delayed.insert(edge.from);
        }
        let Vertex::Local(id) = edge.from else { continue };
        if !locals.contains(&id) {
            continue;
        }
        let to = match edge.to {
            Vertex::Node(n) => outer[n.0 as usize],
            Vertex::Let(k) => k as usize,
            Vertex::Output => p.output_index(),
            Vertex::Local(_) => return Err("edge to local".into()),
        };
        expected.insert((local(&id), boxes[to], back));
    }
    let mut actual = HashSet::new();
    let mut deps = vec![Vec::new(); f.lets.len() + 1];
    for (to, boxes) in f.lets.iter().map(|l| &l.value).chain(&f.output).enumerate() {
        if boxes.is_empty() {
            return Err(format!("no boxes at {to}"));
        }
        for b in boxes {
            let args = b.args.iter().chain(b.modifiers.iter().flat_map(|m| &m.args));
            for r in b.reads.iter().chain(args.flat_map(|arg| &arg.reads)) {
                actual.insert((r.name.as_str(), to, r.back));
                if !r.back
                    && let Some(&from) = bindings.get(r.name.as_str())
                {
                    deps[to].push(from);
                }
            }
        }
    }
    if has_read_cycle(&deps) {
        return Err("cycle of reads without a delay".into());
    }
    if actual != expected {
        let mut plan: Vec<_> = expected.difference(&actual).collect();
        let mut diagram: Vec<_> = actual.difference(&expected).collect();
        plan.sort();
        diagram.sort();
        return Err(format!("reads only in plan {plan:?}, only in diagram {diagram:?}"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use onsa_driver::{PackageInput, analyze_loaded};

    fn rejects(change: fn(&mut Vec<Flow>), message: &str) {
        let src = "flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {
  let a = prev~(prev~(x).when~(c))
  a
}
";
        let mut l = Loaded::from_input(PackageInput::single_file("main.onsa", src)).unwrap();
        let a = analyze_loaded(&mut l).unwrap();
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        assert!(check(&l, &a, 1).is_empty());
        let mut flows = declarations(&l, &a);
        change(&mut flows);
        let errors = compare(&a, flows, 1);
        assert!(errors.iter().any(|s| s.contains("main.f") && s.contains(message)), "{errors:?}");
    }

    #[test]
    fn delayed_par_breaks_a_cycle() {
        let src = "flow f(x: F32 at sample) -> F32 at sample {
  let a = prev~((par i in 0 ..< 2 { ^y + x })[0])
  let y = a + x
  y
}
";
        let mut l = Loaded::from_input(PackageInput::single_file("main.onsa", src)).unwrap();
        let a = analyze_loaded(&mut l).unwrap();
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        let mut flows = declarations(&l, &a);
        assert_eq!(check(&l, &a, 1), Vec::<String>::new());
        flows[0].lets[0].value[0].args[0].reads[0].back = false;
        assert!(compare(&a, flows, 1).iter().any(|s| s.contains("cycle of reads")));
    }

    #[test]
    fn missing_flow() {
        rejects(Vec::clear, "missing diagram");
    }

    #[test]
    fn wrong_time() {
        rejects(|f| f[0].lets[0].value[1].args[0].reads[0].back = false, "only in plan");
    }

    #[test]
    fn missing_modifier_read() {
        rejects(|f| f[0].lets[0].value[1].modifiers[0].args[0].reads.clear(), "only in plan");
    }

    #[test]
    fn wrong_binding() {
        rejects(|f| f[0].lets[0].names.clear(), "names of let");
    }
}
