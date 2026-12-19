//! Rebuild each case's flow plans without walking the clocks (§11.3–§11.11).

use super::*;
use crate::package_tree;
use std::path::Path;

fn same(old: &FlowInfo, new: &FlowInfo, path: &Path, name: &str) {
    macro_rules! compare {
        ($($field:ident),+) => {
            $(assert_eq!(old.$field, new.$field, "{} {name} {}", path.display(), stringify!($field));)+
        };
    }
    compare!(clocks, lets, nodes, hoists, hoisted, checks, konsts, fields, places, default_pars, sample_rate_at);
    compare!(eval_at, time_at, work, late, back, stages, time, out_stage, read_at, bound_at);
    compare!(events, emit, burst, out_per_frame, unticked, complete);
}

fn check(path: &Path, files: &[(String, String)]) -> usize {
    if !files.iter().any(|(_, text)| text.contains("flow")) {
        return 0;
    }
    let files: Vec<_> = files.iter().map(|(name, text)| (name.as_str(), text.as_str())).collect();
    let pkg = crate::tests::pkg(&files);
    let mut a = crate::tests::analyze(&pkg);
    let mut rebuilt = Vec::new();
    for (&id, original) in &a.flows.plans {
        if !original.planned() {
            continue;
        }
        let module = crate::module_of_def(&pkg, &a, id.flow).unwrap();
        // Copy only inputs of the body plan and start with empty output tables.
        let mut f = FlowInfo {
            decl: original.decl.clone(),
            clocks: ClockInfo {
                exprs: original.clocks.exprs.clone(),
                locals: original.clocks.locals.clone(),
                ..Default::default()
            },
            non_rt: original.non_rt.clone(),
            inputs: original.inputs.clone(),
            lets: original.lets.clone(),
            nodes: original.nodes.clone(),
            node_of: original.node_of.clone(),
            modifiers: original.modifiers.clone(),
            roots: original.roots.clone(),
            edges: original.edges.clone(),
            sample_rate_calls: original.sample_rate_calls.clone(),
            sample_tick_calls: original.sample_tick_calls.clone(),
            tilde_matches: original.tilde_matches.clone(),
            store_bindings: original.store_bindings.clone(),
            output: original.output,
            out_stage: original.out_stage,
            derived_port: original.derived_port,
            complete: true,
            ..Default::default()
        };
        for l in &mut f.lets {
            l.stage = Clock::Error;
            l.state = false;
        }
        for n in &mut f.nodes {
            n.saved.clear();
            n.late.clear();
            n.entries.clear();
            n.field = None;
            n.read = Read::Run;
            if let PlanKind::Par { fields, .. } = &mut n.kind {
                fields.clear();
            }
        }
        let diag = build(&a, id.flow, module, &mut f, None);
        assert!(diag.is_none(), "{} {diag:?}", path.display());
        rebuilt.push((id, f));
    }
    // The callees already have their final tables. Close each fresh plan
    // with those callees, without rechecking the declaration paths (E0808).
    a.diagnostics.clear();
    plan::entries::reclose(&pkg, &mut a, &mut rebuilt);
    assert!(a.diagnostics.is_empty(), "{} {:?}", path.display(), a.diagnostics);
    for (id, new) in &rebuilt {
        same(a.plan(*id).unwrap(), new, path, &a.def(id.flow).name);
    }
    rebuilt.len()
}

#[test]
fn rebuilding_from_recorded_clocks_gives_the_same_plan() {
    onsa_diag::stack::run(|| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
        let mut todo = vec![root.clone()];
        let mut plans = 0;
        while let Some(path) = todo.pop() {
            if path.is_dir() && !package_tree::has_manifest(&path).unwrap() {
                for entry in std::fs::read_dir(&path).unwrap() {
                    let p = entry.unwrap().path();
                    if path != root || !matches!(p.file_name().unwrap().to_str(), Some("fuzz" | "review-phase1")) {
                        todo.push(p);
                    }
                }
            } else if path.is_dir() {
                let files = package_tree::onsa_files(&path).unwrap().into_iter().map(|p| {
                    let name = p.with_extension("").to_str().unwrap().replace('/', ".");
                    (name, std::fs::read_to_string(path.join(p)).unwrap())
                });
                plans += check(&path, &files.collect::<Vec<_>>());
            } else if path.extension().is_some_and(|x| x == "onsa") {
                plans += check(&path, &[("main".into(), std::fs::read_to_string(&path).unwrap())]);
            }
        }
        eprintln!("{plans} flow plans compared");
        assert!(plans >= 100);
    });
}
