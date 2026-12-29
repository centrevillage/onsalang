//! Type positions read constants by name (§4.5, K-05). Only the driver
//! knows both analysis and the evaluator of verified Core.

use super::*;
use onsa_core::{InterpRoots, LowerOptions, RootOutcome, SoftFor};
use onsa_diag::{
    Code, Stage,
    hash::{HashMap, HashSet},
};
use onsa_sema::{Analysis, ConstInputs, ConstKey, DefId, Given, Held, Through, def::DefKind};

/// Each new round knows at least one more value. Failure alone leaves
/// every pending read unknown, so the same analysis is already final.
pub(super) fn analyze(
    pkg: &Package,
    std: &Std,
    initial: &ConstInputs,
) -> Result<(Analysis, Vec<Diagnostic>, Option<Span>), InternalError> {
    let mut inputs = initial.clone();
    let mut carried = Vec::new();
    let mut a = onsa_sema::analyze_on_with(pkg, &std.base, &inputs);
    while !a.needs.is_empty() {
        // Keep the order of the reads. The set only tests membership.
        let mut seen = HashSet::default();
        let roots: Vec<_> = a.needs.iter().filter(|n| seen.insert(&n.key)).map(|n| n.key.clone()).collect();
        let held = a.held();
        let mut waiting = Vec::new();
        let outcomes = evaluate(pkg, &a, &roots, &held, &mut carried)?;
        let mut progress = false;
        for (key, outcome) in roots.into_iter().zip(outcomes) {
            let value = match outcome {
                Ok(v) => v,
                // Even a block without keys can be a symptom of a pending
                // read: a diagnostic in that unit cuts off its wait edges.
                // Retry all blocked roots while any value can still change.
                Err(blocked) => {
                    waiting.push((key, blocked));
                    continue;
                }
            };
            progress |= matches!(value, Given::U32(_));
            inputs.values.insert(key, value);
        }
        if !progress {
            if !waiting.is_empty() {
                // No value changed. Failed reads stay unknown, so this
                // analysis now decides which units have real errors.
                cycles(pkg, &a, &held, &waiting, &mut carried);
                inputs.values.extend(waiting.into_iter().map(|(k, _)| (k, Given::Failed)));
            }
            break;
        }
        let next = onsa_sema::analyze_on_with(pkg, &std.base, &inputs);
        debug_assert!(a.defs.same_names(&next.defs));
        a = next;
    }
    let failed = inputs
        .values
        .iter()
        .filter_map(|(k, v)| matches!(v, Given::Failed).then_some(k.def))
        .min()
        .map(|d| a.def(d).span);
    Ok((a, carried, failed))
}

fn evaluate(
    pkg: &Package,
    a: &Analysis,
    roots: &[ConstKey],
    held: &Held,
    carried: &mut Vec<Diagnostic>,
) -> Result<Vec<Result<Given, Vec<DefId>>>, InternalError> {
    let opts = LowerOptions { soft: SoftFor::InterpRoots(InterpRoots::Consts), ..Default::default() };
    let fragment = {
        let _lower = phase(Phase::Lower);
        onsa_core::lower_roots(pkg, a, roots, &opts, held)
    };
    let fragment = match fragment.map_err(LowerError::from) {
        Ok(f) => f,
        Err(LowerError::Internal(e)) => return Err(e),
        Err(LowerError::Diagnostics(ds)) => {
            carried.extend(ds);
            return Ok(vec![Ok(Given::Failed); roots.len()]);
        }
    };
    let mut m = fragment.module;
    let cycles = m.graph.const_cycles(&m, a, pkg);
    let (_, ds, limits, _) = guard_on_stack(|| onsa_interp::consts::evaluate(&mut m, cycles))?;
    carried.extend(ds);
    carried.extend(limits.into_iter().map(|(_, d)| d));
    Ok(fragment
        .roots
        .into_iter()
        .map(|outcome| match outcome {
            RootOutcome::Blocked(defs) => Err(defs),
            RootOutcome::Stopped(ds) => {
                carried.extend(ds);
                Ok(Given::Failed)
            }
            RootOutcome::Lowered(id) => match m.const_u32(id) {
                Some(Ok(n)) => Ok(Given::U32(n)),
                Some(Err(())) => Ok(Given::Failed),
                None => onsa_diag::internal::bug(Some(m.const_(id).span), "a type position needs a U32 constant"),
            },
        })
        .collect())
}

/// Keep the intermediate declarations of each wait edge for the first
/// position and notes. Tarjan on these expanded edges is linear in the
/// graph; a component without an internal wait is no pending cycle.
fn cycles(pkg: &Package, a: &Analysis, held: &Held, waiting: &[(ConstKey, Vec<DefId>)], carried: &mut Vec<Diagnostic>) {
    let base = a.defs.len();
    let mut adj = vec![Vec::new(); base + waiting.len()];
    let mut points = HashMap::default();
    for (i, (k, blocked)) in waiting.iter().enumerate() {
        if !blocked.iter().all(|d| held.waiting.contains(d)) {
            continue;
        }
        points.insert(k, base + i);
        adj[base + i].extend(blocked.iter().map(|d| d.0 as usize));
    }
    for (d, via) in &held.via {
        adj[d.0 as usize].extend(via.iter().map(|v| v.0 as usize));
    }
    let mut reads = Vec::new();
    // Errors can cut an inherited wait, but never a direct read.
    for n in &a.needs {
        if let Some(&p) = points.get(&n.key) {
            adj[n.by.0 as usize].push(p);
            reads.push((n, p));
        }
    }
    let (comp, _) = onsa_sema::cyclic(&adj);
    let mut groups = vec![None; adj.len()];
    for (n, p) in reads {
        if comp[p] == comp[n.by.0 as usize] {
            *groups[comp[p]].get_or_insert(false) |= n.through == Through::Declaration;
        }
    }
    let flat = onsa_sema::flatten(pkg);
    let mut members = vec![Vec::new(); adj.len()];
    for (p, &c) in comp.iter().enumerate() {
        if groups[c].is_some() {
            members[c].push(if p < base { DefId(p as u32) } else { waiting[p - base].0.def });
        }
    }
    for (group, mut ids) in groups.into_iter().zip(members) {
        let Some(declared) = group else { continue };
        ids.sort_unstable();
        ids.dedup();
        let (decls, via): (Vec<_>, Vec<_>) =
            ids.into_iter().partition(|&d| !matches!(a.def(d).kind, DefKind::Fn(_) | DefKind::Flow(_)));
        // S-1350: a function on the way does not change E0311.
        let (code, what) = if declared { (Code::E0311, "cyclic type, §4.4") } else { onsa_sema::CONST_CYCLE };
        let (_, mut d) = onsa_sema::cycle_diagnostic((a, &flat), (Stage::Build, code, what), decls, None);
        for f in via {
            d = d.with_note(a.def(f).name_span, format!("the cycle goes through `{}`", a.shown_name(f)));
        }
        carried.push(d);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn analyze_count(src: &str) -> (Analyzed, u32) {
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let (result, times) = onsa_diag::timing::record(|| analyze_loaded(&mut loaded));
        (result.unwrap(), times.phases.iter().find(|p| p.0 == Phase::Signatures).unwrap().2)
    }

    #[test]
    fn only_a_part_untaken_in_every_replica_replans_the_flow() {
        for (condition, rounds) in [("i > 9", 2), ("i == 0", 1)] {
            let src = format!(
                "flow acc(x: I32 at sample) -> I32 at sample {{ x + prev~(x) }}
pub flow f(x: I32 at sample) -> I32 at sample {{
  let y = par i in 0 ..< 2 {{ if {condition} {{ acc~(x) }} else {{ x }} }}
  y[0] + y[1]
}}\n"
            );
            let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
            let (result, times) = onsa_diag::timing::record(|| check_loaded(&mut loaded));
            let ds = result.unwrap().diagnostics;
            assert!(ds.is_empty(), "{ds:?}");
            assert_eq!(times.phases.iter().find(|p| p.0 == Phase::Signatures).unwrap().2, rounds, "{condition}");
        }
    }

    #[test]
    fn the_limit_returns_the_whole_expression_but_only_one_fold_leaf_is_unknown() {
        let src = "const ZERO: I32 = 0
fn dive(n: U32) -> U32 { if n == 0 { 0 } else { 1 + dive(n - 1) } }
flow add(x: F32 at sample, g: I32 at param) -> F32 at sample { x + F32.from(g) }
pub flow f(x: F32 at sample) -> F32 at sample {
  if dive(300) > 0 && 1 == 2 { add~(x, 1 / ZERO) } else { x }
}
pub flow whole(x: U32 at sample) -> U32 at sample { x + (dive(300) + 1 / 0) }
";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let (result, times) = onsa_diag::timing::record(|| check_loaded(&mut loaded));
        let ds = result.unwrap().diagnostics;
        assert!(ds.is_empty(), "{ds:?}");
        // First return dive to init, then remove the never-taken call to add.
        assert_eq!(times.phases.iter().find(|p| p.0 == Phase::Signatures).unwrap().2, 3);
    }

    #[test]
    fn two_levels_take_three_rounds() {
        let (a, rounds) = analyze_count(
            "const A: U32 = 2 + 2\n\
             fn f() -> U32 {\n  let x: [F32; A] = [0.0; 4]\n  x.len()\n}\n\
             const B: U32 = f() + 1\ntype Five = [F32; B]\n",
        );
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        assert_eq!(rounds, 3);
        let m = lower_evaluated(&a, Purpose::Check).unwrap();
        assert_eq!(m.given.values().copied().collect::<Vec<_>>(), [4, 5]);
    }

    #[test]
    fn a_default_and_an_impl_argument_can_block_during_lowering() {
        let (a, rounds) = analyze_count(
            "const A: U32 = 2 + 2\n\
             fn f() -> U32 {\n  let x: [F32; A] = [0.0; 4]\n  x.len()\n}\n\
             struct S: Default { k: U32 = f() }\nconst B: U32 = S.default().k\ntype X = [F32; B]\n\
             struct Pad { data: [F32; A] }\nstruct Rg[T, const N: U32] { a: [T; N] }\n\
             impl[T, const N: U32] Rg[T, N] {\n  const D: U32 = N + 1\n}\n\
             type P = Rg[Pad, 4]\ntype Y = [F32; P.D]\n",
        );
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        assert_eq!(rounds, 3);
    }

    #[test]
    fn a_declared_type_changes_the_cycle_and_failures_alone_need_no_retry() {
        for (src, code) in [
            ("const K: [F32; N] = [0.0; 4]\nconst N: U32 = f()\nfn f() -> U32 { K.len() }\n", Code::E0311),
            ("const N: U32 = f()\nfn f() -> U32 {\n  let x: [F32; N] = [0.0; 4]\n  x.len()\n}\n", Code::E0312),
        ] {
            let (a, rounds) = analyze_count(src);
            assert_eq!(rounds, 1);
            assert_eq!(a.diagnostics.len(), 1);
            let d = &a.diagnostics[0];
            assert_eq!((d.stage, d.code, d.span.start), (Stage::Build, code, 6));
            assert!(d.notes.iter().any(|n| n.message.contains("`f`")));
        }
    }
}
