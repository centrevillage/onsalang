//! The builds of a case's targets and the host sequences on them.

use std::collections::BTreeSet;
use std::path::Path;
use std::sync::Arc;

use onsa_diag::{Diagnostic, FileId};
use onsa_driver::{Analyzed, BuildError, Loaded};

use crate::Expected;
use crate::case::{self, Case, Setup};
use crate::fragment::GoldenKind;
use crate::golden::{self, Update};

use super::markers::{compare, compare_in};
use super::{Built, CaseRun, Problem, Stage, StageFailure, Stages, stage_problem};

/// A host sequence that did not run, for a reason of the whole case.
pub(super) fn host_not_run(run: &mut CaseRun, h: &crate::host::Seq, why: &str) {
    run.problems.push(Problem::Failed(format!("host \"{}\" did not run: {why}", h.name)));
    run.hosts.push(crate::host::SeqResult {
        name: h.name.clone(),
        target: h.target.clone(),
        outcome: crate::host::Outcome::NotRun(why.into()),
    });
}

/// Run the host sequences on the builds of their targets (K-14).
pub(super) fn run_hosts(run: &mut CaseRun, seqs: &[crate::host::Seq]) {
    let mut targets: Vec<&str> = Vec::new();
    for s in seqs {
        if !targets.contains(&s.target.as_str()) {
            targets.push(&s.target);
        }
    }
    for target in targets {
        let mine: Vec<&crate::host::Seq> = seqs.iter().filter(|s| s.target == target).collect();
        let Some(built) = run.builds.iter().find(|b| b.target == target).cloned() else {
            for h in mine {
                host_not_run(run, h, &format!("target `{target}` did not build"));
            }
            continue;
        };
        let r = crate::host::run_target(target, &mine, &built.output);
        run.problems.extend(r.case_errors.into_iter().map(Problem::Case));
        run.problems.extend(r.failures.into_iter().map(Problem::Failed));
        run.problems.extend(r.harness.into_iter().map(Problem::Harness));
        run.notes.extend(r.notes);
        for res in r.results {
            let seq = mine.iter().find(|s| s.name == res.name);
            match &res.outcome {
                crate::host::Outcome::Passed { .. } => {}
                crate::host::Outcome::Failed(m) => run.problems.push(Problem::Host {
                    name: res.name.clone(),
                    message: format!(
                        "host \"{}\" (line {}, target {target}, {}):\n  {}",
                        res.name,
                        seq.map_or(0, |s| s.line),
                        seq.map_or_else(String::new, |s| s.callee()),
                        m.replace('\n', "\n  ")
                    ),
                }),
                crate::host::Outcome::NotRun(why) => {
                    run.problems.push(Problem::Failed(format!("host \"{}\" did not run: {why}", res.name)))
                }
            }
            run.hosts.push(res);
        }
    }
}

/// What the builds of a case share.
pub(super) struct BuildCtx<'a> {
    pub(super) stages: &'a Stages,
    pub(super) root: &'a Path,
    pub(super) case: &'a Case,
    pub(super) setup: &'a Setup,
    pub(super) loaded: &'a Loaded,
    pub(super) analyzed: &'a Analyzed,
    pub(super) markers: &'a [(FileId, Expected)],
}

/// Build one target, compare its diagnostics with the markers that apply to
/// it, and check what it produced. `Some`: the manifest's diagnostics the
/// build reports after the check of the sources (`prefix`, S-832), whose
/// candidates the caller checks (`fix_contract::check_build`).
pub(super) fn build_target(
    ctx: &BuildCtx<'_>,
    target: &str,
    update: Update,
    run: &mut CaseRun,
) -> Option<Vec<Diagnostic>> {
    let BuildCtx { stages, root, case, setup, loaded, analyzed, markers } = *ctx;
    let t = &setup.test;
    let expected: Vec<(FileId, Expected)> = markers
        .iter()
        .filter(|(_, m)| m.targets.as_ref().is_none_or(|ts| ts.iter().any(|x| x == target)))
        .cloned()
        .collect();
    if !expected.is_empty() && (t.golden.contains(&GoldenKind::C) || t.conformance) {
        run.problems.push(Problem::Case(format!(
            "target `{target}` expects build diagnostics, but the case declares its golden C or conformance"
        )));
    }
    if !expected.is_empty() && t.host.iter().any(|h| h.target == target) {
        run.problems.push(Problem::Case(format!(
            "target `{target}` expects build diagnostics, but host sequences run on it ([[test.host]])"
        )));
    }
    let out = match (stages.build)(loaded, analyzed, target) {
        Ok(out) => {
            compare(run, &loaded.sources, &expected, &[], Stage::Build, Some(target));
            out
        }
        // The markers `#~` of the target's values are compared with its manifest's (`tests/README.md`).
        // Those of the manifest after the sources: the case checks their candidates.
        Err(BuildError::Manifest { diagnostics, after_sources: true, .. }) => {
            compare_in(run, &loaded.sources, &expected, &diagnostics, Stage::Build, Some(target), loaded.toml_file());
            return Some(diagnostics);
        }
        Err(BuildError::Diagnostics { diagnostics, sources } | BuildError::Manifest { diagnostics, sources, .. }) => {
            compare_in(run, &loaded.sources, &expected, &diagnostics, Stage::Build, Some(target), loaded.toml_file());
            run.problems.extend(crate::fix_contract::unchecked(&sources, &diagnostics));
            return None;
        }
        Err(error) => {
            run.problems.push(stage_problem(&loaded.sources, StageFailure::Build { target, error: &error }));
            return None;
        }
    };
    // The build of a `wasm-worklet` has no C to check (§14.4); `tests/wasm.rs` runs the modules.
    if !expected.is_empty() || out.settings.kind == onsa_driver::manifest::table::WASM {
        return None;
    }
    if t.golden.contains(&GoldenKind::C) {
        let [c, h] = golden::c_paths(&case.name, target);
        let [(_, header)] = out.unit.headers.as_slice() else {
            run.problems.push(Problem::Case(format!("golden C needs one package header for target `{target}`")));
            return None;
        };
        for (rel, actual) in [(c, &out.unit.source), (h, header)] {
            if let Some(p) = golden::compare(root, &rel, actual, update) {
                run.problems.push(Problem::Failed(p));
            }
        }
    }
    run.builds.push(Built {
        target: target.to_string(),
        output: Arc::new(out),
        conformance: t.conformance,
        wasm: None,
    });
    None
}

/// The diagnostics of the manifest of the build of `target` (its values),
/// which stop it before the sources (§18.1), against the `#~` that name it:
/// the build of a case whose check reports goes no further.
pub(super) fn manifest_of_target(run: &mut CaseRun, loaded: &Loaded, markers: &[(FileId, Expected)], target: &str) {
    let expected: Vec<(FileId, Expected)> =
        markers.iter().filter(|(_, m)| m.targets.iter().flatten().any(|x| x == target)).cloned().collect();
    let actual = match onsa_driver::resolve_target(loaded, target) {
        Ok(_) => Vec::new(),
        Err(BuildError::Manifest { diagnostics, .. }) => diagnostics,
        Err(error) => {
            return run.problems.push(stage_problem(&loaded.sources, StageFailure::Build { target, error: &error }));
        }
    };
    compare_in(run, &loaded.sources, &expected, &actual, Stage::Build, Some(target), loaded.toml_file());
}

/// `conformance = true` covers every `pub flow` of the case: each has
/// `@export`, and there is one.
pub(super) fn conformance_scope(run: &mut CaseRun, analyzed: &Analyzed) {
    let a = &analyzed.analysis;
    if !a.exports.iter().any(|&d| a.def(d).as_flow().is_some()) {
        run.problems.push(Problem::Case("`conformance` needs a flow with `@export`".into()));
        return;
    }
    let exported: BTreeSet<_> = a.exports.iter().copied().collect();
    for (id, d) in a.own_defs() {
        if matches!(d.kind, onsa_sema::def::DefKind::Flow(_))
            && d.vis == onsa_syntax::ast::Vis::Pub
            && d.owner.is_none()
            && !exported.contains(&id)
        {
            let name = a.qualified_name(id);
            run.problems
                .push(Problem::Case(format!("`conformance` covers every `pub flow`, but `{name}` has no `@export`")));
        }
    }
}

/// Where each source file of the case is on disk (in the order of `loaded.modules`).
pub(super) fn disk_files(
    root: &Path,
    case: &Case,
    setup: &Setup,
    loaded: &Loaded,
) -> Vec<(FileId, std::path::PathBuf)> {
    loaded
        .modules
        .iter()
        .zip(&setup.input.files)
        .map(|((file, _), f)| {
            let p = match case.kind {
                case::CaseKind::File => root.join(&case.path),
                case::CaseKind::Package => root.join(&case.path).join(&f.path),
            };
            (*file, p)
        })
        .collect()
}
