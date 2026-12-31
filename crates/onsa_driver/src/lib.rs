//! Pipeline driver: loads a package (S-11), embeds `std` (D-07), and runs
//! parse -> analyze. Each milestone adds a stage (`history/implementation-tasks.md` §4).
//!
//! Every public stage function runs in [`guard`]: a panic or another failure
//! of the compiler comes back as an [`InternalError`] (S-67), never as a
//! diagnostic, whatever the command. The diagnostics a command reports are
//! reduced in one place, [`reduce`] (S-59).

mod audition;
pub mod backends;
pub mod build;
pub mod copies;
mod file_commands;
pub mod flow_plan;
pub mod flows;
pub mod graph;
mod input;
pub mod interface;
pub mod internal;
pub mod manifest;
mod platform;
mod plugin;
pub mod reduce;
mod rounds;
mod statemap;
mod testing;
pub mod verify;
mod wasm;

pub use audition::{Audition, AuditionForm, Probe, audition, audition_module, audition_with_probes, probe_loaded};
pub use build::{
    BuildError, BuildOptions, BuildOutput, BuildReport, Harness, ResolvedTarget, TargetSettings, build, build_analyzed,
    build_resolved, resolve_target,
};
pub use file_commands::{AstDiff, Formatted, cst_dump, diff_ast, format_file, levels_dump, parse_only};
pub use flow_plan::flow_plan;
pub use graph::{GraphError, graph};
pub use input::{
    DocumentTree, Loaded, ManifestForm, ManifestSource, PackageInput, SourceFile, Takes, load, module_path,
    overlay_path, read_input, read_overlay, read_package_input, read_sources, read_tree, slash_path, tree_file,
};
pub use interface::{Interface, checked_interface, render_json, render_text};
pub use internal::{InternalError, Origin, command_error, guard, guard_on_stack};
pub use manifest::{Manifest, ManifestExport, ManifestMemory, ManifestPackage, ManifestRead, ManifestTarget, Spanned};
pub use platform::{FpArch, Platform, host_triple, platform};
pub use statemap::{StateCopy, StateMap, state_map};
pub use testing::against::{self, AgainstOptions, AgainstReport, AgainstRun, run_against};
pub use testing::default_params;
pub use testing::{FlowOutcome, TestFailure, TestOptions, TestOutcome, TestReport, TestRun, TestStatus, run_tests};
pub use verify::{CoreStage, LowerError, VerifyFailure, verify_core};

use std::sync::{Arc, Mutex, OnceLock};

use onsa_diag::timing::{Phase, phase};
use onsa_diag::{Diagnostic, FileId, SharedFiles, SourceMap, Span, Stage};
use onsa_sema::{Module, Package, parse_file};

/// The embedded standard library: its package name, version and modules
/// (generated from `std/`, R-80 (4)).
pub use onsa_sema::{STD_PACKAGE, STD_VERSION, StdModule, std_modules};

/// What a command found: the exit code (spec §18.2, S-56). One table for
/// every command.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// 0: success.
    Ok,
    /// 1: the command worked and found problems (diagnostics, unformatted
    /// files, differences, failed tests).
    Problems,
    /// 2: the command could not work (usage, input and output, `onsa.toml`,
    /// the syntax diagnostics of `fmt` and `diff --ast`).
    CannotWork,
    /// 101: an internal error (S-67): a bug of the compiler.
    Internal,
}

impl Outcome {
    /// The outcome of the diagnostics a command reports (§18.2): one that
    /// points into `onsa.toml` (`Stage::Manifest`) is 2, the others 1.
    pub fn of(diagnostics: &[Diagnostic]) -> Outcome {
        if diagnostics.iter().any(|d| d.stage == Stage::Manifest) {
            Outcome::CannotWork
        } else if diagnostics.is_empty() {
            Outcome::Ok
        } else {
            Outcome::Problems
        }
    }

    pub fn code(self) -> u8 {
        match self {
            Outcome::Ok => 0,
            Outcome::Problems => 1,
            Outcome::CannotWork => 2,
            Outcome::Internal => 101,
        }
    }
}

/// Result of `onsa check`: diagnostics only (no artifacts).
#[derive(Debug, Default)]
pub struct CheckResult {
    pub diagnostics: Vec<Diagnostic>,
    /// Errors in other files omitted by a file argument (§15.1).
    pub omitted_errors: usize,
}

/// What `onsa --version` shows after `onsa `: the compiler's version and, on
/// its own line, the embedded std's: two lines, `onsa <version>` and
/// `std <version>` (spec §15.3, §18.2, S-160, S-626).
pub static VERSION: std::sync::LazyLock<String> =
    std::sync::LazyLock::new(|| format!("{}\nstd {}", env!("CARGO_PKG_VERSION"), STD_VERSION));

impl CheckResult {
    pub fn note(&self) -> Option<String> {
        let n = self.omitted_errors;
        (n > 0).then(|| {
            let errors = if n == 1 { "error" } else { "errors" };
            format!("omitted {n} {errors} in other files. Run `onsa check` on the package directory for details.")
        })
    }
}

/// FNV-1a with 64 bits.
pub(crate) fn fnv1a(bytes: impl Iterator<Item = u8>) -> u64 {
    bytes.fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3))
}

/// What the build made of the embedded std (`build.rs`, W5-19).
const EMBEDDED: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/std_base.bin"));

/// The embedded std made once in the process (X-20 E (i)): its files are the
/// same [`SharedFiles`] in every check, so its modules, made with their ids,
/// are valid in each. With it, its analysis alone, which every check
/// continues (W5-18). Both are read back from what the build made, with no
/// tree in the modules; when std has a diagnostic the build says so, and they
/// are made here. The time is counted in the phases of the check that makes
/// them, the first of the process.
struct Std {
    files: SharedFiles,
    package: Arc<Package>,
    base: Mutex<onsa_sema::Base>,
}

// Shared by the threads of a process (the tests check on many).
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<Std>()
};

impl Std {
    /// The std of `embedded`, the bytes of a build, which the AST of a
    /// module is read back from when first read.
    fn new(embedded: &'static [u8]) -> Std {
        let files = onsa_sema::std_files();
        let (package, base) = onsa_sema::read_std(embedded).unwrap_or_else(|| onsa_sema::fresh_std(&files));
        Std { files, package, base: Mutex::new(base) }
    }

    /// The package, its files attached to `sources`.
    fn attach(&self, sources: &mut SourceMap) -> Arc<Package> {
        sources.share(&self.files);
        self.package.clone()
    }
}

/// [`Std`], made by the first check of the process. A panic while it is made
/// leaves it unmade (`OnceLock`): the next check makes it again.
fn std_parsed() -> &'static Std {
    static STD: OnceLock<Std> = OnceLock::new();
    STD.get_or_init(|| Std::new(EMBEDDED))
}

/// The std of every check ([`std_parsed`]), its files attached to `sources`.
#[cfg(test)]
fn std_package(sources: &mut SourceMap) -> Arc<Package> {
    std_parsed().attach(sources)
}

/// The dependency graph of a package, made once (R-88 (1), design 3.3): the
/// user's package with the embedded std as its implicit dependency (§15.3).
/// The std is one shared value however many packages depend on it.
/// `[dependencies]` is not read here (the pin of std and the other
/// dependencies are the manifest check's, W4-02). The caller makes `std`
/// once and passes it to every package of the graph, so that `flatten`
/// lists it once (it compares the `Arc`s).
fn package_graph(name: &str, modules: Vec<Module>, std: &Arc<Package>) -> Package {
    Package::new(name, modules, vec![std.clone()])
}

/// Check a loaded package (`onsa check`): its diagnostics and those
/// of lowering independent units to Core ([`check_analyzed_with`], S-224).
/// `std` is attached to `sources`. With a file passed inside the package
/// (`focus`), the whole package is checked and lowered and only the
/// diagnostics of that file are kept (§15.1: `check` and the LSP; S-159).
pub fn check_loaded(loaded: &mut Loaded) -> Result<CheckResult, InternalError> {
    Ok(check_with_analysis(loaded)?.1)
}

/// The same file selection and omitted count as [`check_loaded`], keeping the analysis for the IDE.
pub fn check_with_analysis(loaded: &mut Loaded) -> Result<(Analyzed, CheckResult), InternalError> {
    let (analyzed, checked) = checked_loaded(loaded, Purpose::Check)?;
    let mut diagnostics = checked.diagnostics;
    let total = diagnostics.len();
    if let Some(focus) = loaded.focus {
        diagnostics.retain(|d| d.span.file == focus);
    }
    Ok((analyzed, CheckResult { omitted_errors: total - diagnostics.len(), diagnostics }))
}

pub fn checked_loaded(loaded: &mut Loaded, purpose: Purpose<'_>) -> Result<(Analyzed, Checked), InternalError> {
    let analyzed = analyze_loaded(loaded)?;
    let mut checked = check_analyzed_with(loaded, &analyzed, |a| lower_for_check(a, purpose))?;
    Ok((checked.revised.take().map_or(analyzed, |a| *a), checked))
}

/// What `onsa check` makes of an analysis (S-224, [`check_analyzed_with`]).
pub struct Checked {
    revised: Option<Box<Analyzed>>,
    diagnostics: Vec<Diagnostic>,
    // With diagnostics only the interface may read the independent constants.
    module: Option<Box<onsa_core::Module>>,
}

impl Checked {
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    pub fn core(&self) -> Option<&onsa_core::Module> {
        self.module.as_deref().filter(|_| self.diagnostics.is_empty())
    }

    pub fn into_core(self) -> Result<onsa_core::Module, Vec<Diagnostic>> {
        match self.module {
            Some(m) if self.diagnostics.is_empty() => Ok(*m),
            _ => Err(self.diagnostics),
        }
    }
}

/// Check through `lower` (the runner's self-tests give their own).
/// Only a complete package can proceed beyond this stage (S-1362).
pub fn check_analyzed_with(
    loaded: &Loaded,
    analyzed: &Analyzed,
    lower: impl FnOnce(&Analyzed) -> Result<Checked, LowerError>,
) -> Result<Checked, InternalError> {
    let mut checked = match lower(analyzed) {
        Ok(c) => c,
        Err(LowerError::Diagnostics(diagnostics)) => Checked { diagnostics, module: None, revised: None },
        Err(LowerError::Internal(e)) => return Err(e),
    };
    if checked.diagnostics.is_empty() {
        checked.diagnostics = build::after_sources(loaded.manifest(), analyzed, false);
    }
    if !checked.diagnostics.is_empty() {
        guard(|| debug_contract(&loaded.sources, &checked.diagnostics, loaded.toml_file()))?;
    }
    Ok(checked)
}

/// A checked package with its analysis, for the stages after `check`
/// (Core lowering, interpretation, backends).
#[derive(Debug)]
pub struct Analyzed {
    pub pkg: Arc<Package>,
    paths: Vec<(Diagnostic, Vec<String>)>,
    flows: Vec<manifest::plugin::PluginFlow>,
    pub analysis: onsa_sema::Analysis,
    /// Start of diagnostics carried from the type-position rounds.
    carried_start: usize,
    /// One diagnostic for each unit (spec §18.1, [`reduce::per_unit`]).
    pub diagnostics: Vec<Diagnostic>,
    /// For each of `diagnostics`, its unit in `units`.
    pub diagnostic_units: Vec<Option<usize>>,
    /// The units of the package's files (`onsa_syntax::units`), in one table.
    pub units: Vec<reduce::Unit>,
    /// The declaration each `[[plugin]]` names, in order (S-718, S-641).
    /// After the manifest checks, each names an exported flow.
    pub plugin_flows: Vec<Option<onsa_sema::DefId>>,
}

impl Analyzed {
    /// The units (of `units`) whose check depends on what the check did not
    /// read ([`onsa_sema::Analysis::unread_users`]): fixing the cause can
    /// show an error they held back. Computed when asked (the tests of the
    /// fix candidates ask; no command does).
    pub fn unread_units(&self) -> std::collections::BTreeSet<usize> {
        let files: Vec<FileId> = self.pkg.modules.iter().map(|m| m.file).collect();
        let spans = self.analysis.unread_users(&self.pkg, &files);
        reduce::units_of(self.pkg.modules.iter().map(|m| (m.file, &m.parsed.units)), &spans)
    }
}

/// Parse and analyze a loaded package, keeping the analysis (`std` is
/// attached to `sources`), with the diagnostics of its paths
/// ([`Loaded::input_diagnostics`]).
/// A package whose manifest has diagnostics is not analyzed: the command
/// stops on them first (§18.1), and one that did not is an internal error.
pub fn analyze_loaded(loaded: &mut Loaded) -> Result<Analyzed, InternalError> {
    analyze_loaded_on(loaded, std_parsed(), false)
}

/// Only position queries can read the partial analysis. Its diagnostics
/// are not those of the ordinary check (§18.1), and never leave the driver.
pub struct Positions(Analyzed);

pub fn analyze_positions(loaded: &mut Loaded) -> Result<Positions, InternalError> {
    analyze_loaded_on(loaded, std_parsed(), true).map(Positions)
}

impl Positions {
    pub fn definition_at(&self, file: FileId, offset: u32) -> Option<Span> {
        self.0.analysis.definition_at(&self.0.pkg, file, offset)
    }

    pub fn hover(&self, sources: &SourceMap, file: FileId, offset: u32) -> Option<(Span, String)> {
        interface::hover(sources, &self.0, file, offset)
    }
}

/// [`analyze_loaded`] on `std` (the tests give theirs).
fn analyze_loaded_on(loaded: &mut Loaded, std: &Std, recover: bool) -> Result<Analyzed, InternalError> {
    let modules = loaded.modules.clone();
    let name = loaded.name.clone();
    let paths = guard(|| {
        if let Some(d) = loaded.manifest_diagnostics().first() {
            onsa_diag::internal::bug(Some(d.span), "the manifest has diagnostics, and they did not stop the command");
        }
        loaded.input_diagnostics()
    })?;
    let flows = loaded.manifest.iter().flat_map(|m| {
        let at = |f: &Spanned<String>| Span::new(m.file, f.span.start as u32, f.span.end as u32);
        m.manifest.plugins.iter().map(move |p| (p.flow.value.clone(), at(&p.flow)))
    });
    analyze(&mut loaded.sources, std, &name, &modules, paths, &flows.collect::<Vec<_>>(), recover)
}

/// The package of the user's modules, parsed, on `std`.
fn user_package(
    sources: &mut SourceMap,
    std: &Std,
    name: &str,
    modules: &[(FileId, Vec<String>)],
    recover: bool,
) -> Package {
    let user_modules: Vec<Module> = modules
        .iter()
        .map(|(file, path)| {
            let text = sources.file(*file).text().to_string();
            let parsed = onsa_sema::parse_file_with(*file, &text, recover);
            Module::new(path.clone(), *file, text, parsed)
        })
        .collect();
    let std = std.attach(sources);
    package_graph(name, user_modules, &std)
}

/// The analysis of a package. `paths`, the diagnostics of the input's paths
/// (with the module path each names), are outside every unit: each is
/// reported (§2.3). `flows` are the paths of the `[[plugin]]` (S-718).
fn analyze(
    sources: &mut SourceMap,
    std: &Std,
    name: &str,
    modules: &[(FileId, Vec<String>)],
    paths: Vec<(Diagnostic, Vec<String>)>,
    flows: &[manifest::plugin::PluginFlow],
    recover: bool,
) -> Result<Analyzed, InternalError> {
    guard(|| {
        let pkg = user_package(sources, std, name, modules, recover);
        let a = analyze_package(Arc::new(pkg), std, paths, flows.to_vec(), &Default::default())?;
        debug_contract(sources, &a.diagnostics, None);
        Ok(a)
    })?
}

fn analyze_package(
    pkg: Arc<Package>,
    std: &Std,
    original: Vec<(Diagnostic, Vec<String>)>,
    flows: Vec<manifest::plugin::PluginFlow>,
    inputs: &onsa_sema::ConstInputs,
) -> Result<Analyzed, InternalError> {
    guard(|| {
        let mut paths = original.clone();
        let (analysis, carried, failed_root) = rounds::analyze(&pkg, std, inputs)?;
        let _report = phase(Phase::Report);
        let mut all: Vec<Diagnostic> = pkg.modules.iter().flat_map(|m| m.parsed.diagnostics.iter().cloned()).collect();
        all.extend(analysis.diagnostics.iter().cloned());
        let files = pkg.modules.iter().map(|m| (m.file, &m.parsed.units));
        let reduce::Reduced { mut diagnostics, mut diagnostic_units, units } = reduce::per_unit(files, all);
        let plugin_flows = manifest::plugin::resolve(&analysis, &flows);
        manifest::plugin::note_named(&analysis, &pkg, &flows, &plugin_flows, &mut diagnostics, &mut paths);
        // The candidates of the E0320 the check reports alone (R-305).
        onsa_sema::rename_fixes(&pkg, &analysis, &mut diagnostics);
        let paths = paths.into_iter().map(|(d, _)| d).chain(analysis.path_diagnostics.iter().cloned());
        let paths: Vec<Diagnostic> = paths.collect();
        diagnostic_units.extend(paths.iter().map(|_| None));
        diagnostics.extend(paths);
        let carried_start = diagnostics.len();
        diagnostics.extend(reduce::exact(carried));
        diagnostic_units.resize(diagnostics.len(), None);
        if failed_root.is_some() && diagnostics.is_empty() {
            onsa_diag::internal::bug(failed_root, "a failed constant without a diagnostic");
        }
        fill_found_with(&mut diagnostics, |file| package_text(&pkg, file));
        Ok(Analyzed {
            pkg,
            analysis,
            diagnostics,
            diagnostic_units,
            units,
            plugin_flows,
            carried_start,
            paths: original,
            flows,
        })
    })?
}

/// The command determines the interpreter's roots and the target layout.
#[derive(Clone, Copy)]
pub enum Purpose<'a> {
    Check,
    Test,
    /// Tests and all exported flows, before selection (§18.2).
    TestFlows,
    /// The other arm of the test runner's comparison of normalization.
    TestUnnormalized,
    /// Interpret flows without building for a target.
    Flows,
    Build(&'a TargetSettings, onsa_core::InterpRoots),
    /// Export one flow, optionally keeping named signals for probes.
    Audition(&'a TargetSettings, onsa_sema::DefId, bool),
    Interface,
    Dump,
}

/// Lower and verify, then evaluate every constant before running any
/// tests or passing the module to a backend (§6.6, §18.2).
pub fn lower_evaluated(analyzed: &Analyzed, purpose: Purpose<'_>) -> Result<onsa_core::Module, LowerError> {
    lower_for_check(analyzed, purpose)?.into_core().map_err(LowerError::Diagnostics)
}

/// Keep evaluated roots for the interface even if unrelated units failed to lower.
pub fn lower_for_check(analyzed: &Analyzed, purpose: Purpose<'_>) -> Result<Checked, LowerError> {
    // §11.3. Discard the entire provisional plan, including its diagnostics.
    // Each retry adds at least one source expression, independent of replicas.
    let mut revised: Option<Box<Analyzed>> = None;
    let mut inputs = onsa_sema::ConstInputs::default();
    loop {
        let a = revised.as_deref().unwrap_or(analyzed);
        let before = (inputs.fallen.len(), inputs.never.len());
        let result = lower_round(a, purpose, &mut inputs);
        if before == (inputs.fallen.len(), inputs.never.len()) {
            let mut checked = match result {
                Err(LowerError::Diagnostics(diagnostics))
                    if revised.is_some() && !matches!(purpose, Purpose::Build(..)) =>
                {
                    Checked { diagnostics, module: None, revised: None }
                }
                other => other?,
            };
            checked.revised = revised;
            return Ok(checked);
        }
        result?;
        revised =
            Some(Box::new(analyze_package(a.pkg.clone(), std_parsed(), a.paths.clone(), a.flows.clone(), &inputs)?));
    }
}

fn lower_round(
    analyzed: &Analyzed,
    purpose: Purpose<'_>,
    inputs: &mut onsa_sema::ConstInputs,
) -> Result<Checked, LowerError> {
    use onsa_core::{InterpRoots, LowerOptions, SoftFor};
    let roots = match purpose {
        Purpose::Test | Purpose::TestUnnormalized => InterpRoots::ConstsAndTests,
        Purpose::TestFlows => InterpRoots::ConstsTestsAndExports,
        Purpose::Flows => InterpRoots::ConstsAndFlows,
        Purpose::Build(_, roots) => roots,
        Purpose::Audition(s, _, _) if s.kind == manifest::table::WASM => InterpRoots::ConstsAndExports,
        _ => InterpRoots::Consts,
    };
    let opts = LowerOptions {
        entry: match purpose {
            Purpose::Audition(_, id, _) => Some(id),
            _ => None,
        },
        soft: SoftFor::InterpRoots(roots),
        probes: matches!(purpose, Purpose::Audition(_, _, true)),
        skip_normalize: matches!(purpose, Purpose::TestUnnormalized),
        ..Default::default()
    };
    use onsa_core::target::Target;
    let target = match purpose {
        Purpose::Build(s, _) | Purpose::Audition(s, _, _) => s.layout_target(),
        _ => Target::UNSELECTED,
    };
    if opts.probes && target.bulk {
        let span = analyzed.analysis.def(opts.entry.unwrap()).name_span;
        return Err(InternalError::lowering(span, "probes with bulk memory".into()).into());
    }
    let failed = !analyzed.diagnostics.is_empty();
    let mut saved = None;
    let before = inputs.fallen.len();
    let mut result = lower_and_evaluate(analyzed, &opts, &target, failed, &mut saved, inputs);
    if let (Ok(m), Purpose::Build(s, _)) = (&mut result, purpose)
        && s.kind == manifest::table::WASM
    {
        m.exports.strip_panic_messages = !s.panic_messages;
    }
    if !failed || inputs.fallen.len() != before {
        return match result {
            Ok(m) => Ok(Checked { revised: None, diagnostics: Vec::new(), module: Some(Box::new(m)) }),
            Err(LowerError::Diagnostics(diagnostics)) => Ok(Checked { revised: None, diagnostics, module: saved }),
            Err(e) => Err(e),
        };
    }
    // Keep per-unit diagnostics and their order. Only the diagnostics
    // carried from earlier rounds can recur in the final lowering.
    let mut diagnostics = analyzed.diagnostics.clone();
    match result {
        Err(LowerError::Internal(e)) => return Err(LowerError::Internal(e)),
        Err(LowerError::Diagnostics(ds)) => {
            let mut carried = diagnostics.split_off(analyzed.carried_start);
            carried.extend(ds);
            diagnostics.extend(reduce::exact(carried));
        }
        Ok(_) => {}
    }
    Err(LowerError::Diagnostics(diagnostics))
}

fn lower_and_evaluate(
    analyzed: &Analyzed,
    opts: &onsa_core::LowerOptions,
    target: &onsa_core::target::Target,
    partial: bool,
    saved: &mut Option<Box<onsa_core::Module>>,
    inputs: &mut onsa_sema::ConstInputs,
) -> Result<onsa_core::Module, LowerError> {
    let mut diagnostics = Vec::new();
    let mut module = lower_selected(analyzed, opts, partial, Some(&mut diagnostics))?;
    let pkg = &analyzed.pkg;
    let defs = &analyzed.analysis.defs;
    let shapes = &analyzed.analysis.knobs;
    let at = |def: onsa_sema::DefId, e| {
        let d = &defs[def.0 as usize];
        package_module(pkg, d.span.file).map_or(d.span, |m| m.parsed.ast.expr(e).span)
    };
    let cycles = (!module.consts.is_empty())
        .then(|| guard(|| module.graph.const_cycles(&module, &analyzed.analysis, pkg)))
        .transpose()?;
    guard_on_stack(|| {
        let mut limits = Vec::new();
        if let Some(cycles) = cycles {
            let before = onsa_core::bounds::const_intervals(&module);
            let init = module.init_fns();
            let (_, evaluated, steps, fallen) = onsa_interp::consts::evaluate(&mut module, cycles);
            if !fallen.is_empty() {
                let before = inputs.fallen.len();
                let ((def, e), _) = fallen[0];
                inputs.fallen.extend(fallen);
                if inputs.fallen.len() == before {
                    onsa_diag::internal::bug(Some(at(def, e)), "clock fallback made no progress");
                }
                return Ok(module);
            }
            limits = steps;
            diagnostics.extend(evaluated);
            onsa_core::params::check(&mut module, defs, shapes, &mut diagnostics);
            if !partial && diagnostics.is_empty() && limits.is_empty() {
                let never = module.never_parts();
                if let Some(&(def, e)) = inputs.never.difference(&never).next() {
                    onsa_diag::internal::bug(Some(at(def, e)), "a never-taken part became reachable");
                }
                if never.len() > inputs.never.len() {
                    inputs.never = never;
                    return Ok(module);
                }
                module = onsa_core::after_evaluation(module, &before, &init).map_err(|e| match e {
                    onsa_core::LowerFailure::Verify { error, item_core } => {
                        LowerError::from(VerifyFailure { stage: CoreStage::Consts, error, item_core })
                    }
                    other => other.into(),
                })?;
            }
        } else {
            onsa_core::params::check(&mut module, defs, shapes, &mut diagnostics);
        }
        onsa_core::target::lay_out(&mut module, target, defs, pkg, &mut diagnostics);
        if diagnostics.iter().any(|d| d.code == onsa_diag::Code::E0819) {
            diagnostics.extend(limits.into_iter().map(|(_, d)| d));
            fill_found_with(&mut diagnostics, |file| package_text(pkg, file));
            return Err(LowerError::reported(diagnostics));
        }
        // S-1372: only the step limit of this oversized initializer is redundant.
        for (id, d) in limits {
            if !module.layouts().too_large(module.const_(id).ty) {
                diagnostics.push(d);
            }
        }
        verify_core(&module, CoreStage::Target)?;
        if !diagnostics.is_empty() {
            fill_found_with(&mut diagnostics, |file| package_text(pkg, file));
            if !partial {
                *saved = Some(Box::new(module));
            }
            return Err(LowerError::reported(diagnostics));
        }
        Ok(module)
    })?
}

/// Lower a checked package to Core (T3-3). Only meaningful when
/// `Analyzed::diagnostics` is empty; lowering diagnostics (E0200 for
/// features outside the core, every one once, S-67) come back as the
/// error, and so does an internal error (a Core the verifier rejects, R-82).
pub fn lower_core(analyzed: &Analyzed) -> Result<onsa_core::Module, LowerError> {
    lower_core_with(analyzed, &onsa_core::LowerOptions::default())
}

/// [`lower_core`] with lowering options: the lowering
/// stage, which verifies its output (`onsa_core::lower_with`).
pub fn lower_core_with(analyzed: &Analyzed, opts: &onsa_core::LowerOptions) -> Result<onsa_core::Module, LowerError> {
    if !analyzed.diagnostics.is_empty() {
        return Err(LowerError::Diagnostics(analyzed.diagnostics.clone()));
    }
    lower_selected(analyzed, opts, false, None)
}

fn lower_selected(
    analyzed: &Analyzed,
    opts: &onsa_core::LowerOptions,
    partial: bool,
    saved: Option<&mut Vec<Diagnostic>>,
) -> Result<onsa_core::Module, LowerError> {
    let lowered = guard(|| {
        let _lower = phase(Phase::Lower);
        let held = partial.then(|| analyzed.analysis.held());
        let mut r = onsa_core::lower::lower_selected(&analyzed.pkg, &analyzed.analysis, opts, held.as_ref(), saved);
        // Every diagnostic names the offending source (§18.1).
        if let Err(onsa_core::LowerFailure::Diagnostics(d)) = &mut r {
            fill_found_with(d, |file| package_text(&analyzed.pkg, file));
        }
        r
    })?;
    Ok(lowered?)
}

/// In debug builds (the tests, the fuzzing), a diagnostic that breaks its
/// rules (a required fix or note missing, edits that overlap or cut a token,
/// plan D-04) is an internal error: the stage that made it is wrong (W3-02 D11).
/// Release builds report the diagnostic as it is. `toml` is the file
/// `onsa.toml`, which is not cut by the lexer of Onsa.
pub(crate) fn debug_contract(sources: &SourceMap, diagnostics: &[Diagnostic], toml: Option<FileId>) {
    if cfg!(debug_assertions) {
        let problems = onsa_syntax::diagnostic_contract(sources, diagnostics, toml);
        if !problems.is_empty() {
            onsa_diag::internal::bug(
                diagnostics.first().map(|d| d.span),
                format!("a diagnostic breaks the rules of diagnostics: {}", problems.join("; ")),
            );
        }
    }
}

/// Every diagnostic names the offending source (`found`, §18.1): when the
/// emitter left it out, take the text of the span.
pub(crate) fn fill_found(sources: &SourceMap, diagnostics: &mut [Diagnostic]) {
    fill_found_with(diagnostics, |file| Some(sources.file(file).text()));
}

/// [`fill_found`] with the text of each file from `text_of` (lowering has
/// the package, not the source map). A file `text_of` does not know is an
/// internal error: every span lowering reports is in the package.
fn fill_found_with<'t>(diagnostics: &mut [Diagnostic], text_of: impl Fn(FileId) -> Option<&'t str>) {
    for d in diagnostics {
        // A panic names the file of the diagnostic (S-67).
        let _scope = onsa_diag::internal::item_scope(Span::new(d.span.file, 0, 0));
        // Diagnostics on paths outside the package have empty spans.
        if !d.span.is_empty() && d.found.as_deref().is_none_or(str::is_empty) {
            let Some(file) = text_of(d.span.file) else {
                onsa_diag::internal::bug(Some(d.span), "a diagnostic in a file the package does not hold");
            };
            // The blanks are the space and the tab (§2.5, S-441): a range of
            // other characters (NBSP, a line separator, a CR alone) has its
            // `found`.
            let text = file[d.span.start as usize..d.span.end as usize]
                .trim_matches(|c| onsa_syntax::lexer::is_blank(c) || c == '\n');
            if !text.is_empty() {
                d.found = Some(text.to_string());
            }
        }
    }
}

/// The text of `file` among the modules of `pkg` and its dependencies.
fn package_text(pkg: &Package, file: FileId) -> Option<&str> {
    package_module(pkg, file).map(|m| m.text.as_str())
}

fn package_module(pkg: &Package, file: FileId) -> Option<&Module> {
    onsa_sema::flatten(pkg).into_iter().flat_map(|p| &p.modules).find(|m| m.file == file)
}

#[cfg(test)]
mod base_tests;
#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    /// All constants are entries, even one that no export or test reads (§6.6).
    #[test]
    fn the_const_stage_evaluates_unread_initializers() {
        let src = "fn four() -> U32 { 4 }\nconst UNREAD: U32 = four()\n";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let analyzed = analyze_loaded(&mut loaded).unwrap();
        assert!(analyzed.diagnostics.is_empty());
        let module = lower_evaluated(&analyzed, Purpose::Check).unwrap();
        assert_eq!(module.const_u32(onsa_core::ConstId(0)), Some(Ok(4)));
    }

    #[test]
    fn param_values_keep_the_input_type_and_distinct_roots() {
        use onsa_core::{ParamKey::*, ParamNumber::*};
        let src = "pub flow g(
  @param(min: -10, max: 100, default: { let n: I8 = -5\n n }) a: I8 at param,
  @param(min: 0, max: 100, default: { let n: I8 = 2\n n }) b: I8 at param,
  @param(min: 0.0, max: 1.0, default: 0.5) gain: F32 at param,
  @param(min: 0.0, max: 1.0, default: -0.0) z: F32 at param,
  @param(min: 0.0, max: 2.0, default: 1.0000000000000002) wide: F64 at param,
  @param(default: !false) flag: Bool at param,
) -> F32 at sample { gain }";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let a = analyze_loaded(&mut loaded).unwrap();
        let m = lower_evaluated(&a, Purpose::Check).unwrap();
        let knobs = &m.knobs[&m.flows[0].fns.flow.flow];
        let info = |i: usize| &knobs.leaves(i).unwrap()[0];
        for (index, value) in
            [Int(-5), Int(2), Float(0.5), Float(-0.0), Float(1.0000000000000002), Bool(true)].into_iter().enumerate()
        {
            assert_eq!(info(index).number(Default), Some(value));
        }
        assert_eq!(info(2).number(Max), Some(Float(1.0)));
        assert_eq!(info(2).number(Step), None);
        assert!(matches!(info(3).number(Default), Some(Float(z)) if z.is_sign_negative()));
        for input in ["a", "b"] {
            let name = format!("t.g.__param_{input}_default");
            assert_eq!(m.consts.iter().filter(|c| c.name == name).count(), 1);
        }
    }

    #[test]
    fn knob_leaf_keys_and_variant_tables() {
        use onsa_core::{ParamKey::*, ParamNumber::*};
        let src = r#"
pub enum Mode: Ordinal {
  @param(label: "") High,
  @param(label: "Low pass") Low,
}
pub struct Tone {
  @param(min: 1.0, max: 4.0, scale: "log", step: 0.5, unit: "Hz", default: [1.0; 2]) hz: [F32; 2],
  @param(default: Mode.Low) mode: Mode,
}
@export
pub flow f(x: F32 at sample, a: [Tone; 2] at param,
  @param(min: 1, max: 9, step: 2, default: [3; 2]) b: [I32; 2] at param,
  @param(default: Mode.High) c: Mode at param) -> F32 at sample { x }
"#;
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let a = analyze_loaded(&mut loaded).unwrap();
        let m = lower_evaluated(&a, Purpose::Check).unwrap();
        let table = &m.knobs[&m.flows[0].fns.flow.flow];
        let tones = table.leaves(0).unwrap();
        let hz = &tones[4];
        assert_eq!(hz.id, "a.1.hz.1");
        assert_eq!(hz.number(Min), Some(Float(1.0)));
        assert_eq!(hz.number(Max), Some(Float(4.0)));
        assert_eq!(hz.number(Step), Some(Float(0.5)));
        assert_eq!(hz.text(Unit), Some("Hz"));
        assert_eq!(hz.text(Scale), Some("log"));
        let b = &table.leaves(1).unwrap()[1];
        assert_eq!(b.number(Min), Some(Int(1)));
        assert_eq!(b.number(Max), Some(Int(9)));
        assert_eq!(b.number(Step), Some(Int(2)));
        let e = tones[2].enumeration.as_ref().unwrap();
        assert!(std::sync::Arc::ptr_eq(e, table.leaves(2).unwrap()[0].enumeration.as_ref().unwrap()));
        assert_eq!((e.min, e.max), (0, 1));
        let rows = e.variants.iter().map(|v| (v.name.as_str(), v.label.as_str(), v.id)).collect::<Vec<_>>();
        assert_eq!(rows, [("High", "High", 0), ("Low", "Low pass", 1)]);
    }

    #[test]
    fn knob_leaf_label_and_group() {
        let src = r#"
pub struct Band {
  @param(min: 20.0, max: 20000.0, default: 1000.0, label: "Freq") freq: F32,
}
pub struct Rack {
  @param(id: "", label: "Switches") switches: Switches,
}
pub struct Switches {
  @param(label: "", default: [[false; 3]; 2]) mute: [[Bool; 3]; 2],
}
@export
pub flow f(x: F32 at sample,
  @param(label: "EQ") eq: [Band; 2] at param,
  @param(id: "", label: "") rack: Rack at param,
  @param(default: true) enabled: Bool at param,
  extra: Rack at param) -> F32 at sample { x }
"#;
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let a = analyze_loaded(&mut loaded).unwrap();
        let m = lower_evaluated(&a, Purpose::Check).unwrap();
        let table = &m.knobs[&m.flows[0].fns.flow.flow];
        let row = |i, j: usize| {
            let p = &table.leaves(i).unwrap()[j];
            (p.id.as_str(), p.label.as_str(), p.group.as_str())
        };
        assert_eq!(row(0, 0), ("eq.0.freq", "Freq", "EQ 1"));
        assert_eq!(row(0, 1), ("eq.1.freq", "Freq", "EQ 2"));
        assert_eq!(row(1, 5), ("mute.1.2", "mute 2 3", "Switches"));
        assert_eq!(row(2, 0), ("enabled", "enabled", ""));
        assert_eq!(row(3, 1), ("extra.mute.0.1", "mute 1 2", "extra/Switches"));
    }

    #[test]
    fn knob_variant_id_stays_reserved() {
        use onsa_sema::def::{AttrValue, DefKind};
        let src = r#"const ZERO: U32 = 0
pub enum Mode: Ordinal {
  @param(id: 1 / ZERO, label: "Off") Bad,
  Good,
}"#;
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let (a, checked) = checked_loaded(&mut loaded, Purpose::Check).unwrap();
        assert_eq!(checked.diagnostics.len(), 1);
        assert_eq!(checked.diagnostics[0].code, onsa_diag::Code::E0200);
        let slot = |name| {
            let d = a.analysis.defs.read_all().rev().find(|d| d.name == name).unwrap();
            let DefKind::Const(c) = &d.kind else { unreachable!() };
            (c.of_attr, c.value.is_some())
        };
        assert_eq!(slot("__param_Bad_id"), (Some(AttrValue::Reserved), false));
        assert_eq!(slot("__param_Bad_label"), (Some(AttrValue::Param(onsa_core::ParamKey::Label)), true));
    }

    #[test]
    fn knob_shared_default_has_distinct_field_bounds() {
        let src = "pub struct Pair {
  @param(min: 0, max: 5) a: [I32; 2],
  @param(min: 0, max: 2) b: [I32; 2],
}
const VALUES: [I32; 2] = [1, 4]
pub struct Outer {
  @param(default: Pair { a: VALUES, b: VALUES }) pair: Pair,
}";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = check_loaded(&mut loaded).unwrap().diagnostics;
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert!(ds[0].message.contains("pair.b.1"), "{ds:?}");
        assert_eq!(ds[0].span.text_in(src), "Pair { a: VALUES, b: VALUES }");
    }

    #[test]
    fn knob_ranges_are_fixed_before_evaluation() {
        let src = "pub flow f(x: F32 at sample, @param(default: true) a: Bool at param,
  @host(tempo) bpm: F64 at param, other: I32 at param,
  @param(id: \"level\", min: 0, default: 1 + 1, max: 4) b: U8 at param) -> F32 at sample { x }";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let a = analyze_loaded(&mut loaded).unwrap();
        let m = lower_core(&a).unwrap();
        let d = m.flows[0].fns.flow.flow;
        let before = &m.knobs[&d];
        assert_eq!(before.ranges, [0..1, 1..1, 1..1, 1..2]);
        assert!(before.leaves(0).is_none());
        assert!(before.leaves(3).is_none());
        let m = lower_evaluated(&a, Purpose::Check).unwrap();
        let table = &m.knobs[&d];
        assert_eq!(table.ranges, before.ranges);
        assert_eq!(table.rows.as_ref().unwrap().len(), 2);
        assert_eq!(table.leaves(0).unwrap()[0].input, 1);
        assert!(table.leaves(1).unwrap().is_empty());
        let p = &table.leaves(3).unwrap()[0];
        assert_eq!((p.input, p.name.as_str(), p.id.as_str()), (4, "b", "level"));
        assert_eq!(m.const_(p.default.unwrap()).name, "t.f.__param_b_default");
        assert_eq!(p.number(onsa_core::ParamKey::Default), Some(onsa_core::ParamNumber::Int(2)));
    }

    #[test]
    fn param_value_constraints_after_evaluation() {
        use onsa_diag::{Code::*, Stage};
        for (ty, keys, errors) in [
            ("U32", "min: 4294967294, max: U32.MAX, default: U32.MAX, step: 1", &[][..]),
            ("F32", "min: 0.5, max: 1.0, default: 0.5, step: 1.0e-45", &[]),
            ("I32", "min: 2, max: 1 + 1, default: 3", &["2"]),
            ("F64", "min: 2.0, max: 1.0, default: 3.0", &["2.0"]),
            ("I32", "min: 0, max: 100, default: -1, step: -2", &["-1", "-2"]),
            ("F32", "min: 0.0, max: 1.0, default: 1.1, step: -0.0", &["1.1", "-0.0"]),
            ("F64", "default: F64.NAN, min: 0.0, max: 1.0", &["F64.NAN"]),
            ("F32", "min: F32.INFINITY, max: 1.0, default: 1.0, scale: \"log\"", &["F32.INFINITY"]),
            ("F32", "min: 0.0, max: -F32.INFINITY, default: 1.0", &["-F32.INFINITY"]),
            ("F32", "min: 0.0, max: 1.0, default: 1.0, step: -F32.INFINITY", &["-F32.INFINITY"]),
            ("I32", "min: -2, max: 100, default: 1, scale: \"log\"", &["-2"]),
            ("F64", "min: 0.0, max: 1.0, default: 1.0, scale: \"log\"", &["0.0"]),
            ("F64", "min: 0.1, max: 1.0, default: 1.0, scale: \"log\"", &[]),
        ] {
            let src = format!("flow f(@param({keys}) x: {ty} at param) -> {ty} at sample {{ x }}");
            let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
            let ds = check_loaded(&mut loaded).unwrap().diagnostics;
            let mut spans = Vec::new();
            for d in &ds {
                assert_eq!((d.stage, d.code), (Stage::Build, E0809), "{src}: {ds:?}");
                spans.push(&src[d.span.start as usize..d.span.end as usize]);
            }
            assert_eq!(spans, errors, "{src}");
        }
        // The numbers of the text are in the form of `Show` (§6.3).
        let src = "flow f(@param(min: 1.0e300, max: 1.0e20, default: 2.0) x: F64 at param) -> F64 at sample { x }";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = check_loaded(&mut loaded).unwrap().diagnostics;
        let text = "`@param` `min` (1.0e300) must be less than `max` (100000000000000000000.0) (§11.7)";
        assert_eq!(ds.iter().map(|d| d.message.as_str()).collect::<Vec<_>>(), [text]);
    }

    // The case markers check locations. Also check the code paths (§11.7) and the unit (§18.1).
    #[test]
    fn knob_default_paths() {
        let src = include_str!("../../../tests/spec/negative/knob_decl_paths.onsa");
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = check_loaded(&mut loaded).unwrap().diagnostics;
        assert_eq!(ds.len(), 2, "{ds:?}");
        for path in ["a.0", "b.1.1"] {
            assert!(ds.iter().any(|d| d.message.contains(path)), "missing {path} in {ds:?}");
        }
    }

    #[test]
    fn knob_overlap_reports_first_leaf() {
        let src = r#"flow f(
  @param(default: [false; 2], id: "s") a: [Bool; 2] at param,
  @param(default: [true; 2], id: "s") b: [Bool; 2] at param,
) -> F32 at sample { 0.0 }"#;
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = check_loaded(&mut loaded).unwrap().diagnostics;
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert_eq!(ds[0].code, onsa_diag::Code::E0809);
        assert!(ds[0].message.contains(r#""s.0""#), "{ds:?}");
    }

    #[test]
    fn knob_variant_id_units() {
        let src = include_str!("../../../tests/spec/negative/knob_decl_pkg/modes.onsa");
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = check_loaded(&mut loaded).unwrap().diagnostics;
        let ids = ds.iter().filter(|d| d.code == onsa_diag::Code::E0200).map(|d| d.span.text_in(src));
        assert_eq!(ids.collect::<Vec<_>>(), ["id", "id"]);
    }

    #[test]
    fn failed_param_min_is_not_missing() {
        let src =
            "flow f(@param(min: 1 / 0, scale: \"log\", max: 2, default: 3) x: I32 at param) -> I32 at sample { x }";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = check_loaded(&mut loaded).unwrap().diagnostics;
        assert_eq!(ds.len(), 2, "{ds:?}");
        assert_eq!(ds[0].code, onsa_diag::Code::E0419);
        assert_eq!(ds[1].code, onsa_diag::Code::E0809);
        assert_eq!(ds[1].span.start as usize, src.find('3').unwrap());
    }

    #[test]
    fn multiple_param_keys_read_one_failed_constant() {
        let src = "const K: I32 = 1 / 0\npub flow f(@param(min: K, max: 100, default: K) x: I32 at param) -> I32 at sample { x }";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = check_loaded(&mut loaded).unwrap().diagnostics;
        assert_eq!(ds.len(), 1);
        assert_eq!(ds[0].code, onsa_diag::Code::E0419);
        assert_eq!(ds[0].span.start, 15);
    }

    #[test]
    fn interface_keeps_independent_values() {
        let src = "pub fn n(s: Str) -> U32 { s.len() }
pub const LOST: U32 = n(\"abc\")
pub const KEEP: U32 = 2 + 3
pub flow f(@param(min: 0, max: 100, default: 2 + 2) x: I32 at param) -> I32 at sample { x }";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let a = analyze_loaded(&mut loaded).unwrap();
        let c = check_analyzed_with(&loaded, &a, |a| lower_for_check(a, Purpose::Interface)).unwrap();
        assert!(c.core().is_none());
        assert_eq!(c.diagnostics()[0].code, onsa_diag::Code::E0200);
        let iface = checked_interface(&loaded.sources, &a, &c).unwrap();
        let text = render_text(&iface);
        assert!(text.contains("@param(min: 0, max: 100, default: 4)"));
        assert!(text.lines().any(|s| s == "pub const KEEP: U32 = 5"));
        assert!(text.lines().any(|s| s == "pub const LOST: U32"));
    }

    #[test]
    fn clock_initializer_panics_once_and_its_readers_are_silent() {
        for body in ["prev~(x, 1 / 0)", "let a = 1 / 0\n  prev~(x, a) + delay~(x, 2, a + 1) + (a * 2)"] {
            let src = format!("pub flow f(x: I32 at sample) -> I32 at sample {{\n  {body}\n}}");
            let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
            let ds = check_loaded(&mut loaded).unwrap().diagnostics;
            assert!(matches!(&ds[..], [d] if d.code == onsa_diag::Code::E0419), "{src}: {ds:?}");
            assert!(ds[0].span.text_in(&src).contains("1 / "), "{ds:?}");
        }
    }

    /// §11.5 (M11-10 U6a): a constant part of an argument a part in a branch
    /// reads at `init` or `param` is evaluated at compile time whatever the
    /// branches around (E0419 of its panic), a branch of `init` too (no check
    /// at `init`); one under a condition in the argument is of that condition,
    /// as outside a branch, and one under a false constant around is not
    /// evaluated.
    #[test]
    fn a_constant_in_an_argument_of_a_part_in_a_branch_is_of_compile_time() {
        let head = "const ZERO: I32 = 0
const NEVER: Bool = false
flow add_param(x: F32 at sample, g: I32 at param) -> F32 at sample {
  x + F32.from(g)
}
";
        let flows = [
            ("if k { add_param~(x, 1 / ZERO) } else { x }", true),
            ("if a { add_param~(x, 1 / ZERO) } else { x }", true),
            ("if k { add_param~(x, if d != 0 { 100 / ZERO } else { 0 }) } else { x }", false),
            ("if c { add_param~(x, if d != 0 { 100 / ZERO } else { 0 }) } else { x }", false),
            ("add_param~(x, if a { 1 / ZERO } else { 0 })", false),
            ("if NEVER { add_param~(x, 1 / ZERO) } else { x }", false),
            ("if NEVER { if k { add_param~(x, 1 / ZERO) } else { x } } else { x }", false),
        ];
        for (body, e0419) in flows {
            let src = format!(
                "{head}pub flow f(x: F32 at sample, k: Bool at param, a: Bool at init, d: I32 at param, c: Bool at sample) -> F32 at sample {{\n  {body}\n}}\n"
            );
            let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
            let ds = check_loaded(&mut loaded).unwrap().diagnostics;
            let want = if e0419 { vec![onsa_diag::Code::E0419] } else { Vec::new() };
            assert_eq!(ds.iter().map(|d| d.code).collect::<Vec<_>>(), want, "{body}: {ds:?}");
        }
    }

    #[test]
    fn clock_choice_reports_one_panic_at_the_failing_subject_or_guard() {
        for (subject, guard, at) in
            [("K", "10 / Z", "10 / Z > v"), ("10 / Z", "K", "10 / Z"), ("({ 10 / Z })", "K", "10 / Z")]
        {
            let src = format!(
                "const K: I32 = 3
const Z: I32 = 0
pub flow f(x: I32 at sample) -> I32 at sample {{
  let a = prev~(x)
  let b = prev~(x)
  match {subject} {{
    v if {guard} > v => a + (v * 2) * x + (v * 3),
    w => b + (w * 4),
  }}
}}"
            );
            let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
            let ds = check_loaded(&mut loaded).unwrap().diagnostics;
            assert!(matches!(&ds[..], [d] if d.code == onsa_diag::Code::E0419), "{ds:?}");
            assert_eq!(ds[0].span.text_in(&src), at);
        }
    }

    #[test]
    fn clock_path_one_guard_failure_silences_three_readers() {
        let src = "const Z: I32 = 0
pub flow f(x: I32 at sample) -> I32 at sample {
  match Z { v if 1 / v > 0 => x + (2 / Z), 0 => x + (3 / Z), _ => x + (4 / Z) }
}";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = check_loaded(&mut loaded).unwrap().diagnostics;
        assert!(matches!(&ds[..], [d] if d.code == onsa_diag::Code::E0419), "{ds:?}");
        assert_eq!(ds[0].span.text_in(src), "1 / v > 0");
    }

    #[test]
    fn clock_path_under_runtime_and_constant_conditions() {
        use onsa_core::{ExprKind, Outcome};
        for (body, result) in [
            ("let k: I32 = 3\n match k { 3 if x > 0 => x, v => x + (6 / v) }", "value"),
            ("if false { if x > 0 { x + (1 / 0) } else { x } } else { x }", "skip"),
            ("if x > 0 { if false { x + (1 / 0) } else { x } } else { x }", "skip"),
            ("match x { 0 if false => x + (1 / 0), _ => x }", "skip"),
        ] {
            let src = format!("pub flow f(x: I32 at sample) -> I32 at sample {{ {body} }}");
            let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
            let a = analyze_loaded(&mut loaded).unwrap();
            let m = lower_evaluated(&a, Purpose::Check).unwrap();
            let c =
                m.consts.iter().find(|c| c.on_path && c.ty == onsa_core::Types::int(onsa_core::IntKind::I32)).unwrap();
            if result == "skip" {
                assert!(matches!(c.outcome(), Some(Outcome::Skipped)), "{body}");
            } else {
                let mut read = false;
                let tick = m.fns.iter().find(|f| f.name == "t.f.__tick").unwrap();
                onsa_core::walk::walk_block(tick.body.as_ref().unwrap(), &mut |e| {
                    read |= matches!(e.kind, ExprKind::Const(k) if m.const_(k).name == c.name);
                });
                assert!(read && matches!(c.outcome(), Some(Outcome::Value(_))));
            }
        }
    }

    #[test]
    fn clock_path_v10_tree_preserves_left_to_right_panics() {
        let src = r#"pub flow f(x: I32 at sample) -> I32 at sample {
  if x > 0 { x / (x - 1) + (1 / 0) } else { x }
}
test "one" { let _ = f.render([1], 8.0) }
test "two" { let _ = f.render([2], 8.0) }"#;
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let a = analyze_loaded(&mut loaded).unwrap();
        let m = lower_evaluated(&a, Purpose::Test).unwrap();
        let TestRun::Ran(r) = run_tests(&loaded.sources, &m, &TestOptions::default()).unwrap() else { panic!() };
        assert_eq!(r.failed(), 2);
        for (t, at) in r.tests.iter().zip(["x / (x - 1)", "(1 / 0)"]) {
            let p = t.failure.as_ref().unwrap();
            assert_eq!(p.message, "division by zero");
            assert_eq!(p.span.text_in(src), at);
        }
    }

    #[test]
    fn clock_path_read_during_evaluation() {
        let src = "const K: U32 = (3, f.init(8.0)).0
pub flow f(x: I32 at sample) -> I32 at sample {
  if sample_rate() > 0.0 { x + (1 / 0) } else { x }
}";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = check_loaded(&mut loaded).unwrap().diagnostics;
        assert!(matches!(&ds[..], [d] if d.code == onsa_diag::Code::E0419 && d.message.contains("division by zero")));
        assert!(ds[0].span.text_in(src).contains("f.init(8.0)"));
        assert_eq!(ds[0].notes[0].span.unwrap().text_in(src), "(1 / 0)");
    }

    /// §6.6, §12.5: one E0419 per initializer. The positions below are
    /// source expressions, including the call into std for unwrap (S-893).
    #[test]
    fn initializer_panic_notes() {
        use onsa_diag::Note;

        let head = "const XS: [U32; 1] = [0]\nconst NONE: Option[U32] = None\n\
                    const ERR: Result[U32, U32] = Err(0)\n\
                    fn dive() -> U32 { dive() }\nfn bump(inout n: U32) -> U32 { n = n + 1\n n }\n";
        let long = |n| format!("[{}{n},...", format!("{n}, ").repeat(39));
        let fake = r#"panic("the evaluation exceeded the step limit of 1048576")"#;
        for (body, at, values) in [
            ("0 - 1", "0 - 1", None),
            ("1 / 0", "1 / 0", None),
            ("XS[1]", "XS[1]", None),
            ("NONE.unwrap()", "NONE.unwrap()", None),
            (fake, fake, None),
            ("assert 1 == 2\n 0", "assert 1 == 2", Some(["1".into(), "2".into()])),
            ("assert [1; 50] == [2; 50]\n 0", "assert [1; 50] == [2; 50]", Some([long(1), long(2)])),
            (
                "var n: U32 = 0\n assert bump(inout n) == bump(inout n)\n n",
                "assert bump(inout n) == bump(inout n)",
                Some(["1".into(), "2".into()]),
            ),
            ("dive()", "dive()", None),
            // Repeat charges the leaves at the repeated element (Interp::repeat).
            ("let a: [F32; 1048577] = [0.0; 1048577]\n a.len()", "0.0", None),
        ] {
            let f = format!("fn inner() -> U32 {{ {body} }}\n");
            let recursive = (body == "dive()").then_some("dive()");
            for (defs, ty, init, call) in [
                (String::new(), "U32", format!("{{ {body} }}"), recursive),
                (f.clone(), "U32", "inner()".into(), None),
                (format!("{f}fn outer() -> U32 {{ inner() }}\n"), "U32", "1 + outer()".into(), Some("outer()")),
                (format!("fn g[T](x: T) -> U32 {{ {body} }}\n"), "U32", "1 + g(true)".into(), Some("g(true)")),
                (String::new(), "U32", format!("(fn() -> U32 {{ {body} }}).()"), None),
                (String::new(), "Result[U32, U32]", format!("ERR.map_err(fn(move x: U32) -> U32 {{ {body} }})"), None),
                (String::new(), "[U32; 1]", format!("par i in 0 ..< 1 {{ {body} }}"), recursive),
                (String::new(), "U32", format!("{{ let local: U32 = 1\n let _ = local\n {body} }}"), recursive),
            ] {
                let src = format!("{head}{defs}const K: {ty} = {init}\n");
                let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
                let ds = check_loaded(&mut loaded).unwrap().diagnostics;
                assert!(matches!(&ds[..], [d] if d.code == onsa_diag::Code::E0419), "{src}: {ds:?}");
                let d = &ds[0];
                let span = |pos: usize, s: &str| Span::new(d.span.file, pos as u32, (pos + s.len()) as u32);
                let last = |s: &str| span(src.rfind(s).unwrap(), s);
                assert_eq!(d.span, last(&init), "{src}");
                let site = if recursive.is_some() { span(head.rfind(at).unwrap(), at) } else { last(at) };
                let mut notes = vec![Note::at(site, "panicked here")];
                if let Some([l, r]) = &values {
                    notes.push(Note::rule(format!("left: {l}")));
                    notes.push(Note::rule(format!("right: {r}")));
                }
                if let Some(c) = call {
                    notes.push(Note::at(last(c), "in this call"));
                }
                if at == "0.0" {
                    notes.push(Note::rule("limit: 1048576 steps (calls, loop iterations and value elements)"));
                }
                assert_eq!(d.notes, notes, "{src}: {d:?}");
            }
        }
    }

    #[test]
    fn initializer_panic_at_the_entry_has_no_repeated_position() {
        for (src, kind) in [
            ("const K: U32 = 0 - 1\nconst COPY: U32 = K\n", "`const`"),
            ("const K: U32 = NONE.unwrap()\nconst NONE: Option[U32] = None\n", "`const`"),
            ("struct S { x: U32 = 0 - 1 }\n", "field default"),
            (
                "struct S[T] { x: T }\nimpl[T] S[T] { const BAD: U32 = 0 - 1 }\n\
                 const A: U32 = S::[U32].BAD\nconst B: U32 = S::[Bool].BAD\n",
                "`const`",
            ),
        ] {
            let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
            let ds = check_loaded(&mut loaded).unwrap().diagnostics;
            assert!(matches!(&ds[..], [d] if d.code == onsa_diag::Code::E0419), "{src}: {ds:?}");
            assert!(ds[0].message.contains(&format!("of this {kind} panicked")), "{ds:?}");
            assert!(ds[0].notes.is_empty(), "{ds:?}");
        }
    }

    /// §12.5, §6.6: charge the leaves of each element before allocation.
    #[test]
    fn initializer_steps_count_the_leaves_of_created_elements() {
        let elements = [
            ("F32", "0.0", 1),
            ("Option[F32]", "None", 2),
            ("(F32, [U8; 3])", "(0.0, [0; 3])", 4),
            ("[U8; 1000]", "[0; 1000]", 1000),
            ("Pair", "Pair { x: 0.0, y: 0.0 }", 2),
            ("Empty", "Empty {}", 1),
        ];
        // Fixed seed and stride coprime to 18: eight distinct pairs, covering all six types.
        for i in 0..8 {
            let pair = (0x903 + 5 * i) % (elements.len() * 3);
            let (ty, value, leaves) = elements[pair / 3];
            let limit = (1_u32 << 20).div_ceil(leaves);
            let check = |n| {
                let decl = match pair % 3 {
                    0 => format!("let a: [{ty}; {n}] = [{value}; {n}]"),
                    1 => format!("let a: Buf[{ty}] = Buf.filled({n}, {value})"),
                    _ => format!("let a: [{ty}; {n}] = array.from_fn(fn(_) {{ {value} }})"),
                };
                let src = format!(
                    "use std.array\nstruct Pair {{ x: F32, y: F32 }}\nstruct Empty {{}}\n\
                     fn make() -> U32 uses {{Alloc}} {{\n  {decl}\n  a.len()\n}}\nconst K: U32 = make()\n"
                );
                let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
                let ds = check_loaded(&mut loaded).unwrap().diagnostics;
                if n > limit {
                    assert!(matches!(&ds[..], [d] if d.code == onsa_diag::Code::E0419), "{decl}: {ds:?}");
                } else {
                    assert!(ds.is_empty(), "{decl}: {ds:?}");
                }
            };
            check(limit + 1);
            if pair % 3 == 1 {
                // Leave room for making the fill value itself (`[0; 1000]`, §12.5).
                check(limit - 2);
            }
        }
    }

    /// W8-19 U4: a rule of the intervals gives the same or fewer values of
    /// constants of fewer (it is monotone), so the verifier at the boundary
    /// of the evaluation proves again the indexes the stage proved before
    /// it: of a `for` that does not run once its end is evaluated (to 0, or
    /// below its start), of a divisor evaluated to 0.
    #[test]
    fn the_const_stage_proves_again_what_the_stage_proved_of_constants_evaluated() {
        let head = "const LEN: U32 = 8\nconst KK: U32 = 7\nconst Y3: [U32; 3] = [5, 6, 7]\n";
        let looped = |c: &str, lo: &str, hi: &str| {
            format!(
                "{c}\npub fn f(a: U32) -> U32 {{\n  var s = a\n  for i in {lo} ..< {hi} {{\n    s = s + Y3[i]\n  }}\n  s\n}}\n"
            )
        };
        let read = |c: &str, i: &str| format!("{c}\npub fn f(a: U32) -> U32 {{\n  Y3[{i}]\n}}\n");
        let sources = [
            looped("const N: U32 = if KK > 4 { 0 } else { 3 }", "0", "N"),
            looped("const PAD: U32 = LEN % 4", "0", "PAD"),
            looped("const L: U32 = if KK > 4 { 5 } else { 0 }", "L", "3"),
            read("const D: U32 = LEN % 4", "a % D"),
            read("const D: U32 = LEN % 4", "(a & 1) / D"),
        ];
        for body in sources {
            let src = format!("{head}{body}");
            let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", &src)).unwrap();
            let analyzed =
                crate::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
            let module = crate::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
            let d = onsa_core::dump_item(&module, "t.f");
            assert!(d.contains("[known"), "the stage proves the index:\n{d}");
            if let Err(e) = lower_evaluated(&analyzed, Purpose::Check) {
                panic!("{}\n{src}", e.render(&loaded.sources));
            }
        }
    }

    #[test]
    fn std_parses_and_analyzes_cleanly() {
        let mut sources = SourceMap::default();
        let std = std_package(&mut sources);
        for m in &std.modules {
            assert!(m.parsed.diagnostics.is_empty(), "std/{}: {:?}", m.path(), m.parsed.diagnostics);
        }
        let pkg = Package::new("empty", Vec::new(), vec![std]);
        let analysis = onsa_sema::analyze(&pkg);
        assert!(analysis.diagnostics.is_empty(), "{}", onsa_diag::to_text(&sources, &analysis.diagnostics));
    }

    /// R-80 (4), D-15: the std table that `onsa_sema/build.rs` generates is
    /// the package that the driver's own reading of `std/` gives (§15.1): the
    /// same files, in the same order, with the same module paths and texts.
    #[test]
    fn the_generated_std_table_is_the_package_read_from_the_std_directory() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
        let read = read_sources(&root).expect("std/ reads");
        assert!(!read.is_empty());
        let from_dir: Vec<(Vec<String>, String, String)> =
            read.iter().map(|f| (module_path(Path::new(&f.path)), f.path.clone(), f.text.clone())).collect();
        let table: Vec<(Vec<String>, String, String)> = std_modules()
            .iter()
            .map(|m| (m.segments.iter().map(|s| s.to_string()).collect(), m.file.to_string(), m.text.to_string()))
            .collect();
        assert_eq!(table, from_dir);
    }

    /// R-88 (1): a package that two packages of the graph depend on is one
    /// value, analyzed once. Here std is a dependency of the user's package
    /// and of `mid`, which the user's package depends on too: this version
    /// takes no dependency other than std (§19.1), so no case can write this.
    #[test]
    fn a_package_shared_in_the_graph_is_analyzed_once() {
        let mut sources = SourceMap::default();
        let std = std_package(&mut sources);
        let std_modules_count = std.modules.len();
        let src = "use std.math.{sqrt}\n\npub fn half(x: F32) -> F32 {\n  sqrt(x) * 0.5\n}\n";
        let file = sources.add("mid/m.onsa", src);
        let module = Module::new(vec!["m".into()], file, src.to_string(), parse_file(file, src));
        let mid = Arc::new(Package::new("mid", vec![module], vec![std.clone()]));
        let pkg = Package::new("user", Vec::new(), vec![std, mid]);
        let flat = onsa_sema::flatten(&pkg);
        assert_eq!(flat.iter().map(|p| p.name.as_str()).collect::<Vec<_>>(), [STD_PACKAGE, "mid", "user"]);
        let analysis = onsa_sema::analyze(&pkg);
        assert!(analysis.diagnostics.is_empty(), "{}", onsa_diag::to_text(&sources, &analysis.diagnostics));
        assert_eq!(analysis.modules.names, [STD_PACKAGE, "mid", "user"]);
        let std_files = analysis.modules.mods.iter().filter(|m| m.pkg == 0 && m.file.is_some()).count();
        assert_eq!(std_files, std_modules_count);
        let sqrt =
            analysis.defs.read_all().filter(|d| d.name == "sqrt" && analysis.modules.pkg_of(d.module) == 0).count();
        assert_eq!(sqrt, 1);
    }

    /// §14.2, S-639 (dp1): the build exports the `@export` of its own package
    /// only; a dependency's (`mid`, a form no case can write, §19.1) is
    /// checked the same and not exported. The order (A4, not in the spec) is
    /// of the paths of the modules (`a.c` before `b`, though `b` is read
    /// first), and in a module of the declarations (`zed` before `alpha`).
    #[test]
    fn the_exports_are_of_the_package_itself_in_the_order_of_the_modules() {
        let mut sources = SourceMap::default();
        let std = std_package(&mut sources);
        let mut module = |pkg: &str, path: &[&str], src: &str| {
            let file = sources.add(format!("{pkg}/{}.onsa", path.join("/")), src);
            let segments = path.iter().map(|s| s.to_string()).collect();
            Module::new(segments, file, src.into(), parse_file(file, src))
        };
        let mid = module("mid", &["m"], "@export\npub fn half(x: F32) -> F32 {\n  x * 0.5\n}\n");
        let fns = "@export\npub fn zed() -> I32 {\n  1\n}\n\npub fn not_out() -> I32 {\n  2\n}\n\n\
                   @export\npub fn alpha() -> I32 {\n  3\n}\n";
        let b = module("user", &["b"], fns);
        let ac = module("user", &["a", "c"], "@export\npub fn mid() -> I32 {\n  4\n}\n");
        let mid = Arc::new(Package::new("mid", vec![mid], vec![std.clone()]));
        let analysis = onsa_sema::analyze(&Package::new("user", vec![b, ac], vec![std, mid]));
        assert!(analysis.diagnostics.is_empty(), "{}", onsa_diag::to_text(&sources, &analysis.diagnostics));
        let names: Vec<String> = analysis.exports.iter().copied().map(|d| analysis.qualified_name(d)).collect();
        assert_eq!(names, ["a.c.mid", "b.zed", "b.alpha"]);
        assert!(analysis.defs.read_all().any(|d| d.name == "half" && d.export.is_some()));
    }

    /// X-20 E (i): once std is parsed in the process, a check parses the
    /// user's files only, and its package depends on the one std (the
    /// other tests may have parsed it first: the result is the same).
    #[test]
    fn the_std_is_parsed_once_in_the_process() {
        let std = std_parsed();
        let input = PackageInput::single_file("m.onsa", "fn f() -> I32 {\n  1\n}\n");
        let mut loaded = Loaded::from_input(input).expect("the input loads");
        let (analyzed, times) = onsa_diag::timing::record(|| analyze_loaded(&mut loaded).expect("no internal error"));
        let syntax = times.phases.iter().find(|p| p.0 == Phase::Syntax).map(|p| p.2);
        assert_eq!(syntax, Some(1), "{times:?}");
        assert!(Arc::ptr_eq(&analyzed.pkg.deps[0], &std.package));
    }

    /// The user's files keep their ids, from 0 in the order the input loads
    /// them and the manifest after them (`onsa_tests::fix_contract::apply_alone`
    /// reads the one file of a single-file input as `FileId(0)`), and std's
    /// modules have the ids of its shared files in every check.
    #[test]
    fn the_user_files_keep_their_ids() {
        let check = || {
            let text = "[package]\nname = \"p\"\nedition = \"2026\"\n".to_string();
            let manifest = ManifestSource { path: "onsa.toml".into(), text, form: ManifestForm::File };
            let file = |path: &str| SourceFile { path: path.into(), text: "pub fn f() -> I32 {\n  1\n}\n".into() };
            let input = PackageInput {
                manifest: Some(manifest),
                files: vec![file("a.onsa"), file("b.onsa")],
                ..Default::default()
            };
            let mut loaded = Loaded::from_input(input).expect("the input loads");
            let analyzed = analyze_loaded(&mut loaded).expect("no internal error");
            assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
            let user: Vec<FileId> = analyzed.pkg.modules.iter().map(|m| m.file).collect();
            assert_eq!((user, loaded.toml_file()), (vec![FileId(0), FileId(1)], Some(FileId(2))));
            let std: Vec<FileId> = analyzed.pkg.deps[0].modules.iter().map(|m| m.file).collect();
            for &f in &std {
                assert_eq!(loaded.sources.file(f).text(), package_text(&analyzed.pkg, f).unwrap());
            }
            std
        };
        let shared: Vec<FileId> = std_parsed().files.files().map(|(f, _)| f).collect();
        assert_eq!(check(), shared);
        assert_eq!(check(), shared);
    }

    #[test]
    fn module_paths() {
        assert_eq!(module_path(Path::new("dsp/voice.onsa")), ["dsp", "voice"]);
        assert_eq!(module_path(Path::new("util.onsa")), ["util"]);
        assert_eq!(module_path(Path::new("a.b.onsa")), ["a.b"]);
    }
}
