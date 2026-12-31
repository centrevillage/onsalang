//! `onsa build --target <name>` (T4-5, spec §15.3, §14.2, §13.4): reads the
//! manifest's `[export]` and `[targets.<name>]`, checks the effects and C names of
//! exports (E0610, E1011), lowers with the target's memory settings, emits C or WASM, writes the
//! files and, on the host, uses `cc` to make a CLAP bundle or `cc` and
//! `ar` to make a static library. Cross targets get
//! the sources and the intended flags (`onsa_build.json`).

use std::path::{Path, PathBuf};
use std::process::Command;

use onsa_backend_c::{CUnit, EmitOptions};
use onsa_core::export::{ExportNames, ExportPlan, PanicMode};
use onsa_core::{InterpRoots, Module};
use onsa_diag::{Code, Diagnostic, SourceMap, Stage};
use onsa_sema::package_tree::{BUILD_DIR, MANIFEST};

use crate::manifest::table::{After, CLAP, WASM};
use crate::platform::{Platform, platform};
use crate::{
    Analyzed, InternalError, Loaded, LowerError, Manifest, ManifestTarget, Spanned, guard, read_package_input,
};

#[derive(Debug, Clone, Default)]
pub struct BuildOptions {
    pub target: String,
    /// Output directory (default `target/<name>/` next to the manifest).
    pub out: Option<PathBuf>,
    /// Also write the board side of `onsa test --against`.
    pub harness: Option<Harness>,
    /// Also write the self-contained preview page for a wasm-worklet target.
    pub html: bool,
}

/// `onsa build --harness`.
#[derive(Debug, Clone, Default)]
pub struct Harness {
    /// `(flow, prefix)`: the tuned C of `dsp.voice` is `<prefix>voice_init` and so on.
    pub tuned: Vec<(String, String)>,
}

#[derive(Debug)]
pub enum BuildError {
    /// Manifest or usage problems (exit 2).
    Usage(String),
    /// The package or its exports do not check (exit 1).
    Diagnostics { sources: SourceMap, diagnostics: Vec<Diagnostic> },
    /// The manifest's diagnostics and those of the target's build that need
    /// no source, in one report before the sources are read; or, when
    /// `after_sources`, those of [`after_sources`] after their check (exit 2,
    /// §18.1, S-832).
    Manifest { sources: SourceMap, diagnostics: Vec<Diagnostic>, after_sources: bool },
    /// An internal error (S-67, exit 101): a panic, a broken Core (R-82), or
    /// generated C the C compiler rejects. `sources` renders its position.
    Internal { sources: SourceMap, error: Box<InternalError> },
}

#[derive(Debug, serde::Serialize)]
pub struct BuildReport {
    pub target: String,
    pub platform: String,
    pub kind: String,
    pub out_dir: PathBuf,
    /// Generated files, relative to `out_dir`.
    pub files: Vec<String>,
    pub cflags: Vec<String>,
    /// The archive, when compiled on the host.
    pub archive: Option<String>,
    /// Build notes, one per line.
    pub note: Option<String>,
}

/// A target of the manifest, resolved and validated: its name and settings.
#[derive(Debug, Clone)]
pub struct ResolvedTarget {
    pub name: String,
    pub settings: TargetSettings,
}

/// Find `[targets.<target>]` in the manifest of `loaded` and validate it:
/// the diagnostics of the manifest and of the target's values stop the build
/// together (§18.1, S-827).
pub fn resolve_target(loaded: &Loaded, target: &str) -> Result<ResolvedTarget, BuildError> {
    let Some(read) = &loaded.manifest else {
        return Err(BuildError::Usage("no onsa.toml: a target is one of the manifest's".into()));
    };
    let (manifest, t) = (&read.manifest, read.manifest.targets.get(target));
    let mut diagnostics = read.diagnostics.clone();
    diagnostics.extend(t.into_iter().flat_map(|t| t.value.build_diagnostics.iter().cloned()));
    if !diagnostics.is_empty() {
        return Err(BuildError::Manifest { sources: loaded.sources.clone(), diagnostics, after_sources: false });
    }
    let Some(t) = t else {
        let names: Vec<&String> = manifest.targets.keys().collect();
        return Err(BuildError::Usage(format!(
            "no target `{target}` in {MANIFEST} (targets: {})",
            if names.is_empty() {
                "none".to_string()
            } else {
                names.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ")
            }
        )));
    };
    let settings = TargetSettings::from_manifest(target, &t.value)?;
    Ok(ResolvedTarget { name: target.to_string(), settings })
}

/// What a build produces before anything is written: the Core module after
/// every stage, the settings, the C unit and the files as `build` writes them.
#[derive(Debug)]
pub struct BuildOutput {
    pub module: Module,
    pub settings: TargetSettings,
    /// Prefix of the exported names, if supplied.
    pub prefix: Option<String>,
    pub unit: CUnit,
    /// `(file name, text)` in the order `build` writes them.
    pub files: Vec<(String, String)>,
}

/// The build of an analyzed package for `target` of its manifest, without the
/// file system (R-80 (5), R-89 (3)): the one entry the tests and `onsa_web`
/// share with `onsa build`. The returned module also supports interpreting
/// its flows for conformance.
pub fn build_analyzed(loaded: &Loaded, analyzed: &Analyzed, target: &str) -> Result<BuildOutput, BuildError> {
    let resolved = resolve_target(loaded, target)?;
    // The case runner also interprets the built flows for conformance.
    guarded(loaded, analyzed, &resolved.settings, InterpRoots::ConstsAndFlows, None)
}

/// The stages of a build after the analysis: the export checks, lowering
/// with the target's settings, the build-time `const` evaluation and C.
pub fn build_resolved(
    loaded: &Loaded,
    analyzed: &Analyzed,
    resolved: &ResolvedTarget,
) -> Result<BuildOutput, BuildError> {
    guarded(loaded, analyzed, &resolved.settings, InterpRoots::Consts, None)
}

/// [`build_stages`] in the guard of the internal errors.
fn guarded(
    loaded: &Loaded,
    analyzed: &Analyzed,
    settings: &TargetSettings,
    roots: InterpRoots,
    harness: Option<&Harness>,
) -> Result<BuildOutput, BuildError> {
    let internal =
        |error: InternalError| BuildError::Internal { sources: loaded.sources.clone(), error: Box::new(error) };
    guard(|| build_stages(loaded, analyzed, settings, roots, harness)).map_err(internal)?
}

/// Lowering and the build report every diagnostic, each once (S-67): the
/// build's own go through `LowerError::reported`, as lowering's do.
pub(crate) fn build_error(loaded: &Loaded, e: LowerError) -> BuildError {
    match e {
        LowerError::Diagnostics(diagnostics) => {
            crate::debug_contract(&loaded.sources, &diagnostics, loaded.toml_file());
            BuildError::Diagnostics { sources: loaded.sources.clone(), diagnostics }
        }
        LowerError::Internal(e) => BuildError::Internal { sources: loaded.sources.clone(), error: Box::new(e) },
    }
}

/// Check the package and plan its public names once for either backend.
pub(crate) fn prepare(
    loaded: &Loaded,
    analyzed: &Analyzed,
    settings: &TargetSettings,
    roots: InterpRoots,
) -> Result<(Module, ExportPlan, Option<String>), BuildError> {
    let diagnostics = |e| build_error(loaded, e);
    let late = after_sources(loaded.manifest(), analyzed, true);
    if !late.is_empty() {
        // §18.1: source errors, including those from targetless lowering,
        // take precedence over deferred manifest diagnostics.
        crate::lower_evaluated(analyzed, crate::Purpose::Check).map_err(diagnostics)?;
        return Err(BuildError::Manifest { sources: loaded.sources.clone(), diagnostics: late, after_sources: true });
    }
    // Partial analysis returns its diagnostics here. An instance limit stops
    // lowering with just that diagnostic (§18.1).
    let checked = crate::lower_for_check(analyzed, crate::Purpose::Build(settings, roots)).map_err(diagnostics)?;
    let lowered = match checked.into_core() {
        Err(ds) if ds.iter().any(|d| matches!(d.code, Code::E0422 | Code::E0423)) => {
            return Err(diagnostics(LowerError::Diagnostics(ds)));
        }
        result => result,
    };
    let prefix = loaded.manifest().and_then(|m| text(&m.export.value.prefix));
    let (names, mut target_diags) = check_target(&analyzed.analysis, settings, prefix);
    let module = match lowered {
        Ok(module) if target_diags.is_empty() => module,
        Ok(_) => return Err(diagnostics(LowerError::reported(target_diags))),
        Err(mut ds) => {
            ds.append(&mut target_diags);
            return Err(diagnostics(LowerError::reported(ds)));
        }
    };
    let plan = onsa_core::export::plan(&module, settings.panic, names);
    if settings.kind == CLAP {
        let ds = crate::plugin::check(analyzed, &module, &plan);
        if !ds.is_empty() {
            return Err(diagnostics(LowerError::reported(ds)));
        }
    }
    use crate::manifest::table::{SOURCE, STATICLIB};
    if !matches!(settings.kind.as_str(), SOURCE | STATICLIB | CLAP | WASM) {
        check_knobs(loaded, &module, &settings.kind)?;
    }
    Ok((module, plan, prefix.map(str::to_owned)))
}

fn check_knobs(loaded: &Loaded, module: &Module, usage: &str) -> Result<(), BuildError> {
    let ds: Vec<_> = module
        .exports
        .flows
        .iter()
        .filter_map(|&(_, i)| onsa_core::export::unsupported_knobs(module, &module.flows[i], usage))
        .collect();
    if !ds.is_empty() {
        return Err(build_error(loaded, LowerError::reported(ds)));
    }
    Ok(())
}

fn build_stages(
    loaded: &Loaded,
    analyzed: &Analyzed,
    settings: &TargetSettings,
    roots: InterpRoots,
    harness: Option<&Harness>,
) -> Result<BuildOutput, BuildError> {
    let (module, plan, prefix) = prepare(loaded, analyzed, settings, roots)?;
    if harness.is_some() {
        check_knobs(loaded, &module, "--harness")?;
    }
    let diagnostics = |e| build_error(loaded, e);
    let emit_opts = EmitOptions {
        package: loaded.name.clone(),
        prefix,
        fp_ftz: settings.fp_ftz,
        test_soft: false,
        panic_messages: settings.panic_messages,
        hot_section: settings.hot_section.clone(),
        locate: Some(locator(&loaded.sources)),
        cflags: settings.platform.cflags.clone(),
    };
    let unit = onsa_backend_c::emit(&module, &plan, &emit_opts).map_err(|d| diagnostics(LowerError::reported(d)))?;
    let mut files = unit.files(&emit_opts);
    if settings.kind == CLAP {
        files.extend(crate::plugin::clap_files(loaded, analyzed, &module, &plan, &unit.headers[0].0));
    }
    if let Some(harness) = harness {
        check_harness(&module, settings.panic)?;
        files.extend(harness_files(&module, &plan, &unit, harness).map_err(BuildError::Usage)?);
    }
    Ok(BuildOutput { module, settings: settings.clone(), prefix: emit_opts.prefix, unit, files })
}

/// Both commands need the same Core, including the roots for interpretation.
pub(crate) fn build_comparison(
    loaded: &Loaded,
    analyzed: &Analyzed,
    settings: &TargetSettings,
    harness: Option<&Harness>,
) -> Result<BuildOutput, BuildError> {
    use crate::manifest::table::{SOURCE, STATICLIB};
    if !matches!(settings.kind.as_str(), SOURCE | STATICLIB) {
        let flag = if harness.is_some() { "--harness" } else { "--against" };
        return Err(BuildError::Usage(format!("`{flag}` needs a target of kind \"{SOURCE}\" or \"{STATICLIB}\"")));
    }
    guarded(loaded, analyzed, settings, InterpRoots::ConstsAndFlows, harness)
}

pub(crate) fn check_harness(module: &Module, panic: PanicMode) -> Result<(), BuildError> {
    if panic != PanicMode::Poison {
        return Err(BuildError::Usage("set `panic = \"poison\"` in the target to compare exported flows".into()));
    }
    for &(_, i) in &module.exports.flows {
        let name = &module.flows[i].name;
        if name.len() > 200 {
            return Err(BuildError::Usage(format!("shorten the flow path `{name}` to at most 200 bytes")));
        }
    }
    Ok(())
}

/// The files of `runtime/c/harness/` with the table of the flows.
fn harness_files(
    module: &Module,
    plan: &ExportPlan,
    unit: &CUnit,
    harness: &Harness,
) -> Result<Vec<(String, String)>, String> {
    use onsa_backend_c::harness::{Tuned, flows, unsupported};
    let mut tuned = Vec::new();
    for (path, prefix) in &harness.tuned {
        let Some(flow) = plan.flows.iter().position(|e| module.flows[e.flow].name == *path) else {
            return Err(format!("`--tuned {path}={prefix}`: no `@export` flow `{path}`"));
        };
        if let Some(why) = unsupported(module, &module.flows[plan.flows[flow].flow]) {
            return Err(format!("`--tuned {path}={prefix}`: a flow with {why} is not compared yet"));
        }
        if plan.export_prefix.as_ref() == Some(prefix) {
            return Err(format!("`--tuned {path}={prefix}`: `{prefix}` is the prefix of the generated C"));
        }
        tuned.push(Tuned { flow, prefix: prefix.clone() });
    }
    if plan.flows.iter().all(|e| unsupported(module, &module.flows[e.flow]).is_some()) {
        return Err("`--harness`: no `@export` flow that can be compared".into());
    }
    let table = flows(module, plan, &unit.headers[0].0, &tuned, c_hash(unit));
    Ok(vec![
        ("onsa_harness.h".into(), include_str!("../../../runtime/c/harness/onsa_harness.h").into()),
        ("onsa__harness_flows.h".into(), table),
        ("onsa_harness.c".into(), include_str!("../../../runtime/c/harness/onsa_harness.c").into()),
        ("onsa_harness_pc.c".into(), include_str!("../../../runtime/c/harness/onsa_harness_pc.c").into()),
    ])
}

/// FNV-1a of the generated C, which a harness reports to `onsa test --against`.
pub(crate) fn c_hash(unit: &CUnit) -> u64 {
    let headers = unit.headers.iter().flat_map(|(_, text)| text.bytes());
    crate::fnv1a(headers.chain(unit.source.bytes()))
}

/// Manifest diagnostics deferred until the sources check (§18.1, S-641, S-832).
pub fn after_sources(manifest: Option<&Manifest>, analyzed: &Analyzed, build: bool) -> Vec<Diagnostic> {
    let a = &analyzed.analysis;
    let list = std::cell::LazyCell::new(|| {
        let paths: Vec<_> =
            a.exports.iter().filter(|&&id| a.def(id).as_flow().is_some()).map(|&id| a.qualified_name(id)).collect();
        if paths.is_empty() { "(none)".into() } else { paths.join(", ") }
    });
    let mut out = Vec::new();
    for (when, d) in manifest.into_iter().flat_map(|m| &m.after_sources) {
        match *when {
            After::Exports if build && a.has_exports() => out.push(d.clone()),
            After::Exports => (),
            After::PluginFlow(i) => {
                let named = analyzed.plugin_flows[i].map(|id| a.def(id));
                if named.is_some_and(|def| def.as_flow().is_some() && def.export.is_some()) {
                    continue;
                }
                let mut d = d.clone();
                if let Some(def) = named {
                    d = d.with_note(def.name_span, "declared here");
                }
                out.push(d.with_rule(format!("the `@export` flows of this package: {}", *list)));
            }
        }
    }
    out
}

pub(crate) enum CcError {
    Environment(String),
    Rejected(InternalError),
}

pub(crate) fn cc() -> Command {
    Command::new("cc")
}

pub(crate) fn run_cc(cmd: &mut Command, hot_section: bool) -> Result<(), CcError> {
    let cc = cmd.output().map_err(|e| CcError::Environment(format!("cannot run cc: {e}")))?;
    if cc.status.success() {
        return Ok(());
    }
    Err(CcError::Rejected(InternalError::generated_c(
        format!(
            "the C compiler rejected the generated C (`cc` exited with {}):\n{}",
            cc.status,
            String::from_utf8_lossy(&cc.stderr).trim_end()
        ),
        hot_section,
    )))
}

pub(super) fn compile(
    loaded: &Loaded,
    settings: &TargetSettings,
    args: impl FnOnce(&mut Command),
) -> Result<(), BuildError> {
    let mut cmd = cc();
    cmd.args(&settings.platform.cflags);
    args(&mut cmd);
    run_cc(&mut cmd, settings.hot_section.is_some()).map_err(|e| match e {
        CcError::Environment(msg) => BuildError::Usage(msg),
        CcError::Rejected(error) => BuildError::Internal { sources: loaded.sources.clone(), error: Box::new(error) },
    })
}

pub(crate) fn locator(sources: &SourceMap) -> onsa_backend_c::Locator {
    let sources = sources.clone();
    Box::new(move |span| {
        let f = sources.file(span.file);
        (f.name().to_string(), f.line_col(span.start).line)
    })
}

impl Loaded {
    /// Report the manifest and selected target together, before reading sources (§18.1).
    pub fn select(&self, target: Option<&str>) -> Result<Option<TargetSettings>, BuildError> {
        if let Some(name) = target {
            return Ok(Some(resolve_target(self, name)?.settings));
        }
        let diagnostics = self.manifest_diagnostics();
        if !diagnostics.is_empty() {
            return Err(BuildError::Manifest {
                sources: self.sources.clone(),
                diagnostics: diagnostics.to_vec(),
                after_sources: false,
            });
        }
        Ok(None)
    }
}

/// The lines of a build note as shown to the user.
pub fn notes(note: Option<&str>) -> impl Iterator<Item = String> {
    note.into_iter().flat_map(str::lines).map(|n| crate::manifest::shown(n).to_string())
}

/// The browser has neither a host triple nor a C toolchain (S-1504).
pub fn web_target(loaded: &Loaded, target: &str) -> Result<ResolvedTarget, BuildError> {
    use crate::manifest::table::SOURCE;
    loaded.select(None)?;
    if let Some(t) = loaded.manifest().and_then(|m| m.targets.get(target)) {
        if !matches!(t.value.kind.value.as_str(), SOURCE | WASM) {
            return Err(BuildError::Usage(format!("target `{target}` is unavailable in the browser")));
        }
        if text(&t.value.platform) == Some(crate::platform::HOST) {
            return Err(BuildError::Usage("write a target triple instead of `host` in the browser".into()));
        }
    }
    resolve_target(loaded, target)
}

pub fn web(loaded: &mut Loaded, target: String, html: bool) -> Result<Artifacts, BuildError> {
    let resolved = web_target(loaded, &target)?;
    artifacts(loaded, &resolved, &BuildOptions { target, html, ..Default::default() })
}

/// Export prefix, named files and optional build notes.
pub type Artifacts = (Option<String>, Vec<(String, Vec<u8>)>, Option<String>);

fn artifacts(loaded: &mut Loaded, resolved: &ResolvedTarget, opts: &BuildOptions) -> Result<Artifacts, BuildError> {
    let analyzed = crate::analyze_loaded(loaded).map_err(|e| build_error(loaded, e.into()))?;
    let settings = &resolved.settings;
    if opts.html && settings.kind != WASM {
        return Err(BuildError::Usage(format!("`--html` needs a target of kind \"{WASM}\"")));
    }
    let (prefix, artifacts, mut note) = if settings.kind == WASM && opts.harness.is_none() {
        crate::wasm::build(loaded, &analyzed, settings, opts.html)?
    } else {
        let output = match &opts.harness {
            None => build_resolved(loaded, &analyzed, resolved)?,
            Some(harness) => build_comparison(loaded, &analyzed, settings, Some(harness))?,
        };
        let copies = guard(|| evaluation_notes(&output.module, &loaded.sources))
            .map_err(|e| build_error(loaded, LowerError::Internal(e)))?;
        let files = output.files.into_iter().map(|(name, text)| (name, text.into_bytes())).collect();
        (output.unit.export_prefix, files, joined(copies))
    };

    if prefix.is_none() {
        let what = if settings.kind == WASM { ".wasm" } else { "C" };
        let empty = format!("no `@export` items in this package, so no {what} was generated");
        note = joined(std::iter::once(empty).chain(note));
    } else if settings.kind == crate::manifest::table::SOURCE {
        note = joined(std::iter::once("kind = \"source\": C sources only".into()).chain(note));
    }
    Ok((prefix, artifacts, note))
}

pub(crate) fn evaluation_notes(module: &Module, sources: &SourceMap) -> Vec<String> {
    let mut lines = crate::copies::notes(module, sources);
    let mut seen = std::collections::BTreeSet::new();
    for &(span, stage, why) in module.flows.iter().flat_map(|f| &f.fallen) {
        let file = sources.file(span.file);
        let at = file.line_col(span.start);
        let stage = stage.shown(span);
        seen.insert((file.name(), at.line, at.col, why, stage));
    }
    for (file, line, col, why, stage) in seen {
        lines.push(format!("{file}:{line}:{col}: compile-time {why} limit reached, evaluated at {stage}"));
    }
    lines
}

/// The notes of a build, one per line (none of no line).
pub(crate) fn joined(lines: impl IntoIterator<Item = String>) -> Option<String> {
    let lines: Vec<_> = lines.into_iter().collect();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// Build the package at `path` for `target`: a package directory or its
/// `onsa.toml`; `None` is the package above the working directory (§15.1,
/// [`read_package_input`]). A `.onsa` file is a usage error: the result of
/// `build` is the whole package.
pub fn build(path: Option<&Path>, opts: &BuildOptions) -> Result<BuildReport, BuildError> {
    let input = read_package_input(path).map_err(BuildError::Usage)?;
    let mut loaded = Loaded::from_input(input).map_err(BuildError::Usage)?;
    let resolved = resolve_target(&loaded, &opts.target)?;
    let root = guard(|| match &loaded.root {
        Some(root) => root.clone(),
        None => onsa_diag::internal::bug(None, "a package read from a path has no root"),
    });
    let root = match root {
        Ok(root) => root,
        Err(error) => return Err(BuildError::Internal { sources: loaded.sources, error: Box::new(error) }),
    };
    let (prefix, artifacts, note) = artifacts(&mut loaded, &resolved, opts)?;
    let settings = &resolved.settings;
    // Write.
    let out_dir = opts.out.clone().unwrap_or_else(|| root.join(BUILD_DIR).join(&opts.target));
    std::fs::create_dir_all(&out_dir)
        .map_err(|e| BuildError::Usage(format!("cannot create {}: {e}", out_dir.display())))?;
    let mut files = Vec::new();
    for (name, bytes) in artifacts {
        let path = out_dir.join(&name);
        if let Some(parent) = path.parent().filter(|p| *p != out_dir) {
            std::fs::create_dir_all(parent)
                .map_err(|e| BuildError::Usage(format!("cannot create {}: {e}", parent.display())))?;
        }
        std::fs::write(&path, bytes).map_err(|e| BuildError::Usage(format!("cannot write {}: {e}", path.display())))?;
        files.push(name);
    }

    let mut report = BuildReport {
        target: opts.target.clone(),
        platform: settings.platform.triple.clone(),
        kind: settings.kind.clone(),
        out_dir: out_dir.clone(),
        files,
        cflags: settings.platform.cflags.clone(),
        archive: None,
        note,
    };

    if let Some(prefix) = prefix.as_deref()
        && settings.kind == crate::manifest::table::STATICLIB
    {
        // The manifest admits only hosts with a supported toolchain.
        let stem = CUnit::stem(prefix, &loaded.name);
        let source_name = CUnit::source_name(prefix, &loaded.name);
        let obj = format!("{stem}.o");
        let lib = format!("lib{stem}.a");
        compile(&loaded, settings, |cmd| {
            cmd.arg("-c").arg(out_dir.join(&source_name)).arg("-I").arg(&out_dir).arg("-o").arg(out_dir.join(&obj));
        })?;
        let ar = Command::new("ar")
            .arg("rcs")
            .arg(out_dir.join(&lib))
            .arg(out_dir.join(&obj))
            .output()
            .map_err(|e| BuildError::Usage(format!("cannot run ar: {e}")))?;
        if !ar.status.success() {
            return Err(BuildError::Usage(format!("ar failed:\n{}", String::from_utf8_lossy(&ar.stderr))));
        }
        report.files.push(obj);
        report.files.push(lib.clone());
        report.archive = Some(lib);
    } else if let Some(prefix) = prefix.as_deref()
        && settings.kind == CLAP
    {
        crate::plugin::bundle(&loaded, settings, prefix, &mut report)?;
    }
    let json = serde_json::to_string_pretty(&report).expect("report serializes");
    std::fs::write(out_dir.join("onsa_build.json"), json)
        .map_err(|e| BuildError::Usage(format!("cannot write onsa_build.json: {e}")))?;
    report.files.push("onsa_build.json".into());
    Ok(report)
}

/// The validated `[targets.<name>]` settings.
#[derive(Debug, Clone)]
pub struct TargetSettings {
    pub kind: String,
    pub platform: Platform,
    pub fp_ftz: bool,
    pub panic: PanicMode,
    pub panic_messages: bool,
    pub provides_alloc: bool,
    pub bulk: bool,
    pub fast_budget: Option<i64>,
    pub bulk_budget: Option<i64>,
    pub hot_section: Option<String>,
}

impl crate::FpArch {
    /// Interpreter environment (§15.5), or None for an unsupported FTZ target (E0200).
    pub fn fp_mode(self, ftz: bool) -> Option<onsa_interp::FpMode> {
        use onsa_interp::{FpMode, Tiny};
        if !ftz {
            return Some(FpMode::Strict);
        }
        match self {
            crate::FpArch::Arm => Some(FpMode::Ftz(Tiny::Before)),
            crate::FpArch::X86 => Some(FpMode::Ftz(Tiny::After)),
            crate::FpArch::Other => None,
        }
    }
}

impl TargetSettings {
    /// Interpreter environment (§15.5), or None for an unsupported FTZ target (E0200).
    pub fn fp_mode(&self) -> Option<onsa_interp::FpMode> {
        self.platform.fp_arch().fp_mode(self.fp_ftz)
    }

    pub(crate) fn layout_target(&self) -> onsa_core::target::Target {
        onsa_core::target::Target {
            ptr: self.platform.ptr_size,
            bulk: self.bulk,
            fast_budget: self.fast_budget,
            bulk_budget: self.bulk_budget,
        }
    }

    /// The settings of `t`, whose values the build supports (its
    /// [`ManifestTarget::build_diagnostics`] are empty, so it has a platform
    /// this version knows).
    pub fn from_manifest(name: &str, t: &ManifestTarget) -> Result<TargetSettings, BuildError> {
        let platform = if t.kind.value == WASM {
            Platform::wasm32()
        } else {
            let triple = t.platform.as_ref().map_or("", |p| p.value.as_str());
            platform(triple).unwrap_or_else(|m| onsa_diag::internal::bug(None, format!("[targets.{name}]: {m}")))
        };
        let panic = match text(&t.panic) {
            None => {
                if platform.hosted {
                    PanicMode::Poison
                } else {
                    PanicMode::Reset
                }
            }
            // The check of the manifest stopped every other value (E1103, `table::PANIC`).
            Some(v) => PanicMode::parse(v).unwrap_or_else(|| {
                onsa_diag::internal::bug(None, format!("[targets.{name}]: the panic setting `{v}`"))
            }),
        };
        let memory = t.memory.as_ref().map(|m| &m.value);
        Ok(TargetSettings {
            kind: t.kind.value.clone(),
            platform,
            fp_ftz: text(&t.fp) == Some(crate::manifest::table::STRICT_FTZ),
            panic,
            panic_messages: t.panic_messages.as_ref().is_none_or(|b| b.value),
            bulk: memory.and_then(|m| m.bulk.as_ref()).is_some_and(|b| b.value),
            fast_budget: memory.and_then(|m| Some(m.fast_budget.as_ref()?.value)),
            bulk_budget: memory.and_then(|m| Some(m.bulk_budget.as_ref()?.value)),
            hot_section: memory.and_then(|m| text(&m.hot_section)).map(str::to_owned),
            provides_alloc: t.provides.iter().any(|e| e.value == crate::manifest::table::ALLOC),
        })
    }
}

/// The text of a string of the manifest that may be left out.
fn text(v: &Option<Spanned<String>>) -> Option<&str> {
    v.as_ref().map(|s| s.value.as_str())
}

/// Add target checks decided by analysis and the manifest here (§14.2, R-619, R-623).
fn check_target(
    a: &onsa_sema::Analysis,
    settings: &TargetSettings,
    prefix: Option<&str>,
) -> (ExportNames, Vec<Diagnostic>) {
    let mut out = Vec::new();
    // E0610: an exported function uses only the effects the target provides.
    for &d in &a.exports {
        let Some(f) = a.def(d).as_fn() else { continue };
        let error = |uses: &str| {
            let msg = format!(
                "the exported function `{}` uses {uses}, which the target does not provide (§14.2)",
                a.qualified_name(d)
            );
            Diagnostic::new(Stage::Build, Code::E0610, a.def(d).name_span, msg)
        };
        // Each effect of the row the target does not provide, in its order.
        for &e in f.effects.effects() {
            if a.alloc() != Some(e) || !settings.provides_alloc {
                out.push(error(&format!("`{}`", a.def(e).name)));
            }
        }
        out.extend(f.effects.not_effects.iter().map(|e| error(&format!("`{e}`"))));
    }
    let names = ExportNames::checked(a, prefix, settings.provides_alloc, &mut out);
    (names, out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::PackageInput;
    use onsa_core::LowerOptions;

    /// §14.2, W10-09: only the guarded entry from each public process owns its state.
    #[test]
    fn restrict_only_on_guarded_process_state() {
        let src = "flow child(x: F32 at sample) -> F32 at sample { prev~(x) }
@export
pub flow parent(x: F32 at sample) -> F32 at sample { child~(x) }
@export
pub flow events(x: U32 at sample) -> U32 at event { Some(x) }
@export
pub rt fn gain(x: F32) -> F32 { x * 2.0 }
";
        let text = "[package]\nname = \"m\"\nedition = \"2026\"\n[export]\nprefix = \"t_\"\n\
                    [targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n";
        let manifest =
            crate::ManifestSource { path: MANIFEST.into(), text: text.into(), form: crate::ManifestForm::File };
        let files = vec![crate::SourceFile { path: "m.onsa".into(), text: src.into() }];
        let mut loaded =
            Loaded::from_input(PackageInput { manifest: Some(manifest), files, ..Default::default() }).unwrap();
        let analyzed = crate::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        let unit = build_analyzed(&loaded, &analyzed, "t").unwrap().unit;
        let c = &unit.source;
        assert_eq!(unit.flows.len(), 2);
        assert_eq!(c.matches("ONSA__RESTRICT").count(), unit.flows.len());
        assert!(unit.headers.iter().all(|(_, h)| !h.contains("ONSA__RESTRICT")));
        assert!(c.contains(" m__gain__guarded("));
        for (flow, process) in [("m__parent", "process"), ("m__events", "__process_c")] {
            assert!(c.contains(&format!(" {flow}__init__guarded(")));
            assert!(c.contains(&format!(" {flow}__reset__guarded(")));
            let state = format!(" {flow}__{process}__guarded({flow}__State* ONSA__RESTRICT s,");
            assert!(c.contains(&state), "{state}");
        }
    }

    /// §12.4: each instance carries its declaration's mark. A copy does not inherit it.
    #[test]
    fn hot_section_of_generic_associated_constants() {
        let text = "[package]\nname = \"p\"\nedition = \"2026\"\n[export]\nprefix = \"p_\"\n\
                    [targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n\
                    [targets.t.memory]\nhot_section = \".data\"\n";
        let src = "struct Row[const N: U32] { a: [U32; N] }
impl[const N: U32] Row[N] {
  @mem(hot)
  const TABLE: [U32; 2] = [N, 0]
}
type A = Row[3]
type B = Row[4]
const COPY: [U32; 2] = A.TABLE
@export
pub fn f(i: U32) -> U32 { A.TABLE[i] + B.TABLE[i] + COPY[i] }
";
        let manifest =
            crate::ManifestSource { path: MANIFEST.into(), text: text.into(), form: crate::ManifestForm::File };
        let files = vec![crate::SourceFile { path: "a.onsa".into(), text: src.into() }];
        let mut loaded =
            Loaded::from_input(PackageInput { manifest: Some(manifest), files, ..Default::default() }).unwrap();
        let analyzed = crate::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        let c = build_analyzed(&loaded, &analyzed, "t").unwrap().unit.source;
        assert_eq!(c.matches("static __attribute__((section(\".data\")))").count(), 2, "{c}");
        assert!(c.lines().any(|l| l.starts_with("static const ") && l.contains("COPY = ")), "{c}");
    }

    /// R-617: some ABIs of 32 bits align a 64-bit scalar of a record to 4.
    #[test]
    fn wide_scalars_of_a_record_on_a_32_bit_target() {
        let src = "struct P { a: F64, b: I64, c: U64, d: U32 }\n@export\npub fn f(x: U32) -> U32 {\n  \
                   let p = P { a: 1.0, b: 2, c: 3, d: x }\n  p.d\n}\n";
        for (triple, n) in [("thumbv7em-none-eabihf", 3), ("host", 0)] {
            let text = format!(
                "[package]\nname = \"p\"\nedition = \"2026\"\n[export]\nprefix = \"p_\"\n[targets.t]\n\
                 kind = \"source\"\nlang = \"c\"\nplatform = \"{triple}\"\n"
            );
            let manifest = crate::ManifestSource { path: MANIFEST.into(), text, form: crate::ManifestForm::File };
            let files = vec![crate::SourceFile { path: "a.onsa".into(), text: src.into() }];
            let mut loaded =
                Loaded::from_input(PackageInput { manifest: Some(manifest), files, ..Default::default() }).unwrap();
            let analyzed = crate::analyze_loaded(&mut loaded).unwrap();
            let c = build_analyzed(&loaded, &analyzed, "t").unwrap().unit.source;
            assert_eq!(c.matches("_Alignas(8)").count(), n, "{triple}: {c}");
        }
    }

    #[test]
    fn size_limit_names_use_source_types() {
        let src = "use std.text.FixedStr
pub struct Half { a: [U8; 2147483648] }
pub fn f(o: Option[[[U8; 65536]; 65536]]) -> U32 { 0 }
pub fn g(s: FixedStr[4294967295]) -> U32 { 0 }
pub fn h(t: (Half, Half)) -> U32 { 0 }
";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = crate::check_loaded(&mut loaded).unwrap().diagnostics;
        assert_eq!(ds.len(), 3, "{ds:?}");
        for name in ["Option[[[U8; 65536]; 65536]]", "FixedStr[4294967295]", "Half"] {
            assert!(ds.iter().any(|d| d.code == Code::E0409 && d.message.contains(&format!("`{name}`"))), "{ds:?}");
        }
    }

    #[test]
    fn size_limit_reports_one_instance_and_keeps_an_independent_panic() {
        let src = "struct G[T] { small: U8, big: [T; 536870912], last: U32 }
fn f(a: G[F64], b: G[U64]) -> U8 { a.small + b.small }
const BAD: I32 = 1 / 0
";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let ds = crate::check_loaded(&mut loaded).unwrap().diagnostics;
        assert_eq!(ds.len(), 2, "{ds:?}");
        let d = ds.iter().find(|d| d.code == Code::E0409).unwrap();
        assert!(d.message.contains("G[F64]") || d.message.contains("G[U64]"), "{d:?}");
        assert_eq!(d.notes.len(), 1);
        assert!(d.notes[0].message.contains("big"), "{d:?}");
        assert!(ds.iter().any(|d| d.code == Code::E0419 && d.message.contains("division by zero")));
    }

    #[test]
    fn size_limit_is_independent_of_build_pointer_width() {
        let src = "pub fn f(a: [fn(F32) -> F32; 536870912]) -> U32 { a.len() }";
        let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let checked = crate::check_loaded(&mut loaded).unwrap().diagnostics;
        assert!(matches!(&checked[..], [d] if d.code == Code::E0409), "{checked:?}");
        let analyzed = crate::analyze_loaded(&mut loaded).unwrap();
        for triple in ["i686-unknown-linux-gnu", "aarch64-apple-darwin"] {
            let settings = TargetSettings {
                kind: "source".into(),
                platform: platform(triple).unwrap(),
                fp_ftz: false,
                panic: PanicMode::Trap,
                panic_messages: true,
                provides_alloc: false,
                bulk: false,
                fast_budget: None,
                bulk_budget: None,
                hot_section: None,
            };
            let Err(BuildError::Diagnostics { diagnostics, .. }) =
                guarded(&loaded, &analyzed, &settings, InterpRoots::Consts, None)
            else {
                panic!("expected an oversized type");
            };
            assert!(
                matches!(&diagnostics[..], [d] if d.code == Code::E0409 && d.message == checked[0].message),
                "{diagnostics:?}"
            );
        }
    }

    /// §12.4. Holders outside the reach do not prevent a split. The
    /// target stage removes their bodies, including uses of the old init.
    #[test]
    fn bulk_state_outside_the_reach() {
        let text = "pub flow d(x: F32 at sample) -> F32 at sample {\n  @mem(bulk) let y = delay~(x, 4096)\n  y\n}\n\
                    pub struct T {\n  s: (d.State, U8),\n}\npub struct A {\n  s: [d.State; 2],\n}\n\
                    pub fn t(x: T) -> U8 {\n  x.s.1\n}\npub fn a(x: A) -> U32 {\n  x.s.len()\n}\n\
                    @export\npub fn kept() -> U32 {\n  1\n}\n\
                    test \"d\" {\n  let s = d.init(44100.0)\n}\n";
        let target = onsa_core::target::Target { bulk: true, ..Default::default() };
        let lower = |text: &str| {
            let mut loaded = Loaded::from_input(PackageInput::single_file("a.onsa", text)).unwrap();
            let analyzed =
                crate::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
            crate::lower_and_evaluate(
                &analyzed,
                &LowerOptions::default(),
                &target,
                false,
                &mut None,
                &mut Default::default(),
            )
        };
        let Ok(module) = lower(text) else { panic!("the split of {text}") };
        assert!(module.fns.iter().find(|f| f.name == "a.kept").unwrap().body.is_some());
        for name in ["a.t", "a.a"] {
            assert!(module.fns.iter().find(|f| f.name == name).unwrap().body.is_none());
        }
        assert!(module.fns.iter().find(|f| f.test.is_some()).unwrap().body.is_none());
        let t = module.fn_(module.flows[0].fns.init).ret;
        assert_eq!(onsa_core::size_align(&module, module.bulk_of(t).unwrap().ty).0, 16384);
        // The unsplit state exceeds the limit even outside the reach (§4.1).
        let delay = "  @mem(bulk) let y = delay~(x, 536870912)\n  @mem(bulk) let z = delay~(y, 536870912)\n  z\n}\n";
        let Err(crate::LowerError::Diagnostics(diagnostics)) =
            lower(&format!("pub flow d(x: F32 at sample) -> F32 at sample {{\n{delay}"))
        else {
            panic!("expected an oversized region")
        };
        assert!(matches!(&diagnostics[..], [d] if d.code == Code::E0409 && d.span.start == 9), "{diagnostics:?}");

        // Only a borrowed parameter in a field's function type names the split state (§4.1).
        let flows = "flow small(x: F32 at sample) -> F32 at sample {
  let b = prev~(x > 0.0)
  @mem(bulk) let d = delay~(b, 2)
  if d { x } else { 0.0 }
}
flow mid(x: F32 at sample) -> F32 at sample { small~(x) }
pub flow tap(x: F32 at sample) -> F32 at sample {
  let v = par i in 0 ..< 110000000 { mid~(x) }
  v[0]
}
";
        assert!(lower(&format!("{flows}@export\npub fn kept() -> U32 {{ 1 }}")).is_ok());
        let use_type = "enum Choice { A, B(fn(tap.State) -> U32) }
fn f(c: Choice) -> U32 { 1 }
@export
pub fn kept() -> U32 { f(Choice.A) }";
        let Err(crate::LowerError::Diagnostics(ds)) = lower(&format!("{flows}{use_type}")) else {
            panic!("expected an oversized region")
        };
        let tap = flows.find("tap").unwrap();
        assert!(matches!(&ds[..], [d] if d.code == Code::E0409 && d.span.start as usize == tap), "{ds:?}");
    }

    /// S-154, S-827, §18.1: the build of a target reports the manifest's
    /// diagnostics and the E0200 of that target's values together, before
    /// the sources; another target's values are not its; a name not in the
    /// manifest is a usage error.
    #[test]
    fn a_build_stops_on_the_manifest_and_the_values_of_its_target_together() {
        let manifest = |extra: &str| {
            let text = format!(
                "[package]\nname = \"p\"\nedition = \"2026\"\n{extra}\
                 [targets.t]\nkind = \"exe\"\nplatform = \"host\"\n\
                 [targets.u]\nkind = \"staticlib\"\nplatform = \"host\"\n"
            );
            let source = crate::ManifestSource { path: MANIFEST.into(), text, form: crate::ManifestForm::File };
            let files = vec![crate::SourceFile { path: "a.onsa".into(), text: "pub fn f() -> I32 { 1 }\n".into() }];
            Loaded::from_input(PackageInput { manifest: Some(source), files, ..Default::default() }).unwrap()
        };
        let codes = |loaded: &Loaded, target: &str| match resolve_target(loaded, target) {
            Err(BuildError::Manifest { diagnostics, .. }) => diagnostics.iter().map(|d| d.code).collect(),
            Ok(_) => Vec::new(),
            Err(e) => panic!("{e:?}"),
        };
        let clean = manifest("");
        assert_eq!(codes(&clean, "t"), [Code::E0200]);
        assert_eq!(codes(&clean, "u"), []);
        assert!(matches!(resolve_target(&clean, "v"), Err(BuildError::Usage(m)) if m.contains("no target `v`")));
        let broken = manifest("colour = 1\n");
        assert_eq!(codes(&broken, "t"), [Code::E1102, Code::E0200]);
        assert_eq!(codes(&broken, "u"), [Code::E1102]);
        assert_eq!(broken.manifest_diagnostics().len(), 1, "the check reports the E1102 alone");
    }

    /// S-832, §14.2: `prefix` is required by a build whose package has
    /// `@export` items, after the check of its sources (an error of the check
    /// is reported alone); not by a package without them, whose build reads
    /// no prefix (R-121 (1)); the check does not report it.
    #[test]
    fn a_build_with_exports_needs_a_prefix_after_the_check() {
        let package = |export: &str, src: &str| {
            let text = format!(
                "[package]\nname = \"p\"\nedition = \"2026\"\n{export}[targets.t]\nkind = \"source\"\nlang = \"c\"\n\
                 platform = \"host\"\n"
            );
            let source = crate::ManifestSource { path: MANIFEST.into(), text, form: crate::ManifestForm::File };
            let files = vec![crate::SourceFile { path: "a.onsa".into(), text: src.into() }];
            let mut loaded =
                Loaded::from_input(PackageInput { manifest: Some(source), files, ..Default::default() }).unwrap();
            assert!(loaded.manifest_diagnostics().is_empty());
            let analyzed =
                crate::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
            (loaded, analyzed)
        };
        let build = |export: &str, src: &str| {
            let (loaded, analyzed) = package(export, src);
            build_analyzed(&loaded, &analyzed, "t")
        };
        let exported = "@export\npub fn f() -> I32 {\n  1\n}\n";
        match build("", exported) {
            Err(BuildError::Manifest { diagnostics, .. }) => {
                let found: Vec<(Code, &str, usize)> =
                    diagnostics.iter().map(|d| (d.code, d.message.as_str(), d.fixes.len())).collect();
                assert_eq!(found, [(Code::E1104, "missing key `export.prefix`", 1)]);
            }
            other => panic!("{other:?}"),
        }
        let broken = "@export\npub fn f() -> I32 {\n  true\n}\n";
        match build("", broken) {
            Err(BuildError::Diagnostics { diagnostics, .. }) => {
                assert!(diagnostics.iter().all(|d| d.code != Code::E1104), "{diagnostics:?}")
            }
            other => panic!("{other:?}"),
        }
        let out = build("[export]\nprefix = \"vc_\"\n", exported).unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(out.prefix.as_deref(), Some("vc_"));
        assert_eq!(out.unit.fns.iter().map(|f| f.symbol.as_str()).collect::<Vec<_>>(), ["vc_f"]);
        let codes = |r: Result<BuildOutput, BuildError>| match r {
            Err(BuildError::Manifest { diagnostics, .. } | BuildError::Diagnostics { diagnostics, .. }) => {
                diagnostics.iter().map(|d| d.code).collect::<Vec<_>>()
            }
            other => panic!("{other:?}"),
        };
        // §18.1: the source check includes the instance limit reported by lowering.
        let growth = "fn g[T: Copy](x: T) -> U32 { g(Some(x)) }\n@export pub fn root() -> U32 { g(1) }\n";
        let (loaded, analyzed) = package("", growth);
        let checked = crate::lower_for_check(&analyzed, crate::Purpose::Check).unwrap();
        assert_eq!(checked.diagnostics().iter().map(|d| d.code).collect::<Vec<_>>(), [Code::E0422]);
        assert_eq!(codes(build_analyzed(&loaded, &analyzed, "t")), [Code::E0422]);
        // An E0610 of the build too (the target provides no `Alloc`): the E1104 first, as the check
        // passes; the E0610 after the `prefix` is written (S-832, §18.1: the check of the sources is the check's).
        let alloc = "@export\npub fn f() -> U32 uses {Alloc} {\n  2\n}\n";
        assert_eq!(codes(build("", alloc)), [Code::E1104]);
        assert_eq!(codes(build("[export]\nprefix = \"vc_\"\n", alloc)), [Code::E0610]);
        // R-622: placement can fail even before the effect check.
        let flow = "@export pub flow f(x: F32 at sample) -> F32 at sample { delay~(x, 4) }\n";
        let budget = "[targets.t.memory]\nfast_budget = 1\n";
        assert_eq!(codes(build(budget, flow)), [Code::E1104]);
        assert_eq!(codes(build(&format!("{budget}[export]\nprefix = \"vc_\"\n"), flow)), [Code::E0820]);
        // No `@export`: no prefix, none read, and no name of the export (no header, no `take_panic`).
        let out = build("", "pub fn f() -> I32 {\n  1\n}\n").unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!((out.prefix, out.unit.headers.len()), (None, 0));
        assert!(!out.unit.source.contains("take_panic"));
    }

    /// §14.2, §18.1: even after S-67 reduction, three exports sharing all
    /// their names give three pairs, the last two with the same primary span.
    #[test]
    fn each_pair_of_exports_sharing_a_name_is_reported() {
        let text = "[package]\nname = \"p\"\nedition = \"2026\"\n[export]\nprefix = \"p_\"\n\
                    [targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n";
        let manifest =
            crate::ManifestSource { path: MANIFEST.into(), text: text.into(), form: crate::ManifestForm::File };
        let flow = "@export pub flow tone(x: F32 at sample) -> F32 at sample { x }\n";
        let files = ["a.onsa", "b.onsa", "c.onsa"]
            .into_iter()
            .map(|path| crate::SourceFile { path: path.into(), text: flow.into() })
            .collect();
        let mut loaded =
            Loaded::from_input(PackageInput { manifest: Some(manifest), files, ..Default::default() }).unwrap();
        let analyzed = crate::analyze_loaded(&mut loaded).unwrap();
        let Err(BuildError::Diagnostics { diagnostics, .. }) = build_analyzed(&loaded, &analyzed, "t") else {
            panic!("expected conflicting exports");
        };
        let a = &analyzed.analysis;
        let at = |i: usize| a.def(a.exports[i]).name_span;
        assert_eq!(diagnostics.len(), 3, "{diagnostics:?}");
        for (later, earlier) in [(1, 0), (2, 0), (2, 1)] {
            assert!(diagnostics.iter().any(|d| d.code == Code::E1011
                && d.span == at(later)
                && d.notes[0].span == Some(at(earlier))
                && d.fixes.is_empty()));
        }
    }

    #[test]
    fn target_settings_defaults() {
        let target = |kind: &str, platform: &str| ManifestTarget {
            kind: Spanned::new(kind.into()),
            platform: Some(Spanned::new(platform.into())),
            ..Default::default()
        };
        let t = target("staticlib", "host");
        let s = TargetSettings::from_manifest("t", &t).unwrap();
        assert_eq!(s.panic, PanicMode::Poison);
        assert!(!s.provides_alloc);
        let t = target("source", "riscv64-unknown-linux-gnu");
        let mut s = TargetSettings::from_manifest("t", &t).unwrap();
        assert_eq!(s.fp_mode(), Some(onsa_interp::FpMode::Strict));
        s.fp_ftz = true;
        assert_eq!(s.fp_mode(), None);
        let t = target("staticlib", "thumbv7em-none-eabihf");
        assert_eq!(TargetSettings::from_manifest("t", &t).unwrap().panic, PanicMode::Reset);
        // Every value of `panic` the manifest takes is a mode (the check of the
        // manifest stops the others, E1103).
        for &p in crate::manifest::table::PANIC {
            let t = ManifestTarget { panic: Some(Spanned::new(p.into())), ..target("staticlib", "host") };
            assert!(TargetSettings::from_manifest("t", &t).is_ok(), "{p}");
        }
    }
}
