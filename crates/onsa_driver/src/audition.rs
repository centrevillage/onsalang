//! Build just the named flow for audition (§18.2).
mod host;

use crate::build::{build_error, locator};
use crate::flow_plan::{self, probes};
use crate::manifest::table::{SOURCE, WASM};
use crate::{Analyzed, BuildError, Loaded, LowerError, ManifestTarget, Purpose, Spanned, TargetSettings};
use onsa_backend_c::{CUnit, EmitOptions};
use onsa_core::Module;
use onsa_core::export::{self, ExportNames, ExportPlan};

#[derive(Clone, Copy, Debug)]
pub enum AuditionForm {
    C,
    Wasm,
}

#[derive(Debug)]
pub struct Audition {
    pub revised: Option<Box<Analyzed>>,
    pub module: Module,
    pub plan: ExportPlan,
    /// The §14.4 JSON with the selected platform's layout.
    pub table: String,
    pub files: Vec<(String, Vec<u8>)>,
}

/// `flow` is a §18.2 name in the scope of `loaded.focus_module()`.
/// If a param input has no metadata, the caller must supply params on
/// the first process call after init or recovery from a failure.
pub fn audition(loaded: &Loaded, analyzed: &Analyzed, flow: &str, form: AuditionForm) -> Result<Audition, BuildError> {
    audition_with_probes(loaded, analyzed, flow, form, false)
}

pub fn audition_with_probes(
    loaded: &Loaded,
    analyzed: &Analyzed,
    flow: &str,
    form: AuditionForm,
    probes: bool,
) -> Result<Audition, BuildError> {
    let prepared = prepare(loaded, analyzed, flow, form, probes, None)?;
    emit(loaded, &loaded.name, form, prepared)
}

/// The Core of `flow` lowered for audition to wasm32 without probes: of the
/// copies `build` notes (S-1539 (3)).
pub fn audition_module(loaded: &Loaded, analyzed: &Analyzed, flow: &str) -> Result<Module, BuildError> {
    prepare(loaded, analyzed, flow, AuditionForm::Wasm, false, None).map(|(m, ..)| m)
}

impl Audition {
    pub fn root(&self) -> usize {
        root(&self.plan)
    }

    pub fn missing_sets(&self, set: &[(String, String)]) -> Vec<&str> {
        missing_sets(&self.module, self.root(), set)
    }
}

/// §18.2: Config then Params. A supplied ID counts even before grouped values can be used.
fn missing_sets<'a>(m: &'a Module, i: usize, set: &[(String, String)]) -> Vec<&'a str> {
    let flow = &m.flows[i];
    let rows = m.knobs[&flow.fns.flow.flow].rows.as_ref().unwrap();
    let given: std::collections::HashSet<_> = set.iter().map(|(name, _)| name.as_str()).collect();
    let init = flow.init.iter().map(|(name, _)| name.as_str());
    let knobs = rows.iter().filter(|p| p.default.is_none()).map(|p| p.id.as_str());
    init.chain(knobs).filter(|name| !given.contains(name)).collect()
}

fn root(plan: &ExportPlan) -> usize {
    plan.flows[0].flow
}

const PREFIX: &str = "play_";
type Prepared = (Module, ExportPlan, TargetSettings, Option<Box<Analyzed>>);

fn prepare(
    loaded: &Loaded,
    analyzed: &Analyzed,
    flow: &str,
    form: AuditionForm,
    probes: bool,
    probe_set: Option<&[(String, String)]>,
) -> Result<Prepared, BuildError> {
    let error = |e| build_error(loaded, e);
    crate::guard(|| {
        // SPEC-GAP(S-1509): require a clean package, then check only the selected boundary.
        if !analyzed.diagnostics.is_empty() {
            return Err(error(LowerError::Diagnostics(analyzed.diagnostics.clone())));
        }
        let id =
            crate::graph::find_flow(analyzed, flow, loaded.focus_module().as_deref()).map_err(BuildError::Usage)?;
        let a = &analyzed.analysis;
        if let Some(ds) = a.export_errors.get(&id) {
            let files = analyzed.pkg.modules.iter().map(|m| (m.file, &m.parsed.units));
            let mut ds = crate::reduce::per_unit(files, ds.clone()).diagnostics;
            onsa_sema::rename_fixes(&analyzed.pkg, a, &mut ds);
            crate::fill_found(&loaded.sources, &mut ds);
            let def = a.def(id);
            let inputs = &def.as_flow().unwrap().inputs;
            let mut shown = false;
            for d in &mut ds {
                use onsa_diag::{Code, unsupported::Feature};
                let value_input = match (d.code, d.feature) {
                    (Code::E0809, _) => true, // An unannotated param with an unsupported type.
                    // E0810 also covers clocks and event types.
                    (Code::E0810, _) | (_, Some(Feature::ExportAggregate)) => inputs.iter().any(|i| {
                        i.caller_clock() == onsa_sema::Clock::Init && i.span.contains(d.span.start)
                    }),
                    _ => false,
                };
                let mut note = onsa_diag::Note::at(def.name_span, "built as if it had `@export` (§14.2).");
                if value_input && !shown {
                    shown = true;
                    note.message.push_str(" Try a wrapper that builds the value, for example \
                        `flow demo(x: F32 at sample, fc: F32 at param) -> F32 at sample { svf~(x, coefs(fc, sample_rate())) }`");
                }
                d.notes.push(note);
            }
            return Err(error(LowerError::Diagnostics(ds)));
        }

        // SPEC-GAP(S-1509): strict, hosted defaults, independent of the manifest targets.
        let (kind, platform) = match form {
            AuditionForm::C => (SOURCE, Some(Spanned::new(crate::host_triple()))),
            AuditionForm::Wasm => (WASM, None),
        };
        let target = ManifestTarget { kind: Spanned::new(kind.into()), platform, ..Default::default() };
        let settings = TargetSettings::from_manifest("play", &target)?;
        let mut checked = crate::lower_for_check(analyzed, Purpose::Audition(&settings, id, probes)).map_err(error)?;
        let revised = checked.revised.take();
        let module = checked.into_core().map_err(|ds| error(LowerError::Diagnostics(ds)))?;
        for &(_, i) in &module.exports.flows {
            if let Some(d) = export::unsupported_knobs(&module, &module.flows[i], "audition") {
                if let Some(set) = probe_set {
                    let missing = missing_sets(&module, i, set);
                    if !missing.is_empty() {
                        return Err(BuildError::Usage(format!("missing --set for {}", missing.join(", "))));
                    }
                }
                return Err(error(LowerError::Diagnostics(vec![d])));
            }
        }
        let names = ExportNames::from_core(&module, Some(PREFIX), settings.provides_alloc);
        let plan = export::plan(&module, settings.panic, names);
        Ok((module, plan, settings, revised))
    })
    .map_err(|e| error(LowerError::Internal(e)))?
}

fn emit(loaded: &Loaded, package: &str, form: AuditionForm, prepared: Prepared) -> Result<Audition, BuildError> {
    let (module, plan, settings, revised) = prepared;
    let error = |e| build_error(loaded, e);
    crate::guard(|| {
        let diagnostics = |ds| error(LowerError::reported(ds));
        let (table, files) = match form {
            AuditionForm::C => {
                let opts = EmitOptions {
                    package: package.into(),
                    prefix: plan.export_prefix.clone(),
                    locate: Some(locator(&loaded.sources)),
                    cflags: settings.platform.cflags,
                    ..Default::default()
                };
                let unit = onsa_backend_c::emit(&module, &plan, &opts).map_err(diagnostics)?;
                let files = unit.files(&opts).into_iter().map(|(name, text)| (name, text.into_bytes())).collect();
                (onsa_backend_wasm::table(&module, &plan), files)
            }
            AuditionForm::Wasm => {
                let (bytes, table) =
                    onsa_backend_wasm::emit_with_table(&module, &plan, &loaded.sources).map_err(diagnostics)?;
                let stem = CUnit::stem(PREFIX, &loaded.name);
                (table, vec![(format!("{stem}.wasm"), bytes)])
            }
        };
        Ok(Audition { module, plan, table, files, revised })
    })
    .map_err(|e| error(LowerError::Internal(e)))?
}

pub struct Probe<'a> {
    pub leaf: Option<probes::Leaf>,
    pub misses: Vec<(&'a str, Vec<probes::ProbeBody>)>,
    prepared: Prepared,
}

impl Probe<'_> {
    pub fn emit(self, loaded: &Loaded) -> Result<Audition, BuildError> {
        // A single file's stem need not be safe in a C include directive.
        emit(loaded, host::PACKAGE, AuditionForm::C, self.prepared)
    }
}

/// Try each split before emitting C. Keep missed paths for the CLI to
/// report with the signal list, which can be too large for a String.
pub fn probe_loaded<'a>(loaded: &mut Loaded, name: &'a str, set: &[(String, String)]) -> Result<Probe<'a>, BuildError> {
    let analyzed = crate::graph::analyze_clean(loaded)?;
    let internal = |e| build_error(loaded, LowerError::Internal(e));
    crate::guard(|| {
        let mut selected: Option<Probe> = None;
        let mut hits = vec![];
        let mut errors = vec![];
        let mut diagnostic = None;
        for end in name.match_indices('.').map(|(i, _)| i).chain([name.len()]) {
            let (flow, rest) = name.split_at(end);
            let path = rest.strip_prefix('.').unwrap_or_default();
            let prepared = match prepare(loaded, &analyzed, flow, AuditionForm::C, true, Some(set)) {
                Ok(p) => p,
                Err(BuildError::Usage(e)) => {
                    // Keep the short-name candidates and paths outside the selected module.
                    if errors.is_empty() || crate::graph::find_flow(&analyzed, flow, None).is_ok() {
                        errors.push(e);
                    }
                    continue;
                }
                Err(e @ BuildError::Diagnostics { .. }) => {
                    diagnostic = Some(e);
                    continue;
                }
                Err(e) => return Err(e),
            };
            let root = root(&prepared.1);
            let (_, table) = flow_plan::with_probes(
                prepared.3.as_deref().unwrap_or(&analyzed),
                &prepared.0,
                root,
                Some(&loaded.sources),
            )
            .map_err(internal)?;
            let (leaf, misses) = match probes::resolve(&table, path) {
                Ok(leaf) => {
                    hits.push(format!("{flow} / {path}"));
                    (Some(leaf), vec![])
                }
                // A signal not kept is found too: another split naming it is ambiguous.
                Err(e) if e.ambiguous() || e.missing() => {
                    hits.push(if e.missing() { format!("{flow} / {path}") } else { format!("{flow} / {e}") });
                    (None, vec![(path, table)])
                }
                Err(_) if !hits.is_empty() => continue,
                Err(_) => {
                    if let Some(first) = &mut selected {
                        first.misses.push((path, table));
                        continue;
                    }
                    (None, vec![(path, table)])
                }
            };
            selected = Some(Probe { leaf, prepared, misses });
        }
        if hits.len() > 1 {
            return Err(BuildError::Usage(format!("ambiguous probe: {}", hits.join(", "))));
        }
        selected.ok_or_else(|| diagnostic.unwrap_or_else(|| BuildError::Usage(errors.join("\n"))))
    })
    .map_err(internal)?
}
