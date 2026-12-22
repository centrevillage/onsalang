//! Checks and extra files of a plugin target (§14.3).

use std::collections::{HashMap, HashSet};
use std::fs;

use onsa_backend_c::CUnit;
use onsa_backend_c::plugin::{Plugin, glue};
use onsa_core::export::{ExportPlan, Signal, event_inputs};
use onsa_core::params::ParamInputMeta;
use onsa_core::{FloatKind, Module, ParamInfo, ParamKey, ParamKind, ParamNumber, StdEvent, TyKind};
use onsa_diag::unsupported::Feature;
use onsa_diag::{Code, Diagnostic, Stage};
use onsa_sema::{Clock, def::InputMeta};
use onsa_syntax::ast::ItemKind;

use crate::build::{BuildError, BuildReport, TargetSettings, compile};
use crate::{Analyzed, Loaded};

const WRAPPER: &str = "onsa__clap.c";

/// §14.3: check each named flow once, using the same ports and evaluated
/// metadata as the wrapper. Report the first unsupported bus of each flow.
pub(super) fn check(analyzed: &Analyzed, module: &Module, plan: &ExportPlan) -> Vec<Diagnostic> {
    let named: HashSet<_> = analyzed.plugin_flows.iter().flatten().copied().collect();
    let a = &analyzed.analysis;
    let mut ds = Vec::new();
    let bus = |s: &Signal| {
        matches!(module.tys.kind(s.elem), TyKind::Float(FloatKind::F32)) && matches!(s.channels, None | Some(2))
    };
    for (&(id, _), export) in module.exports.flows.iter().zip(&plan.flows) {
        if !named.contains(&id) {
            continue;
        }
        let def = a.def(id);
        let flow = def.as_flow().unwrap();
        let ast = &a.ast(&analyzed.pkg, def.module).unwrap().parsed.ast;
        let ItemKind::Flow(decl) = &ast.item(def.item.unwrap()).kind else { unreachable!() };
        // SPEC-GAP(S-1473): report at the input or output type, or at the attribute for a `@param`.
        let inputs = |clock| {
            flow.inputs
                .iter()
                .zip(&decl.params)
                .filter(move |(i, _)| i.caller_clock() == clock)
                .map(|(i, p)| (i, ast.ty(p.ty.unwrap()).span))
        };
        let output = ast.ty(decl.ret).span;
        if let Some((_, at)) = inputs(Clock::Init).next() {
            ds.push(Feature::PluginConfig.diagnostic(Stage::Build, at, &[]));
        }
        let ins = export.input.iter().flat_map(|p| &p.signals).zip(inputs(Clock::SAMPLE)).map(|(s, (_, at))| (s, at));
        let outs = export.output.iter().flat_map(|p| &p.signals).map(|s| (s, output));
        if let Some((_, at)) = ins.chain(outs).find(|(s, _)| !bus(s)) {
            ds.push(Feature::PluginBus.diagnostic(Stage::Build, at, &[]));
        }
        for ((i, at), (_, _, meta)) in inputs(Clock::Param).zip(&export.params) {
            match (&i.meta, meta) {
                (Some(InputMeta::Param(attr)), Some(ParamInputMeta::Param(p))) => {
                    if let Some(msg) = param_error(p) {
                        ds.push(Diagnostic::new(Stage::Build, Code::E0809, attr.span, msg));
                    }
                }
                // M10-03: remove the host restriction.
                (Some(InputMeta::Host(_)), _) => ds.push(Feature::PluginHost.diagnostic(Stage::Build, at, &[])),
                _ => unreachable!(),
            }
        }
        let events = event_inputs(module, &module.flows[export.flow].fns);
        for ((k, _, _), input) in flow.event_inputs().zip(events) {
            if matches!(module.std_event(input.declared), Some(StdEvent::MidiMessage | StdEvent::TransportEvent)) {
                continue;
            }
            let at = ast.ty(decl.params[k].ty.unwrap()).span;
            ds.push(Feature::PluginEvents.diagnostic(Stage::Build, at, &[]));
        }
        if export.event_out.is_some_and(|o| !matches!(module.std_event(o.value), Some(StdEvent::MidiMessage))) {
            ds.push(Feature::PluginEvents.diagnostic(Stage::Build, output, &[]));
        }
    }
    ds
}

fn param_error(p: &ParamInfo) -> Option<&'static str> {
    use ParamNumber::Int;
    if p.kind == ParamKind::Bool {
        return None;
    }
    let (Some(min), Some(max)) = (p.number(ParamKey::Min), p.number(ParamKey::Max)) else {
        return Some("a numeric plugin `@param` requires both `min` and `max` (§11.7)");
    };
    if let (Int(min), Int(max), Int(step)) = (min, max, p.number(ParamKey::Step).unwrap_or(Int(1)))
        && max - min > step * (1 << 24)
    {
        return Some("an integer plugin `@param` requires `(max - min) / step <= 2^24` (§11.7)");
    }
    None
}

/// Files to add to the source build after the plugin checks.
pub(super) fn clap_files(
    loaded: &Loaded,
    analyzed: &Analyzed,
    module: &Module,
    plan: &ExportPlan,
    header: &str,
) -> Vec<(String, String)> {
    let indices: HashMap<_, _> = module.exports.flows.iter().enumerate().map(|(i, &(def, _))| (def, i)).collect();
    let rows = &loaded.manifest().unwrap().plugins;
    let plugins = rows.iter().zip(&analyzed.plugin_flows).map(|(p, def)| Plugin {
        flow: indices[&def.unwrap()],
        id: &p.id.value,
        name: &p.name.value,
        vendor: &p.vendor.value,
        version: &p.version.value,
        category: &p.category.value,
    });
    let mut files = vec![
        ("onsa__plugin.h".into(), include_str!("../../../runtime/c/plugin/onsa__plugin.h").into()),
        ("onsa__glue.h".into(), glue(header, plan, plugins)),
        (WRAPPER.into(), include_str!("../../../runtime/c/plugin/onsa__clap.c").into()),
    ];
    macro_rules! headers {
        ($($path:literal),* $(,)?) => {
            $(files.push((
                concat!("clap/", $path).into(),
                include_str!(concat!("../../../runtime/third_party/clap/", $path)).into(),
            ));)*
        };
    }
    headers!(
        "audio-buffer.h",
        "entry.h",
        "events.h",
        "ext/audio-ports.h",
        "ext/latency.h",
        "ext/log.h",
        "ext/note-ports.h",
        "ext/params.h",
        "ext/state.h",
        "ext/tail.h",
        "factory/plugin-factory.h",
        "fixedpoint.h",
        "host.h",
        "id.h",
        "plugin-features.h",
        "plugin.h",
        "private/macros.h",
        "private/std.h",
        "process.h",
        "stream.h",
        "string-sizes.h",
        "version.h",
        "LICENSE",
    );
    files
}

/// §14.3: replace just this bundle, including any old signature.
pub(super) fn bundle(
    loaded: &Loaded,
    settings: &TargetSettings,
    prefix: &str,
    report: &mut BuildReport,
) -> Result<(), BuildError> {
    // Keep the executable's final name for the linker's code signature.
    let tmp = report.out_dir.join(format!(".onsa-clap-{}", std::process::id()));
    fs::create_dir(&tmp).map_err(|e| BuildError::Usage(format!("cannot create {}: {e}", tmp.display())))?;
    let result = build_bundle(loaded, settings, prefix, report, &tmp);
    let cleanup =
        fs::remove_dir_all(&tmp).map_err(|e| BuildError::Usage(format!("cannot remove {}: {e}", tmp.display())));
    result.and(cleanup)
}

fn build_bundle(
    loaded: &Loaded,
    settings: &TargetSettings,
    prefix: &str,
    report: &mut BuildReport,
    tmp: &std::path::Path,
) -> Result<(), BuildError> {
    let dir = &report.out_dir;
    let stem = CUnit::stem(prefix, &loaded.name);
    let name = format!("{stem}.clap");
    let path = dir.join(&name);
    let (exe, flags): (_, &[&str]) = if cfg!(target_os = "macos") {
        let contents = format!("{name}/Contents");
        let macos = tmp.join(&contents).join("MacOS");
        fs::create_dir_all(&macos).map_err(|e| BuildError::Usage(format!("cannot create {}: {e}", macos.display())))?;
        let plist = format!("{contents}/Info.plist");
        fs::write(tmp.join(&plist), info_plist(&stem))
            .map_err(|e| BuildError::Usage(format!("cannot write {}: {e}", tmp.join(&plist).display())))?;
        report.files.push(plist);
        (format!("{contents}/MacOS/{stem}"), &["-bundle"])
    } else if cfg!(target_os = "linux") {
        // Linux: avoid lazy TLS allocation on the audio thread's first process call (R-646).
        (name.clone(), &["-shared", "-fPIC", "-ftls-model=initial-exec"])
    } else {
        (name.clone(), &["-shared", "-fPIC"])
    };
    compile(loaded, settings, |cmd| {
        cmd.arg("-fvisibility=hidden")
            .args(flags)
            .arg(dir.join(CUnit::source_name(prefix, &loaded.name)))
            .arg(dir.join(WRAPPER))
            .arg("-o")
            .arg(tmp.join(&exe))
            .arg("-lm");
    })?;

    match path.symlink_metadata() {
        Ok(meta) if meta.is_dir() => fs::remove_dir_all(&path),
        Ok(_) => fs::remove_file(&path),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e),
    }
    .map_err(|e| BuildError::Usage(format!("cannot remove {}: {e}", path.display())))?;

    fs::rename(tmp.join(&name), &path)
        .map_err(|e| BuildError::Usage(format!("cannot install {}: {e}", path.display())))?;
    report.files.push(exe);
    Ok(())
}

fn info_plist(stem: &str) -> String {
    let id = stem.replace('_', "-");
    format!(
        r#"<?xml version="1.0" encoding="UTF-8"?>
<plist version="1.0">
<dict>
  <key>CFBundleIdentifier</key><string>onsa.{id}</string>
  <key>CFBundleExecutable</key><string>{stem}</string>
  <key>CFBundleName</key><string>{stem}</string>
  <key>CFBundlePackageType</key><string>BNDL</string>
  <key>CFBundleInfoDictionaryVersion</key><string>6.0</string>
</dict>
</plist>
"#
    )
}
