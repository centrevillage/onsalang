//! An audition of an exported flow has the same Core and ABI (§11.6, §14.2, §14.4).
use onsa_core::export::{self, ExportNames};
use onsa_core::{InterpRoots, Module, Parts, TyKind, dump_item, reach};
use onsa_driver::{AuditionForm, Loaded, ManifestForm, ManifestSource, PackageInput, Purpose};
use serde_json::Value;
use std::collections::HashSet;

// Follow just the selected entry points, including the event output wrapper.
fn reached(m: &mut Module, name: &str) -> String {
    m.exports.flows.retain(|&(_, i)| m.flows[i].name == name);
    assert_eq!(m.exports.flows.len(), 1);
    m.exports.fns.clear();
    let r = reach(m, &export::roots(m));
    assert!(!r.fns.is_empty());
    let mut items = Vec::new();
    let mut types = Vec::new();
    for id in &r.fns {
        let f = m.fn_(*id);
        items.push(&f.name);
        types.push(f.ret);
        types.extend(f.locals.iter().map(|l| l.ty));
    }
    r.walk(m, &mut |e| types.push(e.ty));
    let parts = Parts { tys: &m.tys, types: &m.types };
    let mut seen = HashSet::new();
    while let Some(t) = types.pop() {
        if seen.insert(t) {
            let kind = m.tys.kind(t);
            if let TyKind::Struct(id) | TyKind::Enum(id) = kind {
                items.push(&m.ty(*id).name);
            }
            types.extend(kind.parts());
            parts.each(t, &mut |_, part| types.push(part));
        }
    }
    items.sort();
    items.into_iter().map(|n| dump_item(m, n)).collect()
}

#[test]
fn audition_matches_exported_flow() {
    onsa_diag::stack::run(|| {
        for (file, flow) in [
            ("conformance/voice", "voice"),
            ("conformance/echo", "echo"),
            ("host/event_api_in_c", "gain"),
            ("conformance/relax_ev", "scaled"),
            ("conformance/up_chain", "up_down"),
            ("conformance/unison", "unison"),
            ("conformance/host_defaults", "meter"),
            ("conformance/boundary", "mixed"),
        ] {
            let path = onsa_tests::case::repo_root().join(format!("tests/{file}.onsa"));
            let src = std::fs::read_to_string(path).unwrap();
            let mut input = PackageInput::single_file("dsp.onsa", src);
            input.manifest = Some(ManifestSource {
                path: "onsa.toml".into(),
                form: ManifestForm::File,
                text: r#"[package]
name = "sound"
edition = "2026"
[export]
prefix = "snd_"
[targets.host]
kind = "source"
platform = "host"
lang = "c"
[targets.web]
kind = "wasm-worklet"
"#
                .into(),
            });
            let mut loaded = Loaded::from_input(input).unwrap();
            let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
            let name = format!("dsp.{flow}");
            for (target, roots, form) in [
                ("host", InterpRoots::Consts, AuditionForm::C),
                ("web", InterpRoots::ConstsAndExports, AuditionForm::Wasm),
            ] {
                let settings = onsa_driver::resolve_target(&loaded, target).unwrap().settings;
                let mut m = onsa_driver::lower_evaluated(&a, Purpose::Build(&settings, roots)).unwrap();
                let mut ds = vec![];
                let names = ExportNames::checked(&a.analysis, Some("snd_"), false, &mut ds);
                assert!(ds.is_empty());
                let plan = export::plan(&m, settings.panic, names);
                let table: Value = serde_json::from_str(&onsa_backend_wasm::table(&m, &plan)).unwrap();
                let mut expected =
                    table["flows"].as_array().unwrap().iter().find(|v| v["flow"] == name).unwrap().clone();
                assert_eq!(expected["name"], format!("snd_{flow}"));
                expected["name"] = format!("play_{flow}").into();
                let mut result = onsa_driver::audition(&loaded, &a, flow, form).unwrap();
                let got: Value = serde_json::from_str(&result.table).unwrap();
                assert_eq!(got["flows"].as_array().unwrap(), &[expected], "{name} {target}");
                assert_eq!(reached(&mut result.module, &name), reached(&mut m, &name), "{name} {target}");
            }
        }
    });
}
