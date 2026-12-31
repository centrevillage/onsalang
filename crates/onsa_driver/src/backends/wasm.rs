//! One module for the selected renders, including private flows (§13.4).
use super::{Backends, CcError, TestOptions};
use onsa_core::{CTy, Module, TyKind, TypeDefKind, dump, export};
use onsa_diag::{Diagnostic, SourceMap, Stage, unsupported::Feature};
use std::{fs, path::Path};

fn supported(m: &Module, ty: CTy) -> bool {
    let ty = m.event_storage(ty);
    match *m.tys.kind(ty) {
        TyKind::Unit => true,
        TyKind::Array(t, _) => supported(m, t),
        TyKind::Tuple(ref ts) => ts.iter().all(|&t| supported(m, t)),
        TyKind::Struct(id) => {
            matches!(&m.ty(id).kind, TypeDefKind::Struct { fields } if fields.iter().all(|&(_, t)| supported(m, t)))
        }
        _ => m.tys.is_scalar(ty),
    }
}

pub(crate) fn prepare(
    sources: &SourceMap,
    m: &Module,
    opts: &TestOptions,
    flows: &[usize],
    ds: &mut Vec<Diagnostic>,
) -> Option<Vec<u8>> {
    if flows.is_empty() || opts.backends == Some(Backends::C) || opts.fp != onsa_interp::FpMode::Strict {
        return None;
    }
    // Private init, param and event ports can carry types outside the scalar ABI.
    for &i in flows {
        let f = &m.flows[i];
        let out = f.out_per_frame.map(|_| {
            let TyKind::Tuple(ts) = m.tys.kind(f.outputs[0].1) else { unreachable!() };
            ts[1]
        });
        let mut types = f
            .init
            .iter()
            .map(|x| x.1)
            .chain(
                f.params
                    .iter()
                    .enumerate()
                    .filter_map(|(j, x)| m.knobs[&f.fns.flow.flow].ranges[j].is_empty().then_some(x.1)),
            )
            .chain(export::event_inputs(m, &f.fns).map(|x| x.declared))
            .chain(out);
        if let Some(t) = types.find(|&t| !supported(m, t)) {
            ds.push(Feature::WasmRender.diagnostic(Stage::Build, f.name_span, &[&dump::type_name(m, t)]));
        }
    }
    if !ds.is_empty() {
        return None;
    }
    match onsa_backend_wasm::emit_for_test(m, &export::test_plan(m, flows), sources) {
        Ok(bytes) => Some(bytes),
        Err(errors) => {
            ds.extend(errors);
            None
        }
    }
}

pub(super) fn write(dir: &Path, bytes: Vec<u8>, _opts: &TestOptions) -> Result<(), CcError> {
    let script = include_str!("../../../../runtime/js/onsa_test_host.js");
    #[cfg(test)]
    let script = {
        let mut script = script.to_owned();
        if let Some(edit) = _opts.edit_wasm {
            edit(&mut script);
        }
        script
    };
    for (name, data) in [("unit.wasm", bytes.as_slice()), ("host.cjs", script.as_bytes())] {
        let path = dir.join(name);
        fs::write(&path, data).map_err(|e| CcError::Environment(format!("cannot write {}: {e}", path.display())))?;
    }
    Ok(())
}
