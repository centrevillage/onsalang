//! The public wasm32 module (§14.4).
use crate::build::{build_error, prepare};
use crate::{Analyzed, BuildError, Loaded, LowerError, TargetSettings, guard};
use onsa_core::InterpRoots;

type Artifacts = (Option<String>, Vec<(String, Vec<u8>)>);

pub(crate) fn build(loaded: &Loaded, analyzed: &Analyzed, settings: &TargetSettings) -> Result<Artifacts, BuildError> {
    guard(|| {
        let (module, plan, _) = prepare(loaded, analyzed, settings, InterpRoots::ConstsAndExports)?;
        let Some(prefix) = &plan.export_prefix else {
            return Ok((None, Vec::new()));
        };
        let bytes = onsa_backend_wasm::emit(&module, &plan, &loaded.sources)
            .map_err(|ds| build_error(loaded, LowerError::reported(ds)))?;
        let stem = onsa_backend_c::CUnit::stem(prefix, &loaded.name);
        Ok((plan.export_prefix, vec![(format!("{stem}.wasm"), bytes)]))
    })
    .map_err(|e| build_error(loaded, LowerError::Internal(e)))?
}
