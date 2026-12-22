//! One Node invocation per build. Keep sample streams binary in both directions.
use super::shape::{BLOCK, FRAMES, SAMPLE_RATE, Shape};
use super::{At, Outcome, Panic, Run, compare_divisions, compare_exact, compare_normal, driver};
use crate::c;
use onsa_core::export::{self, ExportNames, PanicMode};
use onsa_driver::{Analyzed, BuildOutput, Purpose};
use std::path::Path;

/// Reuse the host case's memory settings with the worklet ABI.
pub fn lower_wasm(
    a: &Analyzed,
    mut settings: onsa_driver::TargetSettings,
) -> Result<onsa_core::Module, onsa_driver::LowerError> {
    settings.kind = onsa_driver::manifest::table::WASM.into();
    settings.platform = onsa_driver::Platform::wasm32();
    onsa_driver::lower_evaluated(a, Purpose::Build(&settings, onsa_core::InterpRoots::ConstsAndExports))
}

pub(crate) fn emit_wasm(a: &Analyzed, sources: &onsa_diag::SourceMap, out: &BuildOutput) -> Result<Vec<u8>, String> {
    onsa_driver::guard(|| {
        let m = lower_wasm(a, out.settings.clone()).map_err(|e| e.render(sources))?;
        let names = ExportNames::from_core(&m, out.prefix.as_deref(), false);
        let plan = export::plan(&m, PanicMode::Poison, names);
        onsa_backend_wasm::emit_for_test(&m, &plan, sources).map_err(|ds| onsa_diag::to_text(sources, &ds))
    })
    .map_err(|e| e.render(sources))?
}

pub(super) struct Stimulus {
    pub k: u32,
    pub input: Vec<u8>,
    pub expected: Run,
}

pub(super) struct Flow<'a> {
    pub name: &'a str,
    pub shape: Shape,
    pub relaxed: bool,
    pub runs: Vec<Stimulus>,
    pub line: usize,
}

pub(super) fn compare(bytes: &[u8], batch: &[Flow<'_>], outcome: &mut Outcome) -> Result<(), String> {
    let mut calls = vec![];
    for f in batch {
        let events: Vec<_> = f.shape.events.iter().map(|e| (e.pos, &e.input)).collect();
        let lengths: Vec<_> = f.runs.iter().map(|s| s.input.len()).collect();
        calls.push((f.name, events, lengths));
    }
    let header = (bytes.len(), crate::host::PATTERN, SAMPLE_RATE, FRAMES, BLOCK, calls);
    let mut input = serde_json::to_vec(&header).map_err(|e| e.to_string())?;
    input.push(b'\n');
    input.extend_from_slice(bytes);
    for s in batch.iter().flat_map(|f| &f.runs) {
        input.extend_from_slice(&s.input);
    }
    let script = concat!(
        include_str!("../../../../runtime/js/onsa_test_host.js"),
        "\n",
        include_str!("wasm.js"),
        "\n",
        include_str!("../wasm.js")
    );
    let done =
        c::run_program(Path::new("node"), &["-e".into(), script.into()], c::Runner::Native, input, c::RUN_TIMEOUT)?;
    if !done.status.is_some_and(|s| s.success()) {
        return Err(format!("node failed ({:?}): {}", done.status, done.stderr));
    }
    let mut data = done.stdout.as_slice();
    for f in batch {
        let mut count = 0;
        for s in &f.runs {
            let context = format!("{}, stimulus {}, WASM", f.name, s.k);
            let mut read =
                |block| read_run(&mut data, &f.shape, block).map_err(|e| format!("{context}, block size {block}: {e}"));
            let split = read(BLOCK)?;
            compare_divisions(read(FRAMES)?, &split, &f.shape, &context)?;
            count += if f.relaxed {
                compare_normal(&s.expected, &split, &f.shape, "WASM").map_err(|e| format!("{context}: {e}"))?
            } else {
                compare_exact(&s.expected, split, &f.shape, s.k, "WASM").map_err(|e| format!("{}: {e}", f.name))?
            };
        }
        if count == 0 && f.shape.event_out.is_none() {
            return Err(format!("{}: compared no sample", f.name));
        }
        let kind = if f.relaxed { "finite" } else { "bit-exact" };
        outcome.report[f.line].push_str(&format!(", WASM {count} {kind}"));
        outcome.wasm_compared += 1;
    }
    if !data.is_empty() {
        return Err("unused Node output".into());
    }
    Ok(())
}

// Each division has a byte count and a status (0 success, 1 init panic, 2 + block process panic).
fn read_run(data: &mut &[u8], shape: &Shape, block: u32) -> Result<Run, String> {
    let (len, rest) = data.split_first_chunk().ok_or("missing length")?;
    let (status, rest) = rest.split_first_chunk().ok_or("missing status")?;
    let (payload, rest) = rest.split_at_checked(u32::from_le_bytes(*len) as usize).ok_or("short output")?;
    *data = rest;
    let status = u32::from_le_bytes(*status);
    let at = match status {
        0 => return driver::decode(payload, shape, block, "WASM"),
        1 => At::Init,
        n if n - 2 < FRAMES / block => At::Block(n - 2),
        _ => return Err(format!("invalid panic position {status}")),
    };
    let message = std::str::from_utf8(payload).map_err(|e| e.to_string())?.to_owned();
    Ok(Run::Panicked(Panic { at, message }))
}
