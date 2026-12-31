//! Conformance (T4-7, spec §13.4) of one build: every exported flow is run
//! through the interpreter, C and (on c-clang) WASM with the same stimuli
//! (impulse, silence, deterministic noise per `sample` input channel; two
//! blocks of 2048 frames so `ctl` runs twice; `@param` defaults, fixed
//! `init` values). Also check C and WASM in one call against
//! two calls for every flow (§11.6). Require bit equality
//! (NaNs equal) with Onsa math, except for relaxed flows. For relaxed or
//! transcendental flows check finite samples and panics in the normal build
//! (§13.4, S-1431). The interpreter runs the same Core module the C was emitted
//! from (`build_analyzed` evaluates constants and binds soft for the flow
//! entries as well, R-89 (3)).
//!
//! Every scalar type of the boundary (§11.6) is fed and read: `F32`, `F64`,
//! the integers, `Bool`, `Char`. A flow the harness cannot drive is not
//! dropped silently: it is counted in [`Outcome::skipped`] with the reason
//! (R-113 3).
//!
//! The C program reads the `init` values, the `param` values and the inputs
//! from its standard input as bytes, and writes the outputs to its standard
//! output; the stimuli are made once, here. It never ends by a signal
//! (`crate::c`): a panic exits with [`crate::c::PANIC_EXIT`].

mod driver;
mod shape;
mod wasm;
pub(crate) use wasm::emit_wasm;
pub use wasm::lower_wasm;

use driver::{Package, c_build, c_exec};
use shape::{BLOCK, FRAMES, SAMPLE_RATE, STIMULI, Shape, Signal};
use std::path::Path;

use onsa_backend_c::FlowApi;
use onsa_core::reach::FlowFp;
use onsa_core::{FlowMeta, Module, TyKind, TypeDefKind};
use onsa_driver::{BuildOutput, FpArch};
use onsa_interp::value::zero_array;
use onsa_interp::{ArrayData, FpMode, Interp, Proj, SpanRef, Value, slot};

use crate::c::{self, Toolchain};
use crate::scalar::same;

#[derive(Debug, Default)]
struct Output {
    channels: Vec<Vec<Value>>,
    events: Vec<(u32, Value)>,
}

/// The result of one stimulus: the samples of every output channel (outputs,
/// then channels), the event stream, or a panic.
#[derive(Debug)]
enum Run {
    Done(Output),
    Panicked(Panic),
}

/// Where a panic happened: in `init`, or in the `process` call of a block.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum At {
    Init,
    Block(u32),
}

impl std::fmt::Display for At {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            At::Init => write!(f, "the `init` call"),
            At::Block(b) => write!(f, "the process of block {b}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Panic {
    at: At,
    message: String,
}

/// The check a panic message names. The spec fixes which check panics
/// (§3.4, §9.2), not the words of the message, so the comparison is of the
/// kind and of where it happened.
#[derive(Debug, Clone, PartialEq, Eq)]
enum PanicKind {
    Overflow,
    DivisionByZero,
    Bounds,
    Conversion,
    Shift,
    SpanLengths,
    /// Another message (an Onsa `panic`, an `assert`): compared as written.
    Other(String),
    /// No message (a target with `panic_messages = false`): any kind.
    Unknown,
}

fn panic_kind(message: &str) -> PanicKind {
    let m = message.trim();
    if m.is_empty() {
        PanicKind::Unknown
    } else if m.contains("NaN") {
        PanicKind::Conversion
    } else if m.contains("division by zero") {
        PanicKind::DivisionByZero
    } else if m.contains("index") || m.contains("slice out of range") {
        PanicKind::Bounds
    } else if m.contains("out of range for") {
        PanicKind::Conversion
    } else if m.contains("overflow") || m.contains("negation") {
        PanicKind::Overflow
    } else if m.contains("shift amount") {
        PanicKind::Shift
    } else if m.contains("span lengths differ") {
        PanicKind::SpanLengths
    } else {
        PanicKind::Other(m.to_string())
    }
}

/// Whether two panics are the same: the same check, at the same place.
fn same_panic(a: &Panic, b: &Panic) -> bool {
    let (ka, kb) = (panic_kind(&a.message), panic_kind(&b.message));
    a.at == b.at && (ka == kb || ka == PanicKind::Unknown || kb == PanicKind::Unknown)
}

fn interp_run(
    module: &Module,
    meta: &FlowMeta,
    shape: &Shape,
    stimuli: Vec<Vec<Value>>,
    rate: f32,
    (frames, block): (u32, u32),
    fp: FpMode,
) -> Result<Run, String> {
    // A case the interpreter cannot run is an error of the case (E0200,
    // S-224), found before any call where the entries of the flow reach it
    // (spec §15.2, S-242), as `onsa test` and the vectors find it.
    let roots: Vec<_> = meta.fns.entries().collect();
    let unsupported = onsa_interp::unsupported(module, &roots);
    if !unsupported.is_empty() {
        let found: Vec<String> = unsupported
            .iter()
            .map(|u| {
                let d = u.diagnostic();
                format!("{}: {}", d.code.as_str(), d.message)
            })
            .collect();
        return Err(format!("the interpreter of this version does not run the case: {}", found.join("; ")));
    }
    let interp = Interp::with_fp(module, fp);
    let fns = &meta.fns;
    let process = fns.process.ok_or("an exported flow with no `process`")?;
    let mut args = Vec::new();
    if fns.config.is_some() {
        args.push(Value::Struct(shape.config_values()));
    }
    args.push(Value::F32(rate));
    // The bulk region of a split state (§12.4), not initialized as the C's is not.
    if let Some(p) = module.fn_(fns.init).params.get(args.len()) {
        args.push(onsa_interp::value::unset(module, &onsa_interp::value::state_types(module), p.ty));
    }
    let state = match interp.call(fns.init, args) {
        Ok(s) => slot(s),
        Err(onsa_interp::Failure::Panic(p)) => return Ok(Run::Panicked(Panic { at: At::Init, message: p.message })),
        Err(onsa_interp::Failure::Unsupported(u)) => reached(&u),
        Err(onsa_interp::Failure::Upstream(at)) => return Err(format!("failed constant reached a flow at {at:?}")),
    };
    let params = fns.params.map(|_| onsa_driver::default_params(&interp, meta));
    let mut inputs = stimuli.into_iter();
    let ins: Vec<Vec<onsa_interp::Slot>> = shape
        .inputs
        .iter()
        .map(|s| {
            (0..s.channels())
                .map(|_| {
                    let data =
                        ArrayData::from_values(s.scalar.ty(), inputs.next().expect("a stimulus per channel"), None);
                    slot(Value::Array(data))
                })
                .collect()
        })
        .collect();
    let outs: Vec<Vec<onsa_interp::Slot>> = shape
        .outputs
        .iter()
        .map(|s| {
            (0..s.channels()).map(|_| slot(Value::Array(zero_array(module, s.scalar.ty(), frames, None)))).collect()
        })
        .collect();
    // The number of the signals of each `In` or `Out` the Core `process` takes.
    let first = 1 + params.is_some() as usize + usize::from(!shape.events.is_empty());
    let groups: Vec<Option<usize>> = (module.fn_(process).params.iter().skip(first))
        .map(|p| match module.tys.kind(p.ty) {
            TyKind::Struct(id) => match &module.ty(*id).kind {
                TypeDefKind::Struct { fields } => Some(fields.len()),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let mut output = Output::default();
    for b in 0..frames / block {
        let start = b * block;
        let span = |s: &onsa_interp::Slot| {
            Value::Span(SpanRef { root: s.clone(), projs: Vec::<Proj>::new(), start, len: block })
        };
        let arg = |sig: &Signal, slots: &[onsa_interp::Slot]| match sig.planar {
            None => span(&slots[0]),
            Some(_) => Value::Array(ArrayData::Any(slots.iter().map(span).collect())),
        };
        let mut signals = shape.inputs.iter().zip(&ins).chain(shape.outputs.iter().zip(&outs)).map(|(s, x)| arg(s, x));
        let mut args: Vec<_> = params.clone().into_iter().collect();
        let mut len = 0;
        if !shape.events.is_empty() {
            let mut values = Vec::new();
            for e in shape.events.iter().filter(|e| (start..start + block).contains(&e.pos)) {
                let v = e.payload.as_ref().map_or(Value::Unit, |(_, v)| v.clone());
                let v = if module.std_event(e.declared).is_some() { Value::Struct(vec![v]) } else { v };
                let event = interp.call(e.make, vec![Value::U32(e.pos - start), v]);
                values.push(event.map_err(|err| format!("Event.{}: {err:?}", e.input))?);
            }
            len = values.len() as u32;
            let root = slot(Value::Array(ArrayData::Any(values)));
            args.push(Value::Span(SpanRef { root, projs: vec![], start: 0, len }));
        }
        // An `In` or `Out` of the Core `process` holds its signals (§11.6).
        for of in &groups {
            args.extend(match of {
                Some(n) => Some(Value::Struct(signals.by_ref().take(*n).collect())),
                None => signals.next(),
            });
        }
        let buffer = shape.event_out.map(|(_, a)| {
            if ins.is_empty() {
                args.push(Value::U32(block));
            }
            let cap = a * block + len;
            let root = slot(Value::Array(ArrayData::Any(vec![Value::Unset; cap as usize])));
            args.push(Value::Span(SpanRef { root: root.clone(), projs: vec![], start: 0, len: cap }));
            root
        });
        match interp.call_inout(process, &state, args) {
            Ok(result) => {
                if let Some(buf) = buffer {
                    let Value::U32(n) = result else { return Err(format!("bad event count: {result:?}")) };
                    let Value::Array(data) = &*buf.borrow() else { return Err("missing event buffer".into()) };
                    if n > data.len() {
                        return Err(format!("interpreter event count {n} exceeds cap {}", data.len()));
                    }
                    let std = module.std_event(fns.c_output.unwrap().value).is_some();
                    for j in 0..n {
                        let Value::Tuple(pair) = data.get(j) else { return Err(format!("missing event {j}")) };
                        let [Value::U32(pos), v] = pair.as_slice() else {
                            return Err(format!("bad event {j}: {pair:?}"));
                        };
                        if *pos >= block {
                            return Err(format!("interpreter event {j} pos {pos} outside block {b}"));
                        }
                        let v = match v {
                            Value::Struct(fields) if std => &fields[0],
                            _ => v,
                        };
                        output.events.push((start + pos, v.clone()));
                    }
                }
            }
            Err(onsa_interp::Failure::Panic(p)) => {
                return Ok(Run::Panicked(Panic { at: At::Block(b), message: p.message }));
            }
            Err(onsa_interp::Failure::Unsupported(u)) => reached(&u),
            Err(onsa_interp::Failure::Upstream(at)) => return Err(format!("failed constant reached a flow at {at:?}")),
        }
    }
    for ch in outs.iter().flatten() {
        match &*ch.borrow() {
            Value::Array(data) => output.channels.push((0..data.len()).map(|i| data.get(i)).collect()),
            other => return Err(format!("the harness read an interpreter output that is not an array: {other:?}")),
        }
    }
    Ok(Run::Done(output))
}

/// Run an audio flow once from init, with the same channel order as the C checks.
pub(crate) fn interp_audio(
    out: &BuildOutput,
    name: &str,
    rate: f32,
    frames: u32,
    inputs: &[Vec<f32>],
) -> Vec<Vec<f32>> {
    let m = &out.module;
    let i = m.flows.iter().position(|f| f.name == name).unwrap_or_else(|| panic!("no flow {name}"));
    let meta = &m.flows[i];
    let shape = Shape::of(m, i).unwrap();
    let stimuli = inputs.iter().map(|ch| ch.iter().copied().map(Value::F32).collect()).collect();
    let fp = out.settings.fp_mode().unwrap();
    match interp_run(m, meta, &shape, stimuli, rate, (frames, frames), fp).unwrap() {
        Run::Done(o) => o.channels.iter().map(|ch| ch.iter().map(|v| v.as_f32().unwrap()).collect()).collect(),
        Run::Panicked(p) => panic!("{name}: {p:?}"),
    }
}

/// A form the interpreter cannot run, reached by a run that the check before
/// it let through: an internal error (S-67), as in `onsa test`.
fn reached(u: &onsa_interp::Unsupported) -> ! {
    onsa_diag::internal::bug(
        Some(u.span),
        format!("the interpreter reached `{}`, which the check before the run did not find", u.std_fn),
    )
}

/// The result of one build.
#[derive(Debug, Default)]
pub struct Outcome {
    /// A line per flow.
    pub report: Vec<String>,
    pub problems: Vec<String>,
    /// The flows compared.
    pub compared: usize,
    /// Flows also compared with the WASM module.
    pub wasm_compared: usize,
    /// The flows not compared, with the reason: counted, never dropped (R-113 3).
    pub skipped: Vec<(String, String)>,
    /// The warnings of the compiles sorted ([`c::sort`], R-564).
    pub sorted: Vec<String>,
}

/// Compare every export with the C of toolchain `t` and, when supplied, the WASM module.
/// `dir` is a scratch directory. The interpreter runs on the stack of a
/// command (R-05, `onsa_diag::stack`), under a guard on that thread: an
/// internal error of the interpreter is a problem of this build with its
/// position (S-67), not a panic of the caller's thread (P-2).
pub fn run(out: &BuildOutput, t: &Toolchain, dir: &Path, wasm: Option<&[u8]>) -> Outcome {
    onsa_driver::guard_on_stack(|| run_on_stack(out, t, dir, wasm)).unwrap_or_else(|e| Outcome {
        problems: vec![format!(
            "conformance: {}",
            e.render(&onsa_diag::SourceMap::default()).trim_end().replace('\n', "\n  ")
        )],
        ..Default::default()
    })
}

fn run_on_stack(out: &BuildOutput, t: &Toolchain, dir: &Path, wasm: Option<&[u8]>) -> Outcome {
    let module = &out.module;
    let mut outcome = Outcome::default();
    let mode = out.settings.fp_mode().and_then(|fp| match t.runner {
        c::Runner::Rosetta => FpArch::X86.fp_mode(out.settings.fp_ftz),
        _ => Some(fp),
    });
    let Some(fp) = mode else {
        outcome.problems.push(format!("unsupported strict-ftz target: {}", out.settings.platform.triple));
        return outcome;
    };
    let reached = onsa_core::reach::flow_fp(module);
    let mut batch = Vec::new();
    let mut package = None;
    for api in &out.unit.flows {
        let Some((i, meta)) = module.flows.iter().enumerate().find(|(_, m)| m.name == api.flow) else {
            outcome.problems.push(format!("exported flow `{}` is not in the module", api.flow));
            continue;
        };
        let shape = match Shape::of(module, i) {
            Ok(s) => s,
            Err(reason) => {
                outcome.report.push(format!("{}: skipped ({reason})", meta.name));
                outcome.skipped.push((meta.name.clone(), reason));
                continue;
            }
        };
        let mut runs = Vec::new();
        let record = wasm.and(Some(&mut runs));
        match compare_flow(out, api, (i, &reached), &shape, t, fp, (dir, &mut outcome.sorted, &mut package, record)) {
            Ok(line) => {
                outcome.compared += 1;
                if wasm.is_some() {
                    batch.push(wasm::Flow {
                        name: &meta.name,
                        shape,
                        relaxed: reached[i].relaxed,
                        runs,
                        line: outcome.report.len(),
                    });
                }
                outcome.report.push(format!("{}: {line}", meta.name));
            }
            Err(e) => {
                outcome.compared += 1;
                outcome.problems.push(format!("{}: {e}", meta.name));
            }
        }
    }
    if let Some(bytes) = wasm
        && !batch.is_empty()
        && let Err(e) = wasm::compare(bytes, &batch, &mut outcome)
    {
        outcome.problems.push(format!("WASM: {e}"));
    }
    outcome
}

fn compare_flow(
    out: &BuildOutput,
    api: &FlowApi,
    (i, reached): (usize, &[FlowFp]),
    shape: &Shape,
    t: &Toolchain,
    fp: FpMode,
    (dir, sorted, package, mut record): (&Path, &mut Vec<String>, &mut Package, Option<&mut Vec<wasm::Stimulus>>),
) -> Result<String, String> {
    let meta = &out.module.flows[i];
    let normal = c_build(out, api, shape, t, (dir, sorted, package), None)?;
    let trans = !reached[i].transcendentals.is_empty();
    let relaxed = reached[i].relaxed;
    let soft = (trans && !relaxed)
        .then(|| c_build(out, api, shape, t, (dir, sorted, package), Some((i, reached))))
        .transpose()?;
    let (mut exact, mut finite) = (0, 0);
    let mut panics = 0u32;
    let count = STIMULI + u32::from(!trans && fp != FpMode::Strict);
    let extra = (shape.event_out.is_some() && !shape.inputs.is_empty()).then_some(STIMULI + 1);
    for k in (0..count).chain(extra) {
        let stimuli = shape.stimuli(k);
        let input = shape.stdin(&stimuli);
        let run = |exe: &Path, side: &str, both: bool| {
            let context = format!("stimulus {k}, {side}");
            let exec =
                |block| c_exec(exe, t, &input, shape, block).map_err(|e| format!("{context}, block size {block}: {e}"));
            let split = exec(BLOCK)?;
            if both {
                compare_divisions(exec(FRAMES)?, &split, shape, &context)?;
            }
            Ok::<_, String>(split)
        };
        let c = run(&normal, "normal build", true)?;
        let test = soft.as_ref().map(|exe| run(exe, "test build", shape.has_events())).transpose()?;
        let interp = |input, block| interp_run(&out.module, meta, shape, input, SAMPLE_RATE, (FRAMES, block), fp);
        let i = interp(stimuli, BLOCK).map_err(|e| format!("stimulus {k}: {e}"))?;
        if shape.has_events() {
            let whole = interp(shape.stimuli(k), FRAMES).map_err(|e| format!("stimulus {k}, one call: {e}"))?;
            compare_divisions(whole, &i, shape, &format!("stimulus {k}, interpreter"))?;
        }
        panics += u32::from(matches!(i, Run::Panicked(_)));
        // Count each value once per cross-backend check, on the split stream.
        if trans || relaxed {
            finite += compare_normal(&i, &c, shape, "C").map_err(|e| format!("stimulus {k}: {e}"))?;
            if let Some(test) = test {
                exact += compare_exact(&i, test, shape, k, "C")?;
            }
        } else {
            exact += compare_exact(&i, c, shape, k, "C")?;
        }
        if let Some(runs) = &mut record {
            runs.push(wasm::Stimulus { k, input, expected: i });
        }
    }
    report(shape, relaxed, (exact, finite), panics, count + u32::from(extra.is_some()))
}

fn compare_divisions(whole: Run, split: &Run, shape: &Shape, context: &str) -> Result<(), String> {
    match (whole, split) {
        (Run::Done(x), Run::Done(y)) => {
            compare(&x, y, shape, true, context, ("one call", "two calls"))?;
        }
        (Run::Panicked(mut a), Run::Panicked(b)) => {
            if matches!(a.at, At::Block(0)) && matches!(b.at, At::Block(_)) {
                a.at = b.at;
            }
            if !same_panic(&a, b) {
                return Err(format!("{context}: different panics in one and two calls: {a:?} vs {b:?}"));
            }
        }
        _ => return Err(format!("{context}: panic in only one of the two divisions")),
    }
    Ok(())
}

fn report(shape: &Shape, relaxed: bool, counts: (usize, usize), panics: u32, count: u32) -> Result<String, String> {
    let (exact, finite) = counts;
    let compared = if relaxed { finite } else { exact };
    // A successful call can legitimately emit an empty list: its count is still compared.
    if compared == 0 && (shape.event_out.is_none() || panics == count) {
        return Err(format!(
            "compared no sample: {exact} bit-exact, {finite} finite ({panics} of {count} stimuli panic)"
        ));
    }
    let unit = if shape.event_out.is_some() { "events" } else { "samples" };
    let panic = if panics > 0 { format!(", {panics} stimuli panic") } else { String::new() };
    Ok(format!("{exact} {unit} bit-exact, {finite} finite in the normal build{panic}"))
}

fn compare_normal(i: &Run, c: &Run, shape: &Shape, backend: &str) -> Result<usize, String> {
    if let Run::Done(expected) = i {
        match c {
            Run::Done(got) => return compare(got, expected, shape, false, "normal build", (backend, "interpreter")),
            Run::Panicked(m) => return Err(format!("the {backend} normal build panics in {} ({})", m.at, m.message)),
        }
    }
    Ok(0)
}

fn compare_exact(i: &Run, c: Run, shape: &Shape, k: u32, backend: &str) -> Result<usize, String> {
    let (i, c) = match (i, c) {
        (Run::Panicked(a), Run::Panicked(b)) if same_panic(a, &b) => return Ok(0),
        (Run::Panicked(a), Run::Panicked(b)) => {
            return Err(format!(
                "stimulus {k}: both panic, but differently: the interpreter in {} ({}), the {backend} in {} ({})",
                a.at, a.message, b.at, b.message
            ));
        }
        (Run::Panicked(m), Run::Done(_)) => {
            return Err(format!(
                "stimulus {k}: the interpreter panics in {} ({}), the {backend} does not",
                m.at, m.message
            ));
        }
        (Run::Done(_), Run::Panicked(m)) => {
            return Err(format!(
                "stimulus {k}: the {backend} panics in {} ({}), the interpreter does not",
                m.at, m.message
            ));
        }
        (Run::Done(i), Run::Done(c)) => (i, c),
    };
    compare(&c, i, shape, true, &format!("stimulus {k}"), (backend, "interpreter"))
}

fn compare(
    a: &Output,
    b: &Output,
    shape: &Shape,
    exact: bool,
    context: &str,
    (left, right): (&str, &str),
) -> Result<usize, String> {
    let finite = |v: &Value| match v {
        Value::F32(x) => x.is_finite(),
        Value::F64(x) => x.is_finite(),
        _ => true,
    };
    let mut compared = 0;
    let mut value = |x: &Value, y: &Value, field: &dyn Fn() -> String| {
        let ok =
            if exact { same(x, y) || matches!((x, y), (Value::Unit, Value::Unit)) } else { !finite(y) || finite(x) };
        if ok {
            compared += usize::from(exact || finite(y));
            return Ok(());
        }
        Err(format!("{context}, {} differs: {left} {x:?} vs {right} {y:?}", field()))
    };
    if shape.event_out.is_none() {
        let channels = shape.outputs.iter().flat_map(|s| (0..s.channels()).map(move |c| (s, c)));
        for ((s, c), (xs, ys)) in channels.zip(a.channels.iter().zip(&b.channels)) {
            for (n, (x, y)) in xs.iter().zip(ys).enumerate() {
                value(x, y, &|| match s.planar {
                    None => format!("output `{}`, sample {n}", s.name),
                    Some(_) => format!("output `{}` channel {c}, sample {n}", s.name),
                })?;
            }
        }
        return Ok(compared);
    }
    let (n, m) = (a.events.len(), b.events.len());
    if exact && n != m {
        return Err(format!("{context}, event count differs: {left} {n} vs {right} {m}"));
    }
    for (j, ((p, x), (q, y))) in a.events.iter().zip(&b.events).enumerate() {
        if p != q {
            // Only the aligned prefix has corresponding samples (S-1445).
            if !exact {
                break;
            }
            return Err(format!("{context}, event {j} pos differs: {left} {p} vs {right} {q}"));
        }
        value(x, y, &|| format!("event {j} value"))?;
    }
    Ok(compared)
}

#[cfg(test)]
mod tests {
    use super::driver::{c_driver, c_panic};
    use super::shape::signal;
    use super::*;
    use crate::c::Runner;
    use crate::scalar::Scalar;
    use onsa_core::export::PanicMode;
    use onsa_core::{FloatKind, IntKind, TyKind, Types};

    /// The build of `src` (package `m`, every flow exported) for a host target.
    fn build(src: &str, flows: &[&str]) -> BuildOutput {
        let manifest = "[package]\nname = \"m\"\nedition = \"2026\"\n\n[export]\nprefix = \"t_\"\n\n\
             [targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic = \"trap\"\nprovides = []\n"
            .to_string();
        // The flows exported have `@export` (§14.2).
        let src = flows
            .iter()
            .fold(src.to_string(), |s, f| s.replace(&format!("pub flow {f}("), &format!("@export\npub flow {f}(")));
        let input = onsa_driver::PackageInput {
            manifest: Some(onsa_driver::ManifestSource {
                path: "onsa.toml".into(),
                text: manifest,
                form: onsa_driver::ManifestForm::File,
            }),
            files: vec![onsa_driver::SourceFile { path: "m.onsa".into(), text: src }],
            ..Default::default()
        };
        let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
        let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap();
        assert!(analyzed.diagnostics.is_empty(), "{:?}", analyzed.diagnostics);
        onsa_driver::build_analyzed(&loaded, &analyzed, "host").unwrap_or_else(|_| panic!("the build failed"))
    }

    const FLOWS: &str = "pub flow f(x: F32 at sample, n: I32 at init) -> F32 at sample {\n  x * F32.from(n)\n}\n";

    fn sample_shape() -> Shape {
        Shape {
            config: vec![],
            params: vec![],
            inputs: vec![],
            outputs: vec![Signal { name: "y".into(), scalar: Scalar::F32, planar: None }],
            events: vec![],
            event_out: None,
        }
    }

    fn sample(x: f32) -> Run {
        Run::Done(Output { channels: vec![vec![Value::F32(x)]], events: vec![] })
    }

    #[test]
    fn exact_and_normal_samples() {
        let shape = sample_shape();
        let next = 1.0 + f32::EPSILON;
        assert!(compare_exact(&sample(1.0), sample(next), &shape, 0, "C").is_err());
        assert_eq!(compare_exact(&sample(f32::NAN), sample(-f32::NAN), &shape, 0, "C"), Ok(1));
        assert_eq!(compare_normal(&sample(1.0), &sample(next), &shape, "C"), Ok(1));
        assert!(compare_normal(&sample(1.0), &sample(f32::INFINITY), &shape, "C").is_err());
        assert!(compare_normal(&sample(1.0), &sample(f32::NAN), &shape, "C").is_err());
        assert_eq!(compare_normal(&sample(f32::NAN), &sample(1.0), &shape, "C"), Ok(0));
        let panic = Run::Panicked(Panic { at: At::Block(0), message: "overflow".into() });
        assert!(compare_normal(&sample(1.0), &panic, &shape, "C").is_err());
        assert_eq!(compare_normal(&panic, &sample(1.0), &shape, "C"), Ok(0));
        assert!(compare_divisions(sample(next), &sample(1.0), &shape, "normal build").is_err());
    }

    #[test]
    fn event_count_and_positions() {
        let shape = Shape { outputs: vec![], event_out: Some((Some(Scalar::F32), 1)), ..sample_shape() };
        let events = |pos: &[u32]| {
            Run::Done(Output { channels: vec![], events: pos.iter().map(|&p| (p, Value::F32(1.0))).collect() })
        };
        let expected = || events(&[1, 2, 3]);
        assert_eq!(compare_exact(&expected(), expected(), &shape, 0, "C"), Ok(3));
        for got in [events(&[1]), events(&[1, 3, 3])] {
            assert_eq!(compare_normal(&expected(), &got, &shape, "C"), Ok(1));
            assert!(compare_divisions(expected(), &got, &shape, "normal build").is_err());
            assert!(compare_exact(&expected(), got, &shape, 0, "C").is_err());
        }
    }

    #[test]
    fn require_the_right_comparisons() {
        let mut shape = sample_shape();
        assert!(report(&shape, false, (0, 1), 0, 1).is_err());
        assert!(report(&shape, true, (1, 0), 0, 1).is_err());
        assert_eq!(report(&shape, false, (3, 2), 0, 1).unwrap(), "3 samples bit-exact, 2 finite in the normal build");
        shape.event_out = Some((None, 1));
        for relaxed in [true, false] {
            assert!(report(&shape, relaxed, (0, 0), 0, 1).is_ok());
            assert!(report(&shape, relaxed, (0, 0), 1, 1).is_err());
        }
    }

    #[test]
    fn shape_keeps_enum_defaults_and_host_in_public_field_order() {
        let src = "pub enum Mode: Ordinal { A, B, C }
pub flow f(@param(default: [Mode.C, Mode.B]) modes: [Mode; 2] at param,
  @host(tempo) bpm: F64 at param) -> F32 at sample { 0.0 }";
        let out = build(src, &["f"]);
        let shape = Shape::of(&out.module, 0).unwrap();
        let [(a, _, Value::U8(2)), (b, _, Value::U8(1)), (host, _, Value::F64(120.0))] = &shape.params[..] else {
            panic!("{:?}", shape.params);
        };
        assert_eq!([a, b, host].map(String::as_str), ["modes.0", "modes.1", "bpm"]);
    }

    #[test]
    fn shapes_and_the_flows_that_are_skipped() {
        let mut out = build(FLOWS, &["f"]);
        let shape = Shape::of(&out.module, 0).unwrap();
        assert_eq!(
            shape.config.iter().map(|(n, s)| (n.as_str(), *s)).collect::<Vec<_>>(),
            [("n", Scalar::Int(IntKind::I32))]
        );
        assert_eq!(shape.inputs.len(), 1);
        assert!(shape.params.is_empty());
        let driver = c_driver(&out.unit.flows[0], &shape, PanicMode::Trap);
        assert!(!driver.contains("&p,") && !driver.contains("t_f_params"));
        // A type the harness cannot feed: the flow is skipped with the reason, never dropped.
        let original = out.module.flows[0].sig_inputs[0].1;
        out.module.flows[0].sig_inputs[0].1 = out.module.tys.intern(TyKind::Tuple(Box::new([])));
        let why = Shape::of(&out.module, 0).unwrap_err();
        assert!(why.contains("the `sample` input `x`") && why.contains("is not a scalar"), "{why}");
        out.module.flows[0].sig_inputs[0].1 = original;
        out.module.flows[0].params.push(("k".into(), Types::float(FloatKind::F32), None));
        assert!(Shape::of(&out.module, 0).unwrap_err().contains("1 `param` inputs but 0 fields"));
        out.module.flows[0].params.clear();
        // Through `run`: counted in `skipped`, nothing compiled.
        out.module.flows[0].outputs[0].1 = Types::UNIT;
        let t = Toolchain {
            cc: "onsa-no-such-cc",
            flags: &[],
            off: &[],
            levels: &[],
            runner: Runner::Native,
            sorts: false,
        };
        let o = run(&out, &t, Path::new("/nonexistent"), None);
        assert_eq!(o.compared, 0);
        assert!(o.problems.is_empty(), "{:?}", o.problems);
        assert_eq!(o.skipped.len(), 1);
        assert_eq!(o.skipped[0].0, "m.f");
        assert!(o.report[0].contains("skipped"), "{:?}", o.report);
    }

    /// A signal of an array type `[T; n]` is planar, a buffer per channel;
    /// of a scalar, one buffer, unless the flow said its channels.
    #[test]
    fn a_signal_of_an_array_has_a_buffer_per_channel() {
        let mut m = Module::default();
        let f32_ = Types::float(FloatKind::F32);
        let arr = m.tys.intern(TyKind::Array(f32_, 2));
        let of = |ty, planar| signal(&m, "x", ty, planar, "the input").map(|s| (s.scalar, s.planar));
        assert_eq!(of(arr, None), Ok((Scalar::F32, Some(2))));
        assert_eq!(of(f32_, None), Ok((Scalar::F32, None)));
        assert_eq!(of(f32_, Some(3)), Ok((Scalar::F32, Some(3))));
    }

    #[test]
    fn panics_compare_by_check_and_place() {
        let p = |at, m: &str| Panic { at, message: m.into() };
        let pairs = [
            ("integer overflow in `127 * 2` (I8)", "integer overflow in `*`"),
            ("integer overflow in `-128`", "integer overflow in negation"),
            ("division by zero", "division by zero"),
            ("index 4 out of range for a sequence of length 4", "index out of range"),
            ("conversion of NaN to an integer", "conversion of NaN to an integer"),
            ("30000000000.0 is out of range for I32", "float out of range for the integer type"),
            ("shift amount 9 is not below the bit width 8", "shift amount exceeds the bit width"),
            ("span lengths differ: 3 and 4", "span lengths differ"),
        ];
        for (i, c) in pairs {
            assert!(same_panic(&p(At::Block(1), i), &p(At::Block(1), c)), "{i} / {c}");
            assert!(!same_panic(&p(At::Block(1), i), &p(At::Block(0), c)), "{i} / {c}: another block");
            assert!(!same_panic(&p(At::Init, i), &p(At::Block(0), c)), "{i} / {c}: init and process");
        }
        assert!(!same_panic(&p(At::Init, "division by zero"), &p(At::Init, "integer overflow in `/`")));
        assert!(!same_panic(
            &p(At::Init, "index 1 out of range"),
            &p(At::Init, "float out of range for the integer type")
        ));
        assert!(same_panic(&p(At::Init, "custom"), &p(At::Init, "custom")));
        assert!(!same_panic(&p(At::Init, "custom"), &p(At::Init, "other")));
        // a target without panic messages: any check
        assert!(same_panic(&p(At::Init, ""), &p(At::Init, "division by zero")));
    }

    #[test]
    fn the_panic_line_of_the_c_program() {
        let p = c_panic("x\nonsa-conformance-panic: at=1 msg=integer overflow in `*`\n(m.onsa:3)\n").unwrap();
        assert_eq!(p, Panic { at: At::Block(1), message: "integer overflow in `*`".into() });
        assert_eq!(c_panic("onsa-conformance-panic: at=-1 msg=\n").unwrap().at, At::Init);
        assert!(c_panic("panic: boom\n").is_err());
        assert!(c_panic("onsa-conformance-panic: at=x msg=a\n").is_err());
    }

    #[test]
    fn scalars_round_trip_through_bytes() {
        let kinds = [
            Scalar::F32,
            Scalar::F64,
            Scalar::Bool,
            Scalar::Char,
            Scalar::Int(IntKind::I8),
            Scalar::Int(IntKind::I16),
            Scalar::Int(IntKind::I32),
            Scalar::Int(IntKind::I64),
            Scalar::Int(IntKind::U8),
            Scalar::Int(IntKind::U16),
            Scalar::Int(IntKind::U32),
            Scalar::Int(IntKind::U64),
        ];
        for s in kinds {
            for v in [s.zero(), s.one(), s.noise(0xffff_ffff), s.noise(0x0000_0000), s.init_value()] {
                let mut b = Vec::new();
                s.bytes(&v, &mut b);
                assert_eq!(b.len(), s.size(), "{s:?}");
                assert!(same(&s.read(&b).unwrap(), &v), "{s:?} {v:?}");
            }
        }
        // the extremes of the signed kinds
        let mut b = Vec::new();
        Scalar::Int(IntKind::I8).bytes(&Value::I8(-128), &mut b);
        assert_eq!(b, [0x80]);
        assert!(matches!(Scalar::Int(IntKind::I8).read(&b).unwrap(), Value::I8(-128)));
        assert!(Scalar::Bool.read(&[2]).is_err());
        assert!(Scalar::Char.read(&0xd800u32.to_le_bytes()).is_err());
    }

    #[test]
    fn scalar_equality() {
        assert!(same(&Value::F32(f32::from_bits(0x7fc0_0001)), &Value::F32(f32::from_bits(0xff80_0001))));
        assert!(same(&Value::F64(f64::NAN), &Value::F64(-f64::NAN)));
        assert!(!same(&Value::F32(1.0), &Value::F32(f32::from_bits(1.0f32.to_bits() + 1))));
        assert!(!same(&Value::F32(0.0), &Value::F32(-0.0)));
        assert!(!same(&Value::F32(f32::from_bits(0x7f80_0001)), &Value::F32(f32::INFINITY)));
        assert!(!same(&Value::F64(f64::from_bits(0x7ff0_0000_0000_0001)), &Value::F64(f64::INFINITY)));
        assert!(same(&Value::I32(3), &Value::I32(3)));
        assert!(!same(&Value::I32(3), &Value::I32(4)));
        assert!(!same(&Value::I32(3), &Value::U32(3)));
        assert!(!same(&Value::Bool(true), &Value::Bool(false)));
    }

    #[test]
    fn noise_stays_small_for_integers() {
        for x in [0u32, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff] {
            for k in [IntKind::I8, IntKind::I64] {
                let n = Scalar::Int(k).noise(x).to_i128().unwrap();
                assert!((-128..=127).contains(&n), "{k:?} {n}");
            }
            let n = Scalar::Int(IntKind::U8).noise(x).to_i128().unwrap();
            assert!((0..=255).contains(&n));
        }
    }
}
