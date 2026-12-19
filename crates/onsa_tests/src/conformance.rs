//! Conformance (T4-7, spec §13.4) of one build: every exported flow is run
//! through the interpreter and through the generated C with the same stimuli
//! (impulse, silence, deterministic noise per `sample` input channel; two
//! blocks of 2048 frames so `ctl` runs twice; `@param` defaults, fixed
//! `init` values). With event ports, also run the same stream in one call
//! and compare both ways of dividing it (§11.6). Flows that reach a
//! transcendental primitive are compared within 2 ULP (S-14); the others must match bit for bit; NaNs compare
//! equal (§13.4). A panic is part of the result: both must panic, or
//! neither. The interpreter runs the same Core module the C was emitted
//! from (`build_analyzed` evaluates constants and binds soft for the flow
//! entries as well, R-89 (3)).
//!
//! Every scalar type of the boundary (§11.6) is fed and read: `F32`, `F64`,
//! the integers, `Bool`, `Char`. A flow the harness cannot drive is not
//! dropped silently: it is counted in [`Outcome::skipped`] with the reason
//! (R-113 3).
//!
//! The C program reads the `init` values, the `block` values and the inputs
//! from its standard input as bytes, and writes the outputs to its standard
//! output; the stimuli are made once, here. It never ends by a signal
//! (`crate::c`): a panic exits with [`crate::c::PANIC_EXIT`].

use std::fmt::Write as _;
use std::path::Path;

use onsa_backend_c::FlowApi;
use onsa_core::export::{ApiName, PanicMode, name};
use onsa_core::prim::Prim;
use onsa_core::{CTy, Expr, ExprKind, FlowMeta, FnId, Module, TyKind, TypeDefKind, TypeId, Types};
use onsa_driver::{BuildOutput, FpArch};
use onsa_interp::value::{int_value, zero_array};
use onsa_interp::{ArrayData, FpMode, Interp, Proj, SpanRef, Value, slot};

use crate::c::{self, Toolchain};
use crate::capi;
use crate::scalar::{Scalar, distance, same};

const FRAMES: u32 = 4096;
const BLOCK: u32 = 2048;
const STIMULI: u32 = 3;
const SAMPLE_RATE: f32 = 48000.0;

/// The stimuli and the fixed values the harness feeds (the codec is [`crate::scalar`]).
impl Scalar {
    /// Only normal factors and signed zeros (§15.5, S-1400). Adjacent
    /// channels pair MIN and its successor with factors just below one.
    fn boundary(self, i: usize) -> Value {
        macro_rules! sample {
            ($f:ident) => {{
                let m = $f::MIN_POSITIVE;
                let u = $f::EPSILON;
                [m, 1.0 - u / 2.0, m * (1.0 + u), 1.0 - u, -m, 0.0, -0.0][i % 7]
            }};
        }
        match self {
            Scalar::F32 => Value::F32(sample!(f32)),
            Scalar::F64 => Value::F64(sample!(f64)),
            _ => self.zero(),
        }
    }

    /// One: the value of an impulse.
    fn one(self) -> Value {
        match self {
            Scalar::F32 => Value::F32(1.0),
            Scalar::F64 => Value::F64(1.0),
            Scalar::Int(k) => int_value(k, 1),
            Scalar::Bool => Value::Bool(true),
            Scalar::Char => Value::Char('\u{1}'),
        }
    }

    /// A noise sample from the 32-bit state `x`: in [-0.5, 0.5) for the
    /// floats (exact in `f32`); a small range for the integers (-128..=127,
    /// 0..=255 unsigned) so that ordinary arithmetic does not overflow at
    /// once; ASCII for `Char`.
    fn noise(self, x: u32) -> Value {
        let f = ((x >> 8) as f32) / 16777216.0 - 0.5;
        match self {
            Scalar::F32 => Value::F32(f),
            Scalar::F64 => Value::F64(f as f64),
            Scalar::Int(k) => int_value(k, (x >> 24) as i128 - if k.signed() { 128 } else { 0 }),
            Scalar::Bool => Value::Bool(x >> 31 == 1),
            Scalar::Char => Value::Char(char::from((x >> 25) as u8)),
        }
    }

    /// The value the harness gives an `init` input (no default exists): a
    /// fixed value other than zero.
    fn init_value(self) -> Value {
        match self {
            Scalar::F32 => Value::F32(0.25),
            Scalar::F64 => Value::F64(0.25),
            Scalar::Int(k) => int_value(k, 3),
            Scalar::Bool => Value::Bool(true),
            Scalar::Char => Value::Char('a'),
        }
    }

    /// The value of a `block` input: its `@param` default, a value of its
    /// type (§11.7), else zero.
    fn param_value(self, default: Option<onsa_core::ParamNumber>) -> Value {
        use onsa_core::ParamNumber as N;
        match (self, default) {
            (Scalar::F32, Some(N::Float(d))) => Value::F32(d as f32),
            (Scalar::F64, Some(N::Float(d))) => Value::F64(d),
            (Scalar::Int(k), Some(N::Int(d))) => int_value(k, d),
            (Scalar::Bool, Some(N::Bool(b))) => Value::Bool(b),
            (s, _) => s.zero(),
        }
    }
}

/// Whether the flow reaches a transcendental primitive ([`onsa_core::reach`]
/// from the entries of the flow, R-80 (3)).
fn reaches_transcendental(m: &Module, meta: &FlowMeta) -> bool {
    let roots: Vec<_> = meta.fns.entries().collect();
    let mut found = false;
    onsa_core::reach(m, &roots).walk(m, &mut |e: &Expr| {
        if let ExprKind::Prim { prim: Prim::Math(mf, _), .. } = &e.kind
            && !mf.is_exact()
        {
            found = true;
        }
    });
    found
}

/// A `sample` input or an output: its scalar type and its channels (`None`:
/// one buffer; `Some(n)`: `[T; n]`, a buffer per channel).
#[derive(Debug, Clone)]
struct Signal {
    name: String,
    scalar: Scalar,
    planar: Option<u32>,
}

impl Signal {
    fn channels(&self) -> u32 {
        self.planar.unwrap_or(1)
    }
}

/// What the harness feeds and reads of one flow.
#[derive(Debug, Clone)]
struct Shape {
    config: Vec<(String, Scalar)>,
    params: Vec<(String, Scalar, Value)>,
    inputs: Vec<Signal>,
    outputs: Vec<Signal>,
    events: Vec<Event>,
    event_out: Option<(Option<Scalar>, u32)>, // unit has no payload; A (§14.2)
}

#[derive(Debug, Clone)]
struct Event {
    pos: u32,
    input: String,
    make: FnId,
    payload: Option<(Scalar, Value)>,
}

fn struct_fields(m: &Module, id: TypeId) -> &[(String, CTy)] {
    match &m.ty(id).kind {
        TypeDefKind::Struct { fields } => fields,
        _ => &[],
    }
}

fn scalar_of(m: &Module, ty: CTy, what: &str) -> Result<Scalar, String> {
    let name = || onsa_core::dump::type_name(m, ty);
    Scalar::of(m.tys.kind(ty)).ok_or_else(|| format!("{what} of type {} is not a scalar", name()))
}

fn signal(m: &Module, name: &str, ty: CTy, planar: Option<u32>, what: &str) -> Result<Signal, String> {
    let (elem, planar) = match (m.tys.kind(ty), planar) {
        (TyKind::Array(e, n), None) => (*e, Some(*n)),
        (_, p) => (ty, p),
    };
    Ok(Signal { name: name.to_string(), scalar: scalar_of(m, elem, &format!("{what} `{name}`"))?, planar })
}

impl Shape {
    /// The shape of a flow, or why the harness cannot drive it.
    fn of(m: &Module, meta: &FlowMeta) -> Result<Shape, String> {
        let config = meta
            .fns
            .config
            .map(|id| struct_fields(m, id))
            .unwrap_or_default()
            .iter()
            .map(|(n, t)| Ok((n.clone(), scalar_of(m, *t, &format!("the `init` input `{n}`"))?)))
            .collect::<Result<_, String>>()?;
        let pfields = meta.fns.params.map(|id| struct_fields(m, id)).unwrap_or_default();
        if pfields.len() != meta.params.len() {
            return Err(format!("{} `block` inputs but {} fields in its params", meta.params.len(), pfields.len()));
        }
        let params = pfields
            .iter()
            .zip(&meta.params)
            .map(|((n, t), (_, _, pm))| {
                let s = scalar_of(m, *t, &format!("the `block` input `{n}`"))?;
                use onsa_core::params::BlockMeta;
                let default = match pm {
                    Some(BlockMeta::Param(p)) => onsa_core::params::info(m, p).number(onsa_core::ParamKey::Default),
                    Some(BlockMeta::Host(k)) => Some(k.default()),
                    None => None,
                };
                Ok((n.clone(), s, s.param_value(default)))
            })
            .collect::<Result<_, String>>()?;
        let inputs = meta
            .sig_inputs
            .iter()
            .map(|(n, t)| signal(m, n, *t, None, "the `sample` input"))
            .collect::<Result<_, _>>()?;
        let event_type = |ty| (ty != Types::UNIT).then(|| scalar_of(m, ty, "event")).transpose();
        let ports = onsa_core::export::event_inputs(m, &meta.fns);
        let mut events = Vec::new();
        // Both sides of the cut; two ticks at the cut even for a single input.
        // Reverse the ports on the second tick to exercise host order (§11.11).
        for (k, pos) in [0, BLOCK - 1, BLOCK, BLOCK, FRAMES - 1].into_iter().enumerate() {
            for j in 0..ports.len() {
                let i = if k == 3 { ports.len() - 1 - j } else { j };
                let (input, ty) = &ports[i];
                let payload = event_type(*ty)?.map(|s| {
                    let n = (i + k) % 5;
                    let f = [0.25, -0.5, 1.0, -0.0, 0.75][n];
                    let v = match s {
                        Scalar::Int(t) => int_value(t, [7, 2, 9, 1, 6][n]),
                        Scalar::Bool => Value::Bool([true, false, true, false, true][n]),
                        Scalar::F32 => Value::F32(f),
                        Scalar::F64 => Value::F64(f.into()),
                        Scalar::Char => s.one(),
                    };
                    (s, v)
                });
                events.push(Event { pos, input: input.clone(), make: meta.fns.constructors[i], payload });
            }
        }
        let event_out = if let Some(o) = meta.fns.c_output {
            u32::try_from(u64::from(o.per_frame) * u64::from(FRAMES) + events.len() as u64)
                .map_err(|_| "event capacity exceeds U32")?;
            Some((event_type(o.value)?, o.per_frame))
        } else {
            None
        };
        let outputs = meta
            .outputs
            .iter()
            .filter(|_| event_out.is_none())
            .map(|(n, t, p)| signal(m, n, *t, *p, "the output"))
            .collect::<Result<_, _>>()?;
        Ok(Shape { config, params, inputs, outputs, events, event_out })
    }

    fn has_events(&self) -> bool {
        !self.events.is_empty() || self.event_out.is_some()
    }

    /// The stimulus `k` of every input channel, in order (inputs, then channels).
    fn stimuli(&self, k: u32) -> Vec<Vec<Value>> {
        let mut out = Vec::new();
        let mut j = 0u32;
        for s in &self.inputs {
            for _ in 0..s.channels() {
                let mut v = vec![s.scalar.zero(); FRAMES as usize];
                match k {
                    0 => v[0] = s.scalar.one(),
                    1 => {}
                    // A nonzero stream for event producers that divide by the sample.
                    k if k > STIMULI => v.fill(s.scalar.one()),
                    STIMULI => {
                        for (i, e) in v.iter_mut().enumerate() {
                            *e = s.scalar.boundary(i + j as usize);
                        }
                    }
                    _ => {
                        let mut x: u32 = 12345 + j * 7919;
                        for e in v.iter_mut() {
                            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
                            *e = s.scalar.noise(x);
                        }
                    }
                }
                out.push(v);
                j += 1;
            }
        }
        out
    }

    fn config_values(&self) -> Vec<Value> {
        self.config.iter().map(|(_, s)| s.init_value()).collect()
    }

    /// The standard input of the C program: `init` values, `block` values, inputs.
    fn stdin(&self, stimuli: &[Vec<Value>], block: u32) -> Vec<u8> {
        let mut b = Vec::new();
        for ((_, s), v) in self.config.iter().zip(self.config_values()) {
            s.bytes(&v, &mut b);
        }
        for (_, s, v) in &self.params {
            s.bytes(v, &mut b);
        }
        let scalars = self.inputs.iter().flat_map(|s| (0..s.channels()).map(move |_| s.scalar));
        for (s, ch) in scalars.zip(stimuli) {
            for v in ch {
                s.bytes(v, &mut b);
            }
        }
        if self.has_events() {
            b.extend(block.to_le_bytes());
            for (s, v) in self.events.iter().filter_map(|e| e.payload.as_ref()) {
                s.bytes(v, &mut b);
            }
        }
        b
    }
}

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
    block: u32,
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
    args.push(Value::F32(SAMPLE_RATE));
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
    let params = fns.params.map(|_| Value::Struct(shape.params.iter().map(|(_, _, v)| v.clone()).collect()));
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
            (0..s.channels()).map(|_| slot(Value::Array(zero_array(module, s.scalar.ty(), FRAMES, None)))).collect()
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
    for b in 0..FRAMES / block {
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
                    for j in 0..n {
                        let Value::Tuple(pair) = data.get(j) else { return Err(format!("missing event {j}")) };
                        let [Value::U32(pos), v] = pair.as_slice() else {
                            return Err(format!("bad event {j}: {pair:?}"));
                        };
                        if *pos >= block {
                            return Err(format!("interpreter event {j} pos {pos} outside block {b}"));
                        }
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

/// A form the interpreter cannot run, reached by a run that the check before
/// it let through: an internal error (S-67), as in `onsa test`.
fn reached(u: &onsa_interp::Unsupported) -> ! {
    onsa_diag::internal::bug(
        Some(u.span),
        format!("the interpreter reached `{}`, which the check before the run did not find", u.std_fn),
    )
}

/// The line the C program's panic handler writes to stderr.
const PANIC_LINE: &str = "onsa-conformance-panic:";

/// The panic the C program reported on stderr (`PANIC_LINE at=<n> msg=<m>`;
/// `n` is -1 for `init`, the block otherwise).
fn c_panic(stderr: &str) -> Result<Panic, String> {
    let line = stderr
        .lines()
        .find_map(|l| l.strip_prefix(PANIC_LINE))
        .ok_or_else(|| format!("the program exited as panicking but wrote no `{PANIC_LINE}` line:\n{stderr}"))?;
    let rest = line.trim_start().strip_prefix("at=").ok_or("no `at=` in the panic line")?;
    let (at, msg) = rest.split_once(" msg=").ok_or("no ` msg=` in the panic line")?;
    let at = match at.parse::<i64>().map_err(|e| format!("bad `at={at}`: {e}"))? {
        -1 => At::Init,
        b => At::Block(u32::try_from(b).map_err(|_| format!("bad `at={b}`"))?),
    };
    Ok(Panic { at, message: msg.to_string() })
}

/// The C program: reads the `init` values, the `block` values and the inputs
/// from stdin, runs the blocks, writes the outputs to stdout. The names come
/// from the C backend (`FlowApi`); the form of the calls from
/// [`crate::capi`]; the start of the program is [`c::driver_preamble`].
fn c_driver(api: &FlowApi, shape: &Shape, panic: PanicMode) -> String {
    let mut d = c::driver_preamble(&[&api.header]);
    // A panic exits with a code (the trap is never reached), and says which check and where.
    let _ = writeln!(d, "static volatile int onsa_conformance_at = -1;   /* -1: init; else the block */");
    let _ = writeln!(
        d,
        "void onsa_conformance_panic(const char* msg, const char* file, uint32_t line) {{\n  \
         fprintf(stderr, \"{PANIC_LINE} at=%d msg=%s\\n(%s:%lu)\\n\", onsa_conformance_at, msg, file, (unsigned long)line);\n  \
         _Exit({});\n}}",
        c::PANIC_EXIT
    );
    if panic == PanicMode::Reset {
        let _ = writeln!(d, "_Noreturn void onsa_reset_hook(void) {{ _Exit({}); }}", c::PANIC_EXIT);
    }
    // The C types are the backend's records (D-15); an undeclared name where
    // a record is missing: the program does not compile (never a silent type).
    let io_type = |name: &str, output: bool| {
        api.process_args.iter().find(|a| a.name == name && a.output == output).map_or_else(
            || format!("onsa_conformance_no_signal_{}", onsa_backend_c::c_ident(name)),
            |a| a.c_type.clone(),
        )
    };
    for (i, s) in shape.inputs.iter().enumerate() {
        let _ = writeln!(d, "static {} in{i}[{}][{FRAMES}];", io_type(&s.name, false), s.channels());
    }
    for (o, s) in shape.outputs.iter().enumerate() {
        let _ = writeln!(d, "static {} out{o}[{}][{FRAMES}];", io_type(&s.name, true), s.channels());
    }
    d.push_str(&capi::storage(api, "mem", "bulk"));
    let _ = writeln!(d, "int main(void) {{");
    let _ = writeln!(d, "  if (!onsa_driver_signals()) return {};", c::SETUP_EXIT);
    if let Some(ty) = capi::params_type(api) {
        let _ = writeln!(d, "  {ty} p;\n  memset(&p, 0, sizeof p);");
    }
    for (i, (name, _)) in shape.config.iter().enumerate() {
        let t = api.config_fields.iter().flatten().find(|f| &f.name == name).map_or_else(
            || format!("onsa_conformance_no_init_input_{}", onsa_backend_c::c_ident(name)),
            |f| f.c_type.clone(),
        );
        let _ = writeln!(d, "  {t} c{i};\n  onsa_driver_need(&c{i}, sizeof c{i});");
    }
    for (name, _, _) in &shape.params {
        // An undeclared field where the record is missing: the program does not compile.
        let f = api.params_fields.iter().flatten().find(|f| &f.name == name).map_or_else(
            || format!("onsa_conformance_no_param_{}", onsa_backend_c::c_ident(name)),
            |f| f.c_name.clone(),
        );
        let _ = writeln!(d, "  onsa_driver_need(&p.{f}, sizeof p.{f});");
    }
    for i in 0..shape.inputs.len() {
        let _ = writeln!(d, "  onsa_driver_need(in{i}, sizeof in{i});");
    }
    let frames = if shape.has_events() {
        d.push_str("  uint32_t frames; onsa_driver_need(&frames, sizeof frames);\n");
        capi::events(&mut d, api, shape.events.iter().map(|e| (e.pos, e.input.as_str(), e.payload.is_some())));
        if !shape.events.is_empty() {
            d.push_str("  uint32_t next = 0;\n");
        }
        "frames".to_string()
    } else {
        BLOCK.to_string()
    };
    let state = capi::state_type(api);
    let _ = writeln!(d, "  memset(bulk, 0xA5, sizeof bulk);");
    let _ = writeln!(d, "  {state}* s = ({state}*)mem;");
    // Without a bulk region the harness passes NULL (spec §14.2).
    let bulk = format!("{} ? bulk : NULL", name(&api.symbol, ApiName::BulkSize));
    let cfg = |f: &onsa_backend_c::ApiField| match shape.config.iter().position(|(n, _)| *n == f.name) {
        Some(i) => format!("c{i}"),
        // An undeclared name: the program does not compile (never a silent value).
        None => format!("onsa_conformance_no_value_for_{}", f.c_name),
    };
    let init = capi::init(&mut d, api, "s", &bulk, &cfg, &format!("{SAMPLE_RATE:.1}f"));
    let _ = writeln!(d, "  if ({init} != 0) return {};", c::API_ERROR_EXIT);
    let _ = writeln!(d, "  for (uint32_t b = 0; b < {FRAMES} / {frames}; b++) {{");
    let _ = writeln!(d, "    onsa_conformance_at = (int)b;");
    for (i, s) in shape.inputs.iter().enumerate() {
        if let Some(n) = s.planar {
            let chans: Vec<String> = (0..n).map(|c| format!("in{i}[{c}] + b * {frames}")).collect();
            let _ = writeln!(d, "    const {}* in{i}_ch[{n}] = {{ {} }};", io_type(&s.name, false), chans.join(", "));
        }
    }
    for (o, s) in shape.outputs.iter().enumerate() {
        if let Some(n) = s.planar {
            let chans: Vec<String> = (0..n).map(|c| format!("out{o}[{c}] + b * {frames}")).collect();
            let _ = writeln!(d, "    {}* out{o}_ch[{n}] = {{ {} }};", io_type(&s.name, true), chans.join(", "));
        }
    }
    let io = |a: &onsa_backend_c::IoArg| {
        let (list, prefix) = if a.output { (&shape.outputs, "out") } else { (&shape.inputs, "in") };
        Some(match list.iter().position(|s| s.name == a.name) {
            Some(i) if list[i].planar.is_some() => format!("{prefix}{i}_ch"),
            Some(i) => format!("{prefix}{i}[0] + b * {frames}"),
            // An undeclared name: the program does not compile (never a silent NULL).
            None => format!("onsa_conformance_no_signal_{}", a.c_name),
        })
    };
    let events = (!shape.events.is_empty()).then(|| {
        let _ = writeln!(
            d,
            "    uint32_t first = next;
    while (next < {}u && events[next].pos < (b + 1) * frames) {{
        events[next++].pos -= b * frames;
    }}",
            shape.events.len()
        );
        ("events + first", "(next - first)".to_string())
    });
    if shape.event_out.is_some() {
        let n = events.as_ref().map_or("0", |(_, n)| n.as_str());
        let a = name(&api.symbol, ApiName::OutEventsPerFrame);
        capi::events_out(&mut d, api, &format!("{a} * frames + {n}"));
    }
    let process = capi::process(api, "s", "&p", events, &io, &frames);
    let _ = writeln!(d, "    int status = {process};");
    if let Some((scalar, _)) = shape.event_out {
        capi::check_events_out(&mut d);
        d.push_str("    if (events_out.len > events_out.cap) { fprintf(stderr, \"event count exceeds cap\\n\"); return EXIT_FAILURE; }
    onsa_driver_write(&events_out.len, sizeof events_out.len);
    for (uint32_t j = 0; j < events_out.len; j++) {
        onsa_driver_write(&events_out.data[j].pos, sizeof events_out.data[j].pos);\n");
        if scalar.is_some() {
            d.push_str("        onsa_driver_write(&events_out.data[j].value, sizeof events_out.data[j].value);\n");
        }
        d.push_str("    }\n    free(events_mem);\n");
    }
    let _ = writeln!(d, "    if (status != 0) return {};", c::API_ERROR_EXIT);
    let _ = writeln!(d, "  }}");
    for (o, s) in shape.outputs.iter().enumerate() {
        let _ = writeln!(
            d,
            "  for (uint32_t c = 0; c < {}; c++) fwrite(out{o}[c], sizeof out{o}[c][0], {FRAMES}, stdout);",
            s.channels()
        );
    }
    let _ = writeln!(d, "  return 0;\n}}");
    d
}

/// Compile the program of one flow; its path.
fn c_build(
    out: &BuildOutput,
    api: &FlowApi,
    shape: &Shape,
    t: &Toolchain,
    (dir, sorted): (&Path, &mut Vec<String>),
) -> Result<std::path::PathBuf, String> {
    let dir = dir.join(&api.symbol);
    let driver = c_driver(api, shape, out.settings.panic);
    c::compile_driver(t, out, &dir, "driver.c", &driver, "onsa_conformance_panic", &[], Some(sorted))
}

/// Run the program with `input` on stdin, within [`c::RUN_TIMEOUT`].
fn c_exec(exe: &Path, t: &Toolchain, input: Vec<u8>, shape: &Shape, block: u32) -> Result<Run, String> {
    let done = c::run_program(exe, &[], t.runner, input, c::RUN_TIMEOUT)?;
    let Some(status) = done.status else {
        return Err(format!("the program ran longer than {}s", c::RUN_TIMEOUT.as_secs()));
    };
    let (bytes, err) = (done.stdout, done.stderr);
    match status.code() {
        Some(0) => {}
        Some(c::PANIC_EXIT) => return Ok(Run::Panicked(c_panic(&err)?)),
        Some(code) => {
            let what = c::exit_meaning(c::DriverKind::Conformance, code)
                .map_or_else(|| format!("exit {code}"), str::to_string);
            return Err(format!("the program failed: {what}\n{err}"));
        }
        None => return Err(format!("the program ended by a signal ({status})\n{err}")),
    }
    let mut output = Output::default();
    let mut at = 0;
    if let Some((scalar, _)) = shape.event_out {
        let mut take = |n| {
            let b = bytes.get(at..at + n).ok_or_else(|| format!("short event output at byte {at}"))?;
            at += n;
            Ok::<_, String>(b)
        };
        for b in 0..FRAMES / block {
            let n = u32::from_le_bytes(take(4)?.try_into().unwrap());
            for j in 0..n {
                let pos = u32::from_le_bytes(take(4)?.try_into().unwrap());
                if pos >= block {
                    return Err(format!("C event {j} pos {pos} outside block {b}"));
                }
                let v = match scalar {
                    Some(s) => s.read(take(s.size())?).map_err(|e| format!("event {j} value: {e}"))?,
                    None => Value::Unit,
                };
                output.events.push((b * block + pos, v));
            }
        }
    }
    for s in &shape.outputs {
        let n = s.scalar.size();
        for _ in 0..s.channels() {
            let len = n * FRAMES as usize;
            let Some(b) = bytes.get(at..at + len) else {
                return Err(format!("the program wrote {} bytes, fewer than its outputs", bytes.len()));
            };
            output.channels.push(b.chunks_exact(n).map(|x| s.scalar.read(x)).collect::<Result<Vec<_>, _>>()?);
            at += len;
        }
    }
    if at != bytes.len() {
        return Err(format!("the program wrote {} bytes, more than its outputs ({at})", bytes.len()));
    }
    Ok(Run::Done(output))
}

/// The result of one build.
#[derive(Debug, Default)]
pub struct Outcome {
    /// A line per flow.
    pub report: Vec<String>,
    pub problems: Vec<String>,
    /// The flows compared.
    pub compared: usize,
    /// The flows not compared, with the reason: counted, never dropped (R-113 3).
    pub skipped: Vec<(String, String)>,
    /// The warnings of the compiles sorted ([`c::sort`], R-564).
    pub sorted: Vec<String>,
}

/// Run every flow the build exported in both, with the C of toolchain `t`.
/// `dir` is a scratch directory. The interpreter runs on the stack of a
/// command (R-05, `onsa_diag::stack`), under a guard on that thread: an
/// internal error of the interpreter is a problem of this build with its
/// position (S-67), not a panic of the caller's thread (P-2).
pub fn run(out: &BuildOutput, t: &Toolchain, dir: &Path) -> Outcome {
    onsa_driver::guard_on_stack(|| run_on_stack(out, t, dir)).unwrap_or_else(|e| Outcome {
        problems: vec![format!(
            "conformance: {}",
            e.render(&onsa_diag::SourceMap::default()).trim_end().replace('\n', "\n  ")
        )],
        ..Default::default()
    })
}

fn run_on_stack(out: &BuildOutput, t: &Toolchain, dir: &Path) -> Outcome {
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
    for api in &out.unit.flows {
        let Some((i, meta)) = module.flows.iter().enumerate().find(|(_, m)| m.name == api.flow) else {
            outcome.problems.push(format!("exported flow `{}` is not in the module", api.flow));
            continue;
        };
        let shape = match Shape::of(module, meta) {
            Ok(s) => s,
            Err(reason) => {
                outcome.report.push(format!("{}: skipped ({reason})", meta.name));
                outcome.skipped.push((meta.name.clone(), reason));
                continue;
            }
        };
        match compare_flow(out, api, i, &shape, t, fp, (dir, &mut outcome.sorted)) {
            Ok(line) => {
                outcome.compared += 1;
                outcome.report.push(format!("{}: {line}", meta.name));
            }
            Err(e) => {
                outcome.compared += 1;
                outcome.problems.push(format!("{}: {e}", meta.name));
            }
        }
    }
    outcome
}

fn compare_flow(
    out: &BuildOutput,
    api: &FlowApi,
    i: usize,
    shape: &Shape,
    t: &Toolchain,
    fp: FpMode,
    (dir, sorted): (&Path, &mut Vec<String>),
) -> Result<String, String> {
    let meta = &out.module.flows[i];
    let exact = !reaches_transcendental(&out.module, meta);
    let exe = c_build(out, api, shape, t, (dir, sorted))?;
    let labels: Vec<String> = shape
        .outputs
        .iter()
        .flat_map(|s| {
            (0..s.channels()).map(move |c| match s.planar {
                None => format!("`{}`", s.name),
                Some(_) => format!("`{}` channel {c}", s.name),
            })
        })
        .collect();
    let mut stats = Stats::default();
    let mut panics = 0u32;
    let count = STIMULI + u32::from(exact && fp != FpMode::Strict);
    let extra = (shape.event_out.is_some() && !shape.inputs.is_empty()).then_some(STIMULI + 1);
    for k in (0..count).chain(extra) {
        let run = |block| {
            let stimuli = shape.stimuli(k);
            let input = shape.stdin(&stimuli, block);
            let i = interp_run(&out.module, meta, shape, stimuli, block, fp)?;
            let c = c_exec(&exe, t, input, shape, block)?;
            Ok::<_, String>((i, c))
        };
        let (i, c) = run(BLOCK).map_err(|e| format!("stimulus {k}: {e}"))?;
        // Compare the two divisions exactly within each backend, then the split
        // results across backends under §13.4. This also covers the unsplit pair.
        if shape.has_events() {
            let (wi, wc) = run(FRAMES).map_err(|e| format!("stimulus {k}, one call: {e}"))?;
            for (side, whole, split) in [("interpreter", wi, &i), ("C", wc, &c)] {
                let context = format!("stimulus {k}, {side}");
                match (whole, split) {
                    (Run::Done(x), Run::Done(y)) => {
                        Stats::default().compare(&x, y, &labels, true, &context, ("one call", "two calls"))?;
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
            }
        }
        let (i, c) = match (i, c) {
            (Run::Panicked(a), Run::Panicked(b)) if same_panic(&a, &b) => {
                panics += 1;
                continue;
            }
            (Run::Panicked(a), Run::Panicked(b)) => {
                return Err(format!(
                    "stimulus {k}: both panic, but differently: the interpreter in {} ({}), the C in {} ({})",
                    a.at, a.message, b.at, b.message
                ));
            }
            (Run::Panicked(m), Run::Done(_)) => {
                return Err(format!(
                    "stimulus {k}: the interpreter panics in {} ({}), the C does not",
                    m.at, m.message
                ));
            }
            (Run::Done(_), Run::Panicked(m)) => {
                return Err(format!(
                    "stimulus {k}: the C panics in {} ({}), the interpreter does not",
                    m.at, m.message
                ));
            }
            (Run::Done(i), Run::Done(c)) => (i, c),
        };
        stats.compare(&c, &i, &labels, exact, &format!("stimulus {k}"), ("C", "interpreter"))?;
    }
    let Stats { samples, differ, worst, events } = stats;
    let count = count + u32::from(extra.is_some());
    // A successful call can legitimately emit an empty list: its count is still compared.
    if samples == 0 && (shape.event_out.is_none() || panics == count) {
        return Err(format!(
            "compared no sample: every stimulus panics in both ({panics} of {count}); give the flow inputs that do not \
             always panic"
        ));
    }
    if worst > 2 {
        return Err(format!("worst difference {worst} ULP exceeds the precision target (2 ULP, S-14)"));
    }
    let compared = if shape.event_out.is_some() { format!("{events} events") } else { format!("{samples} samples") };
    Ok(format!(
        "{compared}, {differ} differ, max {worst} ULP{} ({})",
        if panics > 0 { format!(", {panics} stimuli panic in both") } else { String::new() },
        if exact { "bit-exact required" } else { "2 ULP tolerance" }
    ))
}

#[derive(Default)]
struct Stats {
    samples: usize,
    events: usize,
    differ: usize,
    worst: u64,
}

impl Stats {
    fn compare(
        &mut self,
        a: &Output,
        b: &Output,
        labels: &[String],
        exact: bool,
        context: &str,
        (left, right): (&str, &str),
    ) -> Result<(), String> {
        let mut value = |x: &Value, y: &Value, field: &dyn Fn() -> String| {
            if same(x, y) || matches!((x, y), (Value::Unit, Value::Unit)) {
                return Ok(());
            }
            // Retain the worst ULP report for audio. For events, name the failing field.
            if !exact
                && let Some(d) = distance(x, y)
                && (d <= 2 || !labels.is_empty())
            {
                self.differ += 1;
                self.worst = self.worst.max(d);
                return Ok(());
            }
            Err(format!("{context}, {} differs: {left} {x:?} vs {right} {y:?}", field()))
        };
        for (ch, (xs, ys)) in a.channels.iter().zip(&b.channels).enumerate() {
            for (n, (x, y)) in xs.iter().zip(ys).enumerate() {
                self.samples += 1;
                value(x, y, &|| format!("output {}, sample {n}", labels[ch]))?;
            }
        }
        let (n, m) = (a.events.len(), b.events.len());
        if n != m {
            return Err(format!("{context}, event count differs: {left} {n} vs {right} {m}"));
        }
        for (j, ((p, x), (q, y))) in a.events.iter().zip(&b.events).enumerate() {
            self.events += 1;
            if p != q {
                return Err(format!("{context}, event {j} pos differs: {left} {p} vs {right} {q}"));
            }
            value(x, y, &|| format!("event {j} value"))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c::Runner;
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

    const FLOWS: &str = "pub flow f(x: F32 at sample, n: I32 at init) -> F32 at sample {\n  x * F32.round_from(n)\n}\n";

    #[test]
    fn shapes_and_the_flows_that_are_skipped() {
        let mut out = build(FLOWS, &["f"]);
        let meta = out.module.flows[0].clone();
        let shape = Shape::of(&out.module, &meta).unwrap();
        assert_eq!(
            shape.config.iter().map(|(n, s)| (n.as_str(), *s)).collect::<Vec<_>>(),
            [("n", Scalar::Int(IntKind::I32))]
        );
        assert_eq!(shape.inputs.len(), 1);
        assert!(shape.params.is_empty());
        let driver = c_driver(&out.unit.flows[0], &shape, PanicMode::Trap);
        assert!(!driver.contains("&p,") && !driver.contains("t_f_params"));
        // A type the harness cannot feed: the flow is skipped with the reason, never dropped.
        let mut odd = meta.clone();
        odd.sig_inputs[0].1 = out.module.tys.intern(TyKind::Tuple(Box::new([])));
        let why = Shape::of(&out.module, &odd).unwrap_err();
        assert!(why.contains("the `sample` input `x`") && why.contains("is not a scalar"), "{why}");
        let mut odd = meta.clone();
        odd.params.push(("k".into(), Types::float(FloatKind::F32), None));
        assert!(Shape::of(&out.module, &odd).unwrap_err().contains("1 `block` inputs but 0 fields"));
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
        let o = run(&out, &t, Path::new("/nonexistent"));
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
                assert_eq!(distance(&s.read(&b).unwrap(), &v), Some(0), "{s:?} {v:?}");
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
    fn distances() {
        assert_eq!(distance(&Value::F32(f32::NAN), &Value::F32(-f32::NAN)), Some(0));
        assert_eq!(distance(&Value::F64(f64::NAN), &Value::F64(f64::NAN)), Some(0));
        assert_eq!(distance(&Value::F32(1.0), &Value::F32(f32::from_bits(1.0f32.to_bits() + 2))), Some(2));
        assert_ne!(distance(&Value::F32(0.0), &Value::F32(-0.0)), Some(0));
        // A NaN is never within a tolerance of a value that is not a NaN, even
        // when the bits are next to each other (S-106).
        assert_eq!(distance(&Value::F32(f32::from_bits(0x7f80_0001)), &Value::F32(f32::INFINITY)), None);
        assert_eq!(distance(&Value::F32(f32::MAX), &Value::F32(f32::from_bits(0x7f80_0001))), None);
        assert_eq!(distance(&Value::F64(f64::from_bits(0x7ff0_0000_0000_0001)), &Value::F64(f64::INFINITY)), None);
        assert_eq!(distance(&Value::F64(f64::from_bits(0xfff8_0000_0000_0000)), &Value::F64(1.0)), None);
        assert_eq!(
            distance(&Value::F32(f32::from_bits(0x7fc0_0001)), &Value::F32(f32::from_bits(0xff80_0001))),
            Some(0)
        );
        assert_eq!(distance(&Value::I32(3), &Value::I32(3)), Some(0));
        assert_eq!(distance(&Value::I32(3), &Value::I32(4)), None);
        assert_eq!(distance(&Value::I32(3), &Value::U32(3)), None);
        assert_eq!(distance(&Value::Bool(true), &Value::Bool(false)), None);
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

    /// The package of `the_flows_that_reach_a_transcendental`: one flow for each way that §13.4 says a flow does or
    /// does not reach a transcendental primitive (the source of the build is `REACH`).
    const REACH: &str = r#"use std.math.{abs, cos, exp, floor, max, min, sin, sqrt}

const K: F32 = sin(0.5)

pub struct Holder {
  gain: F32,
  curve: rt fn(F32) -> F32,
}

rt fn decay(x: F32) -> F32 {
  exp(x)
}

rt fn plain(x: F32) -> F32 {
  x + 1.0
}

rt fn wrap[T: Float](x: T) -> T {
  exp(x)
}

rt fn apply(f: rt fn(F32) -> F32, x: F32) -> F32 {
  f.(x)
}

rt fn through_value(x: F32) -> F32 {
  apply(decay, x)
}

rt fn through_closure(x: F32) -> F32 {
  apply(fn(y) { sin(y) }, x)
}

rt fn formed_only(x: F32) -> F32 {
  let h = Holder { gain: 2.0, curve: decay }
  x * h.gain
}

pub flow in_process(x: F32 at sample) -> F32 at sample {
  sin(x)
}

pub flow in_a_branch(x: F32 at sample) -> F32 at sample {
  if x > 0.0 { sin(x) } else { x }
}

pub flow in_an_rt_fn(x: F32 at sample) -> F32 at sample {
  decay(x)
}

pub flow in_a_generic(x: F32 at sample) -> F32 at sample {
  wrap(x)
}

flow inner(x: F32 at sample) -> F32 at sample {
  cos(x)
}

pub flow in_an_instance(x: F32 at sample) -> F32 at sample {
  inner~(x)
}

pub flow in_init(x: F32 at sample, f0: F32 at init) -> F32 at sample {
  let w = sin(f0)
  x * w
}

pub flow in_block(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) g: F32 at block) -> F32 at sample {
  let c = exp(g)
  x * c
}

pub flow in_a_value(x: F32 at sample) -> F32 at sample {
  through_value(x)
}

pub flow in_a_closure(x: F32 at sample) -> F32 at sample {
  through_closure(x)
}

pub flow in_a_value_not_called(x: F32 at sample) -> F32 at sample {
  formed_only(x)
}

pub flow exact_ops(x: F32 at sample) -> F32 at sample {
  max(min(abs(floor(sqrt(x))), 4.0), 0.0)
}

pub flow unreached(x: F32 at sample) -> F32 at sample {
  plain(x)
}

pub flow reads_a_const(x: F32 at sample) -> F32 at sample {
  x + K
}
"#;

    /// §13.4: the judgment is per flow, from the entries of the flow ("Core の到達解析で超越関数のプリミティブに到達する
    /// flow は全ての出力を許容誤差で、到達しない flow はビット一致で比べる"). `exp exp2 log log2 sin cos tan tanh pow` are
    /// the transcendental ones; `sqrt floor ceil trunc round abs min max` are exact (the first paragraph of §13.4).
    /// "Reach" is the one of §15.2: the functions and the `const` that the entries read, the instances of the flows
    /// they make, and the functions used as values (§6.1). One build for all the rows.
    #[test]
    fn the_flows_that_reach_a_transcendental() {
        // (flow, whether it reaches one, where the text says so)
        let rows: &[(&str, bool, &str)] = &[
            ("in_process", true, "`sin` in `process`"),
            ("in_a_branch", true, "`sin` in one arm of an `if` in `process`"),
            ("in_an_rt_fn", true, "`process` calls an `rt fn` that calls `exp`"),
            ("in_a_generic", true, "`process` calls a generic `rt fn` that calls `exp`"),
            ("in_an_instance", true, "the flow makes an instance of a flow that calls `cos`"),
            ("in_init", true, "`sin` of an `init` input: only the `init` stage reaches it (the unit is the flow)"),
            ("in_block", true, "`exp` of a `block` input: only the `block` stage reaches it"),
            ("in_a_value", true, "an `rt fn` passes a function value to one that calls it; `exp` is in the value"),
            ("in_a_closure", true, "an `rt fn` passes an anonymous function that calls `sin`"),
            ("in_a_value_not_called", true, "an `rt fn` makes a function value (a field) that nothing calls"),
            ("exact_ops", false, "`sqrt`, `floor`, `abs`, `min`, `max` only"),
            ("unreached", false, "`decay` (with `exp`) is in the module, and this flow does not reach it"),
            // §13.4 ("Core の到達解析") and §6.6 (S-1336): a transcendental in the initializer of a `const` that the flow reads does not count: the initializer is evaluated at build time, and the harness judges the module after it.
            (
                "reads_a_const",
                false,
                "reads `const K: F32 = sin(0.5)`: the initializer is evaluated at build time (§6.6)",
            ),
        ];
        let names: Vec<&str> = rows.iter().map(|r| r.0).collect();
        let out = build(REACH, &names);
        for &(name, want, why) in rows {
            let meta = out
                .module
                .flows
                .iter()
                .find(|f| f.name == format!("m.{name}"))
                .unwrap_or_else(|| panic!("no flow `{name}`"));
            assert_eq!(reaches_transcendental(&out.module, meta), want, "{name}: {why}");
        }
    }
}
