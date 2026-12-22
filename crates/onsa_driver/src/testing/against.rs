//! `onsa test --against <command>`: compare the implementations of the exported flows in a program that
//! `onsa build --harness` made the frame of. Onsa makes the inputs, the program runs them, and both sides
//! must agree in every bit (NaNs count as one value, §13.4).
//!
//! A flow with a tuned C is compared with the generated C of the same program. A flow without one is compared
//! with the interpreter, if its result does not depend on the C library.

use super::inputs::{Point, params_at, span};
use super::random_seed;
use crate::backends::wire;
use crate::build::{build_comparison, c_hash, resolve_target};
use crate::{Analyzed, BuildError, Loaded, guard_on_stack};
use link::{Link, Request, Stop};
use onsa_core::{CTy, FloatKind, FlowMeta, Lit, Types, reach::FlowFp};
use onsa_interp::{ArrayData, Failure, FpMode, Interp, Value, random::Rng, show, slot, value::Slot};
use script::{Block, Maker, Step, describe, input_channels, shrink};

mod link;
mod script;

const SCRIPTS: u32 = 12;
const STEPS: usize = 60;
/// The most runs to make a failing script small.
const SHRINK: usize = 400;
/// The version of the messages of `onsa_harness.c`.
const VERSION: u32 = 2;

#[derive(Debug, Clone, Default)]
pub struct AgainstOptions {
    /// A program that speaks the messages on its standard input and output.
    pub command: String,
    pub filter: Option<String>,
    pub seed: u64,
}

#[derive(Debug)]
pub enum AgainstRun {
    Ran(AgainstReport),
    /// `--filter` matched no exported flow.
    NoMatch,
    /// The program, the line or the harness is at fault: no verdict.
    Stopped(String),
}

#[derive(Debug, Default)]
pub struct AgainstReport {
    pub flows: Vec<Compared>,
    /// The compiler of the harness.
    pub compiler: String,
    /// Requests sent again.
    pub again: usize,
    pub stopped: Option<String>,
    compile_hint: bool,
    environment_hint: bool,
    ftz: bool,
}

/// One flow, once for each tuned C.
#[derive(Debug)]
pub struct Compared {
    pub path: String,
    /// `tnd_ and generated`; empty when skipped.
    pub sides: String,
    pub verdict: Verdict,
}

#[derive(Debug)]
pub enum Verdict {
    Same {
        frames: u64,
        /// Nanoseconds a frame of the reference and of the other, when both ran in the program.
        speed: Option<[f64; 2]>,
    },
    Different {
        message: String,
        omitted: usize,
        /// The calls of a small script that differs, or the tail of the original.
        steps: Vec<String>,
        between: Option<String>,
    },
    Skipped(String),
}

impl AgainstReport {
    pub fn failed(&self) -> usize {
        self.flows.iter().filter(|f| matches!(f.verdict, Verdict::Different { .. })).count()
    }

    pub fn render_text(&self) -> String {
        let mut out = String::new();
        let mut passed = 0;
        for Compared { path, sides, verdict } in &self.flows {
            match verdict {
                Verdict::Same { frames, speed } => {
                    passed += 1;
                    out.push_str(&format!("flow {path} ok: {sides}, {frames} frames\n"));
                    if let Some([a, b]) = speed {
                        out.push_str(&format!("    {a:.2} ns and {b:.2} ns a frame (not judged)\n"));
                    }
                }
                Verdict::Different { message, steps, omitted, between } => {
                    out.push_str(&format!("flow {path} failed: {sides}: {message}\n"));
                    for (i, s) in steps.iter().enumerate() {
                        let i = if i == 0 { 0 } else { i + omitted };
                        out.push_str(&format!("    step {i}: {s}\n"));
                    }
                    if let Some(line) = between {
                        out.push_str(&format!("    {line}\n"));
                    }
                }
                Verdict::Skipped(reason) => out.push_str(&format!("flow {path} skipped: {reason}\n")),
            }
        }
        out.push_str(&format!("{passed} passed, {} failed (harness by {}", self.failed(), self.compiler));
        if self.again > 0 {
            out.push_str(&format!(", {} requests sent again", self.again));
        }
        out.push_str(")\n");
        let mut advise = |text: &str| {
            out.push_str(text);
            if self.ftz {
                out.push_str(" A strict-ftz target also needs FTZ/DAZ on.");
            }
            out.push('\n');
        };
        if self.compile_hint {
            advise("Compile the tuned C with the flags at the top of the generated C, including -ffp-contract=off.");
        }
        if self.environment_hint {
            advise(
                "Set the floating-point environment on entry and put the host's back on return, \
                e.g. `fenv_t e; fegetenv(&e); fesetenv(FE_DFL_ENV);` … `fesetenv(&e);` (spec §15.5).",
            );
        }
        out
    }
}

/// Build the package for `target` as the harness was built, and compare what the program has.
pub fn run_against(
    loaded: &Loaded,
    analyzed: &Analyzed,
    target: &str,
    opts: &AgainstOptions,
) -> Result<AgainstRun, BuildError> {
    let resolved = resolve_target(loaded, target)?;
    let build = build_comparison(loaded, analyzed, &resolved.settings, None)?;
    crate::build::check_harness(&build.module, build.settings.panic)?;
    let module = loaded.focus_module();
    guard_on_stack(|| {
        let m = &build.module;
        let filter = opts.filter.as_deref().unwrap_or_default();
        let mut flows: Vec<_> =
            m.exports.flows.iter().map(|&(_, i)| i).filter(|&i| m.flows[i].name.contains(filter)).collect();
        if flows.is_empty() && !filter.is_empty() {
            return AgainstRun::NoMatch;
        }
        if let Some(module) = module {
            flows.retain(|&i| m.flows[i].name.rsplit_once('.').unwrap().0 == module);
        }
        if flows.is_empty() {
            return AgainstRun::Ran(AgainstReport::default());
        }
        let fp = build.settings.fp_mode().unwrap_or(FpMode::Strict);
        let run = Run {
            interp: &Interp::with_fp(m, fp),
            ftz: fp != FpMode::Strict,
            hash: c_hash(&build.unit),
            seed: opts.seed,
        };
        match run.flows(&flows, &opts.command) {
            Ok(report) => AgainstRun::Ran(report),
            Err(message) => AgainstRun::Stopped(message),
        }
    })
    .map_err(|error| BuildError::Internal { sources: loaded.sources.clone(), error: Box::new(error) })
}

struct Run<'a> {
    interp: &'a Interp<'a>,
    ftz: bool,
    hash: u64,
    seed: u64,
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], Stop> {
        let Some((a, b)) = self.0.split_at_checked(n) else {
            return Err(Stop::Line("the harness sent a short reply".into()));
        };
        self.0 = b;
        Ok(a)
    }

    fn u32(&mut self) -> Result<u32, Stop> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn text(&mut self) -> Result<String, Stop> {
        let n = self.u32()? as usize;
        Ok(String::from_utf8_lossy(self.take(n)?).into_owned())
    }

    fn flow(&mut self) -> Result<(String, Vec<String>), Stop> {
        let path = self.text()?;
        let mut names = Vec::new();
        for _ in 0..self.u32()? {
            self.take(12)?;
            names.push(self.text()?);
        }
        if names.is_empty() {
            return Err(Stop::Line(format!("the harness reported no implementations for flow {path}")));
        }
        Ok((path, names))
    }
}

struct Hello {
    max_frames: u32,
    max_events: u32,
    host_ftz: bool,
    clock_hz: u32,
    /// The path and the names of the implementations of each flow.
    flows: Vec<(String, Vec<String>)>,
    compiler: String,
}

/// One side of a comparison.
#[derive(Clone, Copy)]
enum Side {
    Interpreter,
    /// A row of the table of the flow in the program.
    Program(u32),
}

/// What one call left: the status, a complaint of the guards, the clock and the samples.
struct Reply {
    result: [u32; 3], // status, guards, latency (on failure)
    clock: u32,
    samples: Vec<u8>,
}

const GUARDS: [&str; 5] = [
    "wrote outside its state",
    "wrote outside its bulk memory",
    "wrote outside the frames of an output",
    "wrote to an input",
    "did not restore the floating-point environment of the host (the rounding, FTZ/DAZ, or the exception flags that arithmetic raises)",
];

#[derive(Clone, Copy)]
enum Hint {
    Compile,
    Environment,
}

fn complaint(guards: u32, hint: &mut Option<Hint>) -> String {
    if guards & (1 << 4) != 0 {
        *hint = Some(Hint::Environment);
    }
    let which = GUARDS.iter().enumerate().filter(|(i, _)| guards >> i & 1 != 0).map(|(_, s)| *s);
    which.collect::<Vec<_>>().join(", ")
}

/// The state of the interpreter's side.
struct Interpreted {
    state: Option<Slot>,
    latency: u32,
    params: Value,
    panicked: bool,
}

/// The instances of the program: the reference, the one under test, and another of the latter that runs between.
const REFERENCE: u8 = 0;
const TESTED: u8 = 1;
const BETWEEN: u8 = 2;

fn other_rate(rate: f32) -> f32 {
    if rate == 48000.0 { 44100.0 } else { 48000.0 }
}

fn between(i: usize, step: &Step) -> bool {
    i % 3 == 1 && matches!(step, Step::Process(_))
}

struct Pair<'a, 'm> {
    run: &'a Run<'m>,
    flow: &'a FlowMeta,
    /// The flow in the table of the program.
    row: u32,
    reference: Side,
    tested: u32,
    names: [&'a str; 2],
    outputs: Vec<(String, CTy)>,
    defaults: Option<Value>,
    /// The least clock ticks of a block of [`TIMED`] frames.
    ticks: [u32; 2],
    frames: u64,
    step: usize,
    second: bool,
    hint: Option<Hint>,
}

const TIMED: u32 = 64;

impl Run<'_> {
    fn hello(&self, link: &mut Link) -> Result<Hello, Stop> {
        let reply = link.call(Request::Hello, &[])?;
        let mut r = Reader(&reply);
        let version = r.u32()?;
        if version != VERSION {
            return Err(Stop::Line(format!("the harness speaks version {version} of the messages, not {VERSION}")));
        }
        if r.take(8)? != self.hash.to_le_bytes() {
            let message = "the harness was built from another source or target; \
                run `onsa build --harness` for this target again, and compile it";
            return Err(Stop::Line(message.into()));
        }
        let [max_frames, max_events, ftz, clock_hz, count] = [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];
        let compiler = r.text()?;
        let mut flows = Vec::new();
        for i in 0..count {
            let reply = link.call(Request::Flow, &i.to_le_bytes())?;
            flows.push(Reader(&reply).flow()?);
        }
        Ok(Hello { max_frames, max_events, host_ftz: ftz != 0, clock_hz, flows, compiler })
    }

    fn flows(&self, selected: &[usize], command: &str) -> Result<AgainstReport, String> {
        let mut link = Link::open(command)?;
        let line = |stop: Stop| match stop {
            Stop::Line(message) => message,
            Stop::Gone(status) => format!("`{command}` ended without an answer ({status})"),
        };
        let hello = self.hello(&mut link).map_err(line)?;
        let mut report = AgainstReport { compiler: hello.compiler.clone(), ftz: self.ftz, ..Default::default() };
        let fp = onsa_core::reach::flow_fp(self.interp.m);
        for &index in selected {
            let flow = &self.interp.m.flows[index];
            let path = flow.name.as_str();
            let skipped = |reason: String| Compared {
                path: path.into(),
                sides: String::new(),
                verdict: Verdict::Skipped(reason),
            };
            if let Some(reason) = onsa_backend_c::harness::unsupported(self.interp.m, flow) {
                report.flows.push(skipped(reason.into()));
                continue;
            }
            let Some(row) = hello.flows.iter().position(|(name, _)| name == path) else {
                report.stopped = Some(format!("flow {path} is missing from the harness"));
                break;
            };
            let names = &hello.flows[row].1;
            let pairs: Vec<_> = if names.len() > 1 {
                (1..names.len()).map(|i| (Side::Program(0), i)).collect()
            } else if let Some(reason) = self.not_exact(flow, &fp[index]) {
                report.flows.push(skipped(reason));
                continue;
            } else {
                vec![(Side::Interpreter, 0)]
            };
            for (reference, tested) in pairs {
                let name = match reference {
                    Side::Interpreter => "the interpreter",
                    Side::Program(i) => &names[i as usize],
                };
                let mut pair = Pair {
                    run: self,
                    flow,
                    row: row as u32,
                    reference,
                    tested: tested as u32,
                    names: [name, &names[tested]],
                    outputs: self.outputs(flow),
                    defaults: (!flow.params.is_empty())
                        .then(|| params_at(self.interp, flow, Point::Default, &mut Rng(0))),
                    ticks: [u32::MAX; 2],
                    frames: 0,
                    step: 0,
                    second: false,
                    hint: None,
                };
                let sides = format!("{} and {name}", names[tested]);
                let verdict = match pair.compare(&mut link, &hello) {
                    Ok(v) => v,
                    Err(e) => {
                        report.stopped = Some(format!("flow {path}: {}", line(e)));
                        return Ok(report);
                    }
                };
                if matches!(reference, Side::Program(_)) {
                    report.compile_hint |= matches!(pair.hint, Some(Hint::Compile));
                    report.environment_hint |= matches!(pair.hint, Some(Hint::Environment));
                }
                report.flows.push(Compared { path: path.into(), sides, verdict });
            }
        }
        report.again = link.again;
        Ok(report)
    }

    /// Why the generated C need not agree with the interpreter in every bit.
    fn not_exact(&self, flow: &FlowMeta, fp: &FlowFp) -> Option<String> {
        const ADVICE: &str = "compare a tuned C with the generated one instead (`onsa build --harness --tuned`)";
        if let Some((f, _)) = fp.transcendentals.first() {
            return Some(format!("`{}` depends on the C library; {ADVICE}", f.name()));
        }
        if fp.relaxed {
            return Some(format!("`@fp(relaxed)` depends on the compiler; {ADVICE}"));
        }
        let roots = [Some(flow.fns.init), Some(flow.fns.reset), flow.fns.process];
        let roots: Vec<_> = roots.into_iter().flatten().collect();
        let not_run = onsa_interp::unsupported(self.interp.m, &roots);
        not_run.first().map(|u| format!("the interpreter does not run `{}`; {ADVICE}", u.std_fn))
    }

    /// The name and the element of each output channel, in declaration order.
    fn outputs(&self, flow: &FlowMeta) -> Vec<(String, CTy)> {
        let of = |(name, ty, planar): &(String, CTy, Option<u32>)| match planar {
            Some(n) => (0..*n).map(|i| (format!("{name}[{i}]"), *ty)).collect(),
            None => vec![(name.clone(), *ty)],
        };
        flow.outputs.iter().flat_map(of).collect()
    }
}

impl<'m> Pair<'_, 'm> {
    fn compare(&mut self, link: &mut Link, hello: &Hello) -> Result<Verdict, Stop> {
        let run = self.run;
        let mut maker = Maker {
            interp: run.interp,
            flow: self.flow,
            rng: Rng(random_seed(&self.flow.name, run.seed)),
            max_frames: hello.max_frames,
            max_events: hello.max_events,
            host_ftz: hello.host_ftz,
            ftz: run.ftz,
        };
        let tuned = matches!(self.reference, Side::Program(_));
        if hello.max_frames > 0 {
            for i in 0..SCRIPTS + u32::from(tuned) {
                let rate = [48000.0, 44100.0, 96000.0][i as usize % 3];
                let steps = maker.script(i);
                if let Some(message) = self.attempt(link, rate, &steps)? {
                    // Limit the cost of replaying the extra 50,000-frame script.
                    let budget = if i == SCRIPTS { 32 } else { SHRINK };
                    return self.reduce(link, rate, &steps[..self.step], message, budget);
                }
            }
        }
        let frames = self.frames;
        if frames == 0 {
            return Ok(Verdict::Skipped("no frames compared".into()));
        }
        let timed = tuned && hello.clock_hz != 0 && !self.ticks.contains(&0);
        let speed = (timed && !self.ticks.contains(&u32::MAX))
            .then(|| self.ticks.map(|t| f64::from(t) * 1e9 / f64::from(hello.clock_hz) / f64::from(TIMED)));
        Ok(Verdict::Same { frames, speed })
    }

    fn restart(&self, link: &mut Link) -> Result<(), Stop> {
        link.reopen()?;
        self.run.hello(link)?;
        Ok(())
    }

    fn reduce(
        &mut self,
        link: &mut Link,
        rate: f32,
        steps: &[Step],
        message: String,
        budget: usize,
    ) -> Result<Verdict, Stop> {
        let input = input_channels(self.run.interp, self.flow);
        let (original_hint, original_second) = (self.hint, self.second);
        let describe_steps = |steps: &[Step], second: bool, omitted: usize, message| {
            let mut lines = vec![format!("init {rate} Hz")];
            let mut numbers = Vec::new();
            for (i, step) in steps.iter().enumerate().skip(omitted) {
                lines.push(describe(self.run.interp, self.flow, step));
                if between(i, step) {
                    numbers.push((i + 1).to_string());
                }
            }
            let between = second.then(|| {
                let second = format!("a second instance (init {} Hz)", other_rate(rate));
                if numbers.is_empty() {
                    format!("{second} is made before step 1")
                } else {
                    format!(
                        "between them, {second} processes the input of step {} with the default parameters",
                        numbers.join(", ")
                    )
                }
            });
            Verdict::Different { message, steps: lines, omitted, between }
        };
        for fresh in [false, true] {
            if fresh {
                self.restart(link)?;
            }
            if self.attempt(link, rate, steps)?.is_none() {
                continue;
            }
            let small = shrink(steps.to_vec(), &input, budget, |s| {
                if fresh {
                    self.restart(link)?;
                }
                Ok(self.attempt(link, rate, s)?.is_some())
            })?;
            // A static variable may have survived init even in a successful reduction.
            self.restart(link)?;
            if let Some(message) = self.attempt(link, rate, &small)? {
                let small = &small[..self.step];
                let second = self.second;
                // A host flag left by the shrink budget need not have caused the difference.
                if let Some(plain) = script::without_host_flags(small) {
                    self.restart(link)?;
                    if let Some(message) = self.attempt(link, rate, &plain)? {
                        return Ok(describe_steps(&plain[..self.step], self.second, 0, message));
                    }
                    self.hint = Some(Hint::Environment);
                }
                return Ok(describe_steps(small, second, 0, message));
            }
        }
        self.hint = original_hint;
        let message = format!("{message} (not reproducible; not reduced, showing the original tail)");
        Ok(describe_steps(steps, original_second, steps.len().saturating_sub(8), message))
    }

    fn attempt(&mut self, link: &mut Link, rate: f32, steps: &[Step]) -> Result<Option<String>, Stop> {
        match self.steps(link, rate, steps) {
            Err(Stop::Gone(status)) => {
                self.restart(link)?;
                match self.steps(link, rate, steps) {
                    Err(Stop::Gone(_)) => {
                        self.restart(link)?;
                        Ok(Some(format!("the program ended ({status})")))
                    }
                    Ok(_) => Err(Stop::Line(format!("the program ended ({status}) but answered on retry"))),
                    Err(e) => Err(e),
                }
            }
            other => other,
        }
    }

    fn steps(&mut self, link: &mut Link, rate: f32, steps: &[Step]) -> Result<Option<String>, Stop> {
        self.step = 0;
        self.second = false;
        self.hint = None;
        let mut interpreted = None;
        let expected = match self.reference {
            Side::Program(i) => self.init(link, REFERENCE, i, rate)?,
            Side::Interpreter => {
                let side = self.interpret_init(rate);
                let result = [u32::from(side.state.is_none()), 0, side.latency];
                interpreted = Some(side);
                result
            }
        };
        let got = self.init(link, TESTED, self.tested, rate)?;
        if let Some(d) = self.disagree("init", expected, got) {
            return Ok(Some(d));
        }
        let [_, guards, _] = self.init(link, BETWEEN, self.tested, other_rate(rate))?;
        self.second = true;
        if guards != 0 {
            return Ok(Some(format!("second init: {}", complaint(guards, &mut self.hint))));
        }
        // The steps are numbered from the line of `init`.
        for (i, step) in steps.iter().enumerate() {
            self.step = i + 1;
            let at = format!("step {}", self.step);
            let b = match step {
                Step::Process(b) => b,
                Step::Reset => {
                    let guards = match &mut interpreted {
                        Some(side) => self.interpret_reset(side),
                        None => self.reset(link, REFERENCE)?,
                    };
                    let got = self.reset(link, TESTED)?;
                    if let Some(d) = self.disagree(&at, [0, guards, 0], [0, got, 0]) {
                        return Ok(Some(d));
                    }
                    continue;
                }
            };
            let a = match &mut interpreted {
                Some(side) => self.interpret(side, b),
                None => self.process(link, REFERENCE, b)?,
            };
            if between(i, step) {
                // State shared by two instances shows in the next block of the one under test.
                let mut other = b.clone();
                (other.params, other.flags) = (self.defaults.clone(), 0);
                let other = self.process(link, BETWEEN, &other)?;
                if other.result[1] != 0 {
                    return Ok(Some(format!("{at}: second instance {}", complaint(other.result[1], &mut self.hint))));
                }
            }
            let t = self.process(link, TESTED, b)?;
            let difference = self.disagree(&at, a.result, t.result).or_else(|| {
                let d = self.samples_differ(b.frames, &a.samples, &t.samples)?;
                self.hint = Some(Hint::Compile);
                Some(format!("{at}: {d}"))
            });
            if difference.is_some() {
                return Ok(difference);
            }
            self.frames += u64::from(b.frames);
            if b.frames == TIMED {
                self.ticks = [self.ticks[0].min(a.clock), self.ticks[1].min(t.clock)];
            }
        }
        Ok(None)
    }

    /// The status and the guards of both sides.
    fn disagree(&mut self, at: &str, a: [u32; 3], b: [u32; 3]) -> Option<String> {
        for (name, [_, guards, _]) in self.names.iter().zip([a, b]) {
            if guards != 0 {
                return Some(format!("{at}: {name} {}", complaint(guards, &mut self.hint)));
            }
        }
        if a[0] == b[0] && a[2] != b[2] {
            return Some(format!("{at}: latency is {} in {} and {} in {}", a[2], self.names[0], b[2], self.names[1]));
        }
        (a[0] != b[0]).then(|| {
            format!("{at}: the return value is {} in {} and {} in {}", a[0], self.names[0], b[0], self.names[1])
        })
    }

    fn samples_differ(&self, frames: u32, a: &[u8], b: &[u8]) -> Option<String> {
        let m = self.run.interp.m;
        let (mut a, mut b) = (a, b);
        let (mut first, mut count) = (None, 0);
        for (name, ty) in &self.outputs {
            for i in 0..frames {
                let (x, y) = (wire::read(m, *ty, &mut a), wire::read(m, *ty, &mut b));
                if !same(&x, &y) {
                    count += 1;
                    first.get_or_insert_with(|| {
                        let [x, y] = [x, y].map(|v| show(m, *ty, &v));
                        format!("{name}[{i}] is {x} in {} and {y} in {}", self.names[0], self.names[1])
                    });
                }
            }
        }
        first.map(|d| format!("{d} ({count} of {} samples differ)", frames as usize * self.outputs.len()))
    }

    fn init(&self, link: &mut Link, instance: u8, side: u32, rate: f32) -> Result<[u32; 3], Stop> {
        let mut b = vec![instance];
        b.extend([self.row, side, rate.to_bits()].iter().flat_map(|x| x.to_le_bytes()));
        let reply = link.call(Request::Init, &b)?;
        let mut r = Reader(&reply);
        Ok([r.u32()?, r.u32()?, r.u32()?])
    }

    fn reset(&self, link: &mut Link, instance: u8) -> Result<u32, Stop> {
        Reader(&link.call(Request::Reset, &[instance])?).u32()
    }

    fn process(&self, link: &mut Link, instance: u8, block: &Block) -> Result<Reply, Stop> {
        let mut b = vec![instance];
        b.extend(block.packed());
        let reply = link.call(Request::Process, &b)?;
        let mut r = Reader(&reply);
        let result = [r.u32()?, r.u32()?, r.u32()?];
        let clock = r.u32()?;
        let samples = r.take(self.bytes(block.frames))?.to_vec();
        Ok(Reply { result, clock, samples })
    }

    fn bytes(&self, frames: u32) -> usize {
        let wide = |ty: CTy| if ty == Types::float(FloatKind::F64) { 8 } else { 4 };
        self.outputs.iter().map(|&(_, ty)| wide(ty) * frames as usize).sum()
    }

    fn interpret_init(&self, rate: f32) -> Interpreted {
        let (it, init) = (self.run.interp, self.flow.fns.init);
        let mut args = vec![Value::F32(rate)];
        // The bulk region of a split state (§12.4) holds no value before `init`.
        if let Some(p) = it.m.fn_(init).params.get(1) {
            args.push(onsa_interp::value::unset(it.m, &onsa_interp::value::state_types(it.m), p.ty));
        }
        let state = match it.call(init, args) {
            Ok(state) => Some(slot(state)),
            Err(Failure::Panic(_)) => None,
            Err(e) => unexpected(&e),
        };
        // §11.6: the C wrapper alone stores latency in the hidden field.
        let latency = self.flow.latency.filter(|_| state.is_some()).map_or(0, |l| {
            let term = |d| onsa_core::params::attr_literal(it.m, it.m.const_ids[&d]);
            let samples = match l.samples.map(term) {
                Some(Lit::Int(n)) => n as u32,
                _ => 0,
            };
            let seconds = match l.seconds.map(term) {
                Some(Lit::F32(t)) => t,
                _ => 0.0,
            };
            samples.saturating_add((seconds * rate) as u32)
        });
        let params = self.defaults.clone().unwrap_or(Value::Unit);
        Interpreted { state, latency, params, panicked: false }
    }

    fn interpret_reset(&self, side: &mut Interpreted) -> u32 {
        let Some(state) = &side.state else { return 0 };
        // §14.2: the params given before stay, except after a failure.
        if std::mem::take(&mut side.panicked) {
            side.params = self.defaults.clone().unwrap_or(Value::Unit);
        }
        match self.run.interp.call_inout(self.flow.fns.reset, state, vec![]) {
            Ok(_) => 0,
            Err(e) => unexpected(&e),
        }
    }

    fn interpret(&self, side: &mut Interpreted, b: &Block) -> Reply {
        let (it, m) = (self.run.interp, self.run.interp.m);
        let silence =
            |status| Reply { result: [status, 0, side.latency], clock: 0, samples: vec![0; self.bytes(b.frames)] };
        let Some(state) = &side.state else { return silence(1) };
        if side.panicked {
            return silence(1);
        }
        if let Some(params) = &b.params {
            side.params = params.clone();
        }
        let mut args = Vec::new();
        if self.defaults.is_some() {
            args.push(side.params.clone());
        }
        if !self.flow.fns.constructors.is_empty() {
            args.push(span(ArrayData::Any(b.events.clone())));
        }
        args.extend(b.input(it, self.flow));
        let (joined, out) = super::flows::process_output(m, self.flow, b.frames);
        args.push(out);
        match it.call_inout(self.flow.fns.process.expect("process"), state, args) {
            Ok(_) => {}
            Err(Failure::Panic(_)) => {
                side.panicked = true;
                return silence(1);
            }
            Err(e) => unexpected(&e),
        }
        let mut samples = Vec::new();
        for v in &joined {
            each_span(v, &mut |s| (0..s.len).for_each(|i| wire::write(&mut samples, &s.array().get(i))));
        }
        Reply { result: [0; 3], clock: 0, samples }
    }
}

fn each_span(v: &Value, f: &mut impl FnMut(&onsa_interp::SpanRef)) {
    match v {
        Value::Span(s) => f(s),
        Value::Array(ArrayData::Any(xs)) => xs.iter().for_each(|x| each_span(x, f)),
        _ => unreachable!(),
    }
}

fn same(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::F32(a), Value::F32(b)) => wire::same_float(f64::from(*a), f64::from(*b)),
        (Value::F64(a), Value::F64(b)) => wire::same_float(*a, *b),
        _ => unreachable!(),
    }
}

fn unexpected(e: &Failure) -> ! {
    onsa_diag::internal::bug(Some(e.span()), format!("unexpected flow failure: {e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_flow_needs_an_implementation() {
        let mut r = Reader(b"\x05\0\0\0dsp.x\0\0\0\0");
        assert!(
            matches!(r.flow(), Err(Stop::Line(s)) if s == "the harness reported no implementations for flow dsp.x")
        );
    }

    #[test]
    fn strict_ftz_needs_the_extra_setting() {
        let report = AgainstReport { environment_hint: true, ftz: true, ..Default::default() };
        assert!(report.render_text().ends_with("(spec §15.5). A strict-ftz target also needs FTZ/DAZ on.\n"));
    }
}
