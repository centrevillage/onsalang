//! `onsa test` (spec §11.8, §18.1, §18.2; T3-8, W2-10): which tests run,
//! running them in the interpreter, and their results as the text of
//! `spec/tools.md` §4 and the JSON document of §18.1.
//!
//! A test is a function of Core with a [`onsa_core::TestMark`]: its module
//! path and name identify it (S-55, R-68). The order of the steps (§18.2,
//! S-242): the checks and the E0200 that do not depend on the target come
//! first, on the whole package (the caller has lowered it), then `--filter`
//! is matched on tests and requested exports, then both are narrowed to
//! the module of a file passed inside the package (§15.1, S-286, S-311),
//! then E0200 from the entries that will run (§15.2, S-308), then execution.

use onsa_core::{FnId, Module, TestMark, TyKind};
use onsa_diag::{Diagnostic, SourceMap, Span};
use onsa_sema::clock::ClockStage;
use onsa_sema::flow::Choosing;
use serde::Serialize;

use crate::backends::{self, Comparison, Difference};
use crate::build::CcError;
use crate::{InternalError, debug_contract, fill_found, guard_on_stack, reduce};

pub mod against;
mod flows;
pub use flows::FlowOutcome;
mod inputs;

/// The default point of an exported flow, shared with the conformance tests.
pub fn default_params(interp: &onsa_interp::Interp, flow: &onsa_core::FlowMeta) -> onsa_interp::Value {
    inputs::params_at(interp, flow, inputs::Point::Default, &mut onsa_interp::random::Rng(0))
}

/// Options of `onsa test`.
#[derive(Debug, Default, Clone)]
pub struct TestOptions {
    /// Match this text in test full names (§11.8) and requested flow paths.
    pub filter: Option<String>,
    /// Mixed into each test's random seed (§11.8).
    pub seed: u64,
    /// Select only entries of this module (`dsp.voice`), not of the modules
    /// below it: that of the file passed inside a package (§18.2, S-286).
    pub module: Option<String>,
    /// The selected target's floating-point environment, strict by default (§18.2).
    pub fp: onsa_interp::FpMode,
    pub backends: Option<backends::Backends>,
    #[cfg(test)]
    pub(crate) edit_wasm: Option<fn(&mut String)>,
    /// Include exported flows (lower with [`crate::Purpose::TestFlows`]).
    pub flows: bool,
    #[cfg(test)]
    pub(crate) edit_split: Option<fn(&onsa_interp::Value, &mut onsa_interp::Value)>,
    #[cfg(test)]
    pub(crate) edit_c: Option<fn(&std::path::Path, bool, &mut String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TestStatus {
    Ok,
    Failed,
}

impl TestStatus {
    fn as_str(&self) -> &'static str {
        match self {
            Self::Ok => "ok",
            Self::Failed => "failed",
        }
    }
}

/// Outcome of one `test` block.
#[derive(Debug, Clone)]
pub struct TestOutcome {
    /// The module path (`dsp.voice`).
    pub module: String,
    /// The value of the name.
    pub name: String,
    /// What a failed test reports; `None` for one that passed.
    pub failure: Option<TestFailure>,
}

/// How a test failed (§18.1, S-233).
#[derive(Debug, Clone)]
pub struct TestFailure {
    /// `assert <source of the expression>` for an `assert`, the message of
    /// the panic otherwise.
    pub message: String,
    /// The position of the expression that panicked (the whole statement for
    /// an `assert`).
    pub span: Span,
    /// The positions of the calls from the panic back to the body of the
    /// test, innermost first; empty when `span` is in the body of the test.
    pub calls: Vec<Span>,
    /// A failed `assert` or another panic (X9-36): the `kind` of `--json`
    /// (§18.1, S-554); the text output does not show it.
    pub origin: onsa_core::PanicOrigin,
    /// The `left` and the `right` of a failed `assert` that shows them
    /// (§18.1, S-1261).
    pub shown: Option<[String; 2]>,
    /// The value under test when a property failed (§18.1).
    pub input: Option<String>,
    pub backend: Option<Difference>,
    /// The part whose work of `init` or `param` panicked, when that runs
    /// whatever a branch around it chooses ([`free_part`]): a note of the
    /// text, of no field of the JSON (§11.5, S-1570).
    pub note: Option<onsa_core::FreeStage>,
}

impl TestFailure {
    /// The lines of the values in the text, indented as the lines of the
    /// message after its first (`spec/tools.md` §4 does not fix their form):
    /// `left`, `right` and `input`, the names of the JSON.
    pub fn value_lines(&self) -> Vec<String> {
        let mut lines = Vec::new();
        let input = self.input.iter().map(|x| format!("input: {x}"));
        for v in self.shown.iter().flat_map(onsa_interp::value_lines).chain(input) {
            lines.extend(message_lines(&v).map(continued));
        }
        lines
    }
}

impl TestOutcome {
    /// The full name text (§11.8): `dsp.voice "decays"`.
    pub fn full_name(&self) -> String {
        onsa_core::TestMark { module: self.module.clone(), name: self.name.clone() }.full_name()
    }

    /// `failed` when it has a failure (§18.1: only a failed record has one).
    pub fn status(&self) -> TestStatus {
        if self.failure.is_some() { TestStatus::Failed } else { TestStatus::Ok }
    }

    /// The message of a failed test.
    pub fn message(&self) -> Option<&str> {
        self.failure.as_ref().map(|f| f.message.as_str())
    }
}

/// The outcomes of the tests that ran, ordered by module, then name, as
/// strings by code points (§18.1, S-233).
#[derive(Debug, Clone, Default)]
pub struct TestReport {
    pub tests: Vec<TestOutcome>,
    /// Emit `flows` even for an empty selection or a diagnostic (§18.1).
    pub flows_requested: bool,
    pub flows: Vec<FlowOutcome>,
    pub compared: Option<usize>,
    pub stats: std::collections::BTreeMap<String, backends::wire::Stats>,
    pub wasm_stats: std::collections::BTreeMap<String, backends::wire::Stats>,
}

impl TestReport {
    // S-1450 (5): count tests and checked flows together, excluding skips.
    pub fn failed(&self) -> usize {
        self.tests.iter().filter(|t| t.status() == TestStatus::Failed).count()
            + self.flows.iter().filter(|f| f.failure.is_some()).count()
    }

    pub fn passed(&self) -> usize {
        self.tests.len() + self.flows.iter().filter(|f| f.reason.is_none()).count() - self.failed()
    }

    /// The text (`spec/tools.md` §4): a line for each test, `test <full
    /// name text> ok` or `test <full name text> failed at <file>:<line>:
    /// <message>`, then a summary. The file and the line are those of the
    /// innermost position out of std of the `span` and the `calls` of the
    /// JSON record (`onsa_interp::shown_at`, S-893). A message of several
    /// lines (an `assert` of an expression written on several lines, S-284)
    /// puts its first line on the line of the test and each of the others on
    /// a line of its own, indented, so that every line that starts with
    /// `test` is the line of a test.
    pub fn render_text(&self, sources: &SourceMap) -> String {
        let mut out = String::new();
        let mut result = |name: String, failure: Option<&TestFailure>, reason: Option<&str>| match failure {
            None => match reason {
                Some(reason) => out.push_str(&format!("{name} skipped: {reason}\n")),
                None => out.push_str(&format!("{name} ok\n")),
            },
            Some(f) => {
                let at = onsa_interp::shown_at(f.span, f.calls.iter().copied());
                let file = sources.file(at.file);
                let line = file.line_col(at.start).line;
                let mut lines = message_lines(&f.message);
                let first = lines.next().unwrap_or_default();
                out.push_str(&format!("{name} failed at {}:{line}: {first}\n", file.name()));
                let note = f.note.map(|x| continued(note_line(sources, x)));
                for rest in lines.map(continued).chain(f.value_lines()).chain(note) {
                    out.push_str(&format!("{rest}\n"));
                }
            }
        };
        for t in &self.tests {
            result(format!("test {}", t.full_name()), t.failure.as_ref(), None);
        }
        // S-1450 (6): report flows by path after the tests, including skips.
        for f in &self.flows {
            result(format!("flow {}.{}", f.module, f.name), f.failure.as_ref(), f.reason.as_deref());
        }
        let c = self.stats.iter().map(|entry| ("the normal build", entry));
        let wasm = self.wasm_stats.iter().map(|entry| ("WASM", entry));
        for (build, (flow, stats)) in c.chain(wasm) {
            out.push_str(&format!("compared {flow} with {build}: "));
            if stats.max_error == 0. {
                out.push_str("no difference");
            } else {
                out.push_str(&format!("max error {:e}", stats.max_error));
                if let Some(db) = stats.db() {
                    out.push_str(&format!(", {db:.1} dB"));
                }
            }
            if stats.other {
                out.push_str("; other values differ");
            }
            out.push('\n');
        }
        out.push_str(&format!("{} passed, {} failed", self.passed(), self.failed()));
        if let Some(k) = self.compared {
            out.push_str(&format!(", {k} compared"));
        }
        out.push('\n');
        out
    }

    /// The JSON document of `onsa test --json` (§18.1, S-233): the object of
    /// `check --json` with `diagnostics`, and the `tests` array of this
    /// report (empty when no test ran: the run stopped at a diagnostic).
    pub fn render_json<'a>(&'a self, sources: &SourceMap, diagnostics: &[Diagnostic]) -> String {
        #[derive(Serialize)]
        struct Document<'a> {
            tests: Vec<Record<'a>>,
            #[serde(skip_serializing_if = "Option::is_none")]
            flows: Option<Vec<Record<'a>>>,
        }
        #[derive(Serialize)]
        struct Record<'a> {
            module: &'a str,
            name: &'a str,
            status: &'static str,
            #[serde(skip_serializing_if = "Option::is_none")]
            failure: Option<Failure<'a>>,
            #[serde(skip_serializing_if = "Option::is_none")]
            reason: Option<&'a str>,
        }
        #[derive(Serialize)]
        struct Failure<'a> {
            kind: &'static str,
            #[serde(flatten)]
            backend: Option<&'a Difference>,
            message: &'a str,
            span: onsa_diag::JsonSpan<'a>,
            calls: Vec<Call<'a>>,
            #[serde(skip_serializing_if = "Option::is_none")]
            left: Option<&'a str>,
            #[serde(skip_serializing_if = "Option::is_none")]
            right: Option<&'a str>,
            #[serde(skip_serializing_if = "Option::is_none")]
            input: Option<&'a str>,
        }
        #[derive(Serialize)]
        struct Call<'a> {
            span: onsa_diag::JsonSpan<'a>,
        }
        let failure = |f: &'a TestFailure| Failure {
            kind: if f.backend.is_some() { "backend" } else { f.origin.kind() },
            backend: f.backend.as_ref(),
            message: &f.message,
            span: onsa_diag::json_span(sources, f.span),
            calls: f.calls.iter().map(|&s| Call { span: onsa_diag::json_span(sources, s) }).collect(),
            left: f.shown.as_ref().map(|[l, _]| l.as_str()),
            right: f.shown.as_ref().map(|[_, r]| r.as_str()),
            input: f.input.as_deref(),
        };
        let tests = self
            .tests
            .iter()
            .map(|t| Record {
                module: &t.module,
                name: &t.name,
                status: t.status().as_str(),
                failure: t.failure.as_ref().map(failure),
                reason: None,
            })
            .collect();
        let flows = self.flows_requested.then(|| {
            self.flows
                .iter()
                .map(|f| Record {
                    module: &f.module,
                    name: &f.name,
                    status: f.status(),
                    failure: f.failure.as_ref().map(failure),
                    reason: f.reason.as_deref(),
                })
                .collect()
        });
        onsa_diag::to_json_document(sources, diagnostics, &Document { tests, flows })
    }
}

/// The indentation of the lines of a message after its first in the text
/// (`spec/tools.md` §4 does not fix its width).
const CONTINUATION: &str = "    ";

/// `line` as a line after the first of a failure in the text.
fn continued(line: String) -> String {
    format!("{CONTINUATION}{line}")
}

/// The lines of `message`, split at the line breaks of spec §2.5 (LF, and CR
/// LF as one), each with the characters that may not be written there (a CR
/// that no LF follows among them) as escapes `\u{…}` (`spec/tools.md` §4,
/// S-299), in lower case and with no leading zero, as in `a\u{1b}[31m`.
fn message_lines(message: &str) -> impl Iterator<Item = String> {
    let last = message.split('\n').count() - 1;
    message.split('\n').enumerate().map(move |(i, l)| {
        let l = if i < last { l.strip_suffix('\r').unwrap_or(l) } else { l };
        l.chars().fold(String::new(), |mut s, c| {
            if c != '\t' && onsa_syntax::lexer::unwritable(c) {
                s.push_str(&format!("\\u{{{:x}}}", c as u32));
            } else {
                s.push(c);
            }
            s
        })
    })
}

/// What `onsa test` did with a lowered module.
#[derive(Debug, Clone)]
pub enum TestRun {
    /// The selected tests ran. An empty selection succeeds (S-286).
    Ran(TestReport),
    /// `--filter` matched no test or requested flow: a usage error, exit code 2 (§18.2).
    NoMatch,
    /// Cannot prepare or start the comparison (exit 2).
    EnvironmentError(String),
    /// The selected entries reach forms an enabled backend cannot run.
    /// E0200 for each (spec §15.2, §18.1, S-224, S-242), and no test ran.
    Unsupported(Vec<Diagnostic>),
}

/// Run the tests of the lowered module that `opts` selects (T3-8). `assert`
/// failures and panics (spec §9.2) fail the test and name the position; a
/// failure of the interpreter itself is an internal error (S-67, R-137).
///
/// Selection precedes the interpreter and backend checks (§15.2). The
/// interpreter runs on the stack of a command (R-05).
pub fn run_tests(
    sources: &SourceMap,
    module: &onsa_core::Module,
    opts: &TestOptions,
) -> Result<TestRun, InternalError> {
    guard_on_stack(|| {
        let Some(selected) = select(module, opts) else {
            return Ok(TestRun::NoMatch);
        };
        let roots = selected.roots(module);
        let mut diagnostics: Vec<_> =
            onsa_interp::unsupported(module, &roots).iter().map(onsa_interp::Unsupported::diagnostic).collect();
        let flows = if opts.backends.is_some() { backends::flows(module, &roots) } else { vec![] };
        if !flows.is_empty() && opts.backends != Some(backends::Backends::Wasm) {
            diagnostics.extend(onsa_backend_c::test_unit::unsupported(module, &flows));
        }
        let wasm = backends::wasm::prepare(sources, module, opts, &flows, &mut diagnostics);
        if diagnostics.is_empty() {
            let cmp = match Comparison::build(sources, module, opts, &flows, wasm) {
                Ok(cmp) => cmp,
                Err(CcError::Environment(msg)) => return Ok(TestRun::EnvironmentError(msg)),
                Err(CcError::Rejected(e)) => return Err(e),
            };
            return Ok(run_selected(module, &selected, opts, cmp));
        }
        // A use that several tests, or several instances of a generic
        // function, reach is one E0200: the same position, code and message
        // are reported once (§18.1, S-309).
        let mut diagnostics = reduce::exact(diagnostics);
        fill_found(sources, &mut diagnostics);
        debug_contract(sources, &diagnostics, None);
        Ok(TestRun::Unsupported(diagnostics))
    })?
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Skip<'m> {
    Init(&'m str),
    Sample(&'m str),
}

struct SelectedFlow<'m> {
    index: usize,
    path: &'m str,
    skip: Vec<Skip<'m>>,
}

impl<'m> SelectedFlow<'m> {
    fn new(m: &'m Module, index: usize) -> Self {
        use onsa_sema::ClockStage;
        let flow = &m.flows[index];
        // Core lists the signal types in the order of the sample inputs (§18.2).
        let mut signals = flow.sig_inputs.iter();
        let skip = flow
            .inputs
            .iter()
            .filter_map(|(_, name, stage)| {
                let (_, ty) = match *stage {
                    ClockStage::Init => return Some(Skip::Init(name)),
                    ClockStage::SAMPLE => signals.next().expect("type of a sample input"),
                    _ => return None,
                };
                let elem = match *m.tys.kind(*ty) {
                    TyKind::Array(elem, _) => elem,
                    _ => *ty,
                };
                (!m.tys.is_float(elem)).then_some(Skip::Sample(name))
            })
            .collect();
        Self { index, path: &flow.name, skip }
    }

    fn key(&self) -> (&'m str, &'m str) {
        self.path.rsplit_once('.').unwrap()
    }
}

struct Selection<'m> {
    tests: Vec<(FnId, &'m TestMark)>,
    flows: Vec<SelectedFlow<'m>>,
}

impl Selection<'_> {
    fn roots(&self, m: &Module) -> Vec<FnId> {
        let checked = self.flows.iter().filter(|f| f.skip.is_empty());
        self.tests.iter().map(|&(id, _)| id).chain(checked.flat_map(|f| m.flows[f.index].fns.test_entries())).collect()
    }
}

/// Match the whole package, including skipped exports, before narrowing
/// to a file. Only a nonempty filter can miss (§18.2, S-286, S-308).
fn select<'m>(module: &'m Module, opts: &TestOptions) -> Option<Selection<'m>> {
    let filter = opts.filter.as_deref().filter(|s| !s.is_empty());
    let mut tests: Vec<_> = module
        .fns
        .iter()
        .enumerate()
        .filter_map(|(i, f)| Some((FnId(i as u32), f.test.as_ref()?)))
        .filter(|(_, mark)| filter.is_none_or(|text| mark.full_name().contains(text)))
        .collect();
    let mut flows = Vec::new();
    if opts.flows {
        for &(_, i) in &module.exports.flows {
            if filter.is_none_or(|text| module.flows[i].name.contains(text)) {
                flows.push(SelectedFlow::new(module, i));
            }
        }
    }
    if filter.is_some() && tests.is_empty() && flows.is_empty() {
        return None;
    }
    if let Some(m) = &opts.module {
        tests.retain(|(_, mark)| &mark.module == m);
        flows.retain(|f| f.key().0 == m);
    }
    tests.sort_by(|a, b| (&a.1.module, &a.1.name).cmp(&(&b.1.module, &b.1.name)));
    flows.sort_by_key(SelectedFlow::key);
    Some(Selection { tests, flows })
}

/// FNV-1a over the full name followed by the eight bytes of `--seed` (S-245).
fn random_seed(name: &str, seed: u64) -> u64 {
    crate::fnv1a(name.bytes().chain(seed.to_le_bytes()))
}

fn run_selected(module: &onsa_core::Module, selected: &Selection, opts: &TestOptions, cmp: Comparison) -> TestRun {
    let cmp = std::cell::RefCell::new(cmp);
    let observe = |r: onsa_interp::Rendered| cmp.borrow_mut().observe(module, r);
    let mut interp = onsa_interp::Interp::with_fp(module, opts.fp);
    if opts.backends.is_some() {
        interp.on_render(&observe);
    }
    let mut report = TestReport { flows_requested: opts.flows, ..Default::default() };
    for &(id, mark) in &selected.tests {
        interp.set_seed(random_seed(&mark.full_name(), opts.seed));
        let made = interp.bufs();
        let failure = match interp.call(id, Vec::new()) {
            Ok(_) => {
                no_buf_left(module.fn_(id).span, mark, interp.bufs() - made);
                None
            }
            Err(onsa_interp::Failure::Panic(p)) => match cmp.borrow_mut().failure.take().transpose() {
                Ok(backend) => Some(failure_of(module, id, p, backend)),
                Err(msg) => return TestRun::EnvironmentError(msg),
            },
            Err(onsa_interp::Failure::Upstream(at)) => {
                onsa_diag::internal::bug(Some(at), "failed constant reached a test")
            }
            // `run_tests` found every one before the tests ran.
            Err(onsa_interp::Failure::Unsupported(u)) => onsa_diag::internal::bug(
                Some(u.span),
                format!("the interpreter reached `{}`, which the check before the tests did not find", u.std_fn),
            ),
        };
        report.tests.push(TestOutcome { module: mark.module.clone(), name: mark.name.clone(), failure });
    }
    let mut cmp = cmp.into_inner();
    if !selected.flows.is_empty() {
        report.flows = match flows::run(module, &selected.flows, opts, &mut cmp) {
            Ok(flows) => flows,
            Err(msg) => return TestRun::EnvironmentError(msg),
        };
    }
    report.compared = opts.backends.is_some().then_some(cmp.compared);
    report.stats = cmp.stats;
    report.wasm_stats = cmp.wasm_stats;
    TestRun::Ran(report)
}

/// A test that passed leaves no `Buf` it made not dropped (`Interp::bufs`,
/// W8-04): `left` made and not dropped (or dropped and not made) is an
/// internal error, a value the lowering leaks (or drops twice). A test that
/// panicked is not counted, as a panic drops nothing; nor is the
/// initializer of a `const`, which the interpreter does not count.
fn no_buf_left(at: Span, test: &onsa_core::TestMark, left: i64) {
    if left != 0 {
        let name = test.full_name();
        onsa_diag::internal::bug(Some(at), format!("the test `{name}` left {left} `Buf`s not dropped"));
    }
}

/// The failure of the test `test` from the panic `p`. Its message is the
/// panic's as it is: an `assert` lowers to the panic with the message §11.8
/// gives it (`assert <source>`, `onsa_core` lowering, R-183).
fn failure_of(
    module: &onsa_core::Module,
    test: onsa_core::FnId,
    p: onsa_interp::Panic,
    backend: Option<Difference>,
) -> TestFailure {
    let note = backend.is_none().then(|| free_part(module, &p)).flatten();
    let mut calls = source_calls(module, test, &p.calls);
    // S-1445: the call of render itself is the primary location.
    let span = if backend.is_some() { calls.remove(0) } else { p.span };
    TestFailure {
        message: p.message,
        span,
        backend,
        calls,
        origin: p.origin,
        shown: p.shown.map(|v| *v),
        input: p.input,
        note,
    }
}

/// The part of [`onsa_core::FlowMeta::free`] whose work the panic `p` is in
/// (§11.5, S-1570): of the positions of `p`, innermost first, each in the
/// function of the call after it, the first in the `init` or the `ctl` of a
/// flow that is in the call of such a part at that stage, the innermost part.
fn free_part(module: &onsa_core::Module, p: &onsa_interp::Panic) -> Option<onsa_core::FreeStage> {
    let at = std::iter::once(p.span).chain(p.calls.iter().map(|c| c.span));
    at.zip(p.calls.iter().map(|c| c.callee)).find_map(|(pos, f)| {
        let f = f?;
        let flow = module.flows.iter().find(|m| m.fns.init == f || m.fns.ctl == f)?;
        let stage = if flow.fns.init == f { ClockStage::Init } else { ClockStage::Param };
        let within =
            |x: &&onsa_core::FreeStage| x.stage == stage && x.call.file == pos.file && x.call.contains(pos.start);
        flow.free.iter().filter(within).min_by_key(|x| x.call.len()).copied()
    })
}

/// The line of the note of [`TestFailure::note`] (`spec/tools.md` §4).
fn note_line(sources: &SourceMap, x: onsa_core::FreeStage) -> String {
    let file = sources.file(x.call.file);
    let line = file.line_col(x.call.start).line;
    // An expression of several lines on one: its runs of white space folded to one space.
    let text = |s: Span| s.text_in(sources.file(s.file).text()).split_whitespace().collect::<Vec<_>>().join(" ");
    let head = text(x.head);
    let stage = x.stage.shown(x.call);
    let branch = match x.kind {
        Choosing::If => format!("`if {head}`"),
        Choosing::Match => format!("`match {head}`"),
        Choosing::Guard(g) => format!("the guard `{}` of `match {head}`", text(g)),
    };
    format!(
        "note: the `{stage}` stage of the part at {}:{line}, with the arguments it reads there, runs whatever {branch} and the branches inside it choose, which is not decided by `{stage}` (§11.5)",
        file.name()
    )
}

/// The positions of the calls of `calls` (innermost first, the outermost
/// made by the function `test`) that are calls of the source (§18.1, S-233).
/// A call one generated function of a flow makes to another of the same flow
/// (`render` to `process`, `process` to `tick`) is not written in the source;
/// it is left out, so that the list names no generated function and has the
/// positions of the source only (the flow's call in the test, a `~` call in a
/// flow). The generated functions are those of `module.flows`.
// A call position is the span of the whole call expression (from the
// receiver of a method), as Core holds it (S-283).
fn source_calls(module: &onsa_core::Module, test: onsa_core::FnId, calls: &[onsa_interp::CallSite]) -> Vec<Span> {
    calls
        .iter()
        .enumerate()
        .filter(|&(i, c)| {
            // An expanded call (`callee` none) is of no flow (E0806).
            let flow = |f: Option<onsa_core::FnId>| f.and_then(|f| module.flow_of(f));
            let caller = calls.get(i + 1).map_or(Some(test), |outer| outer.callee);
            !matches!((flow(caller), flow(c.callee)), (Some(a), Some(b)) if a == b)
        })
        .map(|(_, c)| c.span)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::random_seed;
    use onsa_core::TestMark;

    use super::{Skip, TestOptions, TestRun, run_tests, select};
    use crate::{
        Loaded, ManifestForm, ManifestSource, PackageInput, Purpose, SourceFile, analyze_loaded, lower_evaluated,
    };
    use onsa_core::{FloatKind, Module, prim::MathFn};

    fn analyze(files: &[(&str, &str)]) -> (onsa_diag::SourceMap, crate::Analyzed) {
        let mut loaded = Loaded::from_input(PackageInput {
            manifest: Some(ManifestSource {
                path: "onsa.toml".into(),
                text: "[package]\nname = \"probe\"\nedition = \"2026\"\n".into(),
                form: ManifestForm::File,
            }),
            files: files.iter().map(|&(path, text)| SourceFile { path: path.into(), text: text.into() }).collect(),
            ..Default::default()
        })
        .unwrap();
        let a = analyze_loaded(&mut loaded).unwrap();
        assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
        (loaded.sources, a)
    }

    pub(super) fn lower(files: &[(&str, &str)]) -> (onsa_diag::SourceMap, Module) {
        let (sources, a) = analyze(files);
        let m = lower_evaluated(&a, Purpose::TestFlows).unwrap_or_else(|e| panic!("{}", e.render(&sources)));
        (sources, m)
    }

    // §18.2, S-1125. Sort by module then name, even when sorting the path would put dsp.sub first.
    #[test]
    fn exported_flows_and_skip_reasons() {
        let (_, m) = lower(&[
            (
                "dsp.onsa",
                r#"pub flow hidden() -> F32 at sample { 0.0 }
@export pub fn plain() -> U32 { 1 }
@export pub flow voice(x: [F32; 2] at sample) -> [F32; 2] at sample { x }
@export pub flow timed(@host(tempo) bpm: F64 at param) -> F64 at sample { bpm }
@export pub flow silent() -> U32 at sample { 0 }
@export pub flow events(m: U32 at event) -> U32 at event { Some(m) }
@export pub flow config(gain: F32 at init) -> F32 at sample { gain }
@export pub flow bits(x: F32 at sample, word: U32 at sample) -> U32 at sample { word }"#,
            ),
            ("dsp/sub.onsa", "@export pub flow bus(pair: [I32; 2] at sample) -> I32 at sample { pair[0] }"),
        ]);
        let opts = TestOptions { flows: true, ..Default::default() };
        let s = select(&m, &opts).unwrap();
        assert_eq!(
            s.flows.iter().map(|f| (f.path, f.skip.as_slice())).collect::<Vec<_>>(),
            [
                ("dsp.bits", &[Skip::Sample("word")][..]),
                ("dsp.config", &[Skip::Init("gain")]),
                ("dsp.events", &[]),
                ("dsp.silent", &[]),
                ("dsp.timed", &[]),
                ("dsp.voice", &[]),
                ("dsp.sub.bus", &[Skip::Sample("pair")]),
            ]
        );
    }

    // §18.2, S-308. Match across the package before restricting to the file.
    #[test]
    fn filter_tests_and_flows_together() {
        let (_, m) = lower(&[
            ("dsp.onsa", "@export pub flow voice() -> F32 at sample { 1.0 }\ntest \"plays\" { assert true }"),
            ("dsp/sub.onsa", "@export pub flow other() -> F32 at sample { 0.0 }"),
        ]);
        for (filter, file, expected) in [
            ("plays", None, Some((1, 0))),
            ("dsp.voice", None, Some((0, 1))),
            ("dsp", None, Some((1, 2))),
            ("Voice", None, None),
            ("", Some("dsp"), Some((1, 1))),
            ("dsp", Some("dsp.sub"), Some((0, 1))),
            ("other", Some("dsp"), Some((0, 0))),
            ("plays", Some("dsp.sub"), Some((0, 0))),
        ] {
            let opts = TestOptions {
                flows: true,
                filter: Some(filter.into()),
                module: file.map(String::from),
                ..Default::default()
            };
            assert_eq!(select(&m, &opts).map(|s| (s.tests.len(), s.flows.len())), expected, "{filter} {file:?}");
        }
        assert!(select(&m, &TestOptions { filter: Some("voice".into()), ..Default::default() }).is_none());
    }

    #[test]
    fn soft_for_tests_and_exports() {
        let (_, a) = analyze(&[(
            "dsp.onsa",
            r#"use std.math.{sin, cos}
@export pub flow voice(x: F32 at sample) -> F32 at sample { sin(x) }
pub flow hidden(x: F64 at sample) -> F64 at sample { sin(x) }
test "cos" {
  let x: F32 = 1.0
  let _ = cos(x)
}"#,
        )]);
        for (purpose, flows) in [(Purpose::Test, false), (Purpose::TestFlows, true)] {
            let m = lower_evaluated(&a, purpose).unwrap();
            assert!(m.soft.keys().any(|(f, _)| *f == MathFn::Cos));
            assert_eq!(m.soft.contains_key(&(MathFn::Sin, FloatKind::F32)), flows);
            assert!(!m.soft.contains_key(&(MathFn::Sin, FloatKind::F64)));
        }
    }

    #[test]
    fn only_checked_flows_reach_e0200() {
        use onsa_core::{Expr, ExprKind, ItemGraph, Types, prim::Prim};
        let (sources, mut m) = lower(&[(
            "dsp.onsa",
            r#"rt fn first(x: U32) -> U32 { x }
rt fn second(x: U32) -> U32 { x }
@export pub flow bad(x: U32 at event) -> U32 at event { Some(first(x)) }
@export pub flow skip(n: U32 at init) -> U32 at sample { second(n) }
test "good" { assert true }"#,
        )]);
        // Put a missing primitive in a written callee of each flow (§15.2).
        let mut inject = |name| {
            let f = m.fns.iter_mut().find(|f| f.name == name).unwrap();
            let expr = Expr::new(Types::UNIT, f.span, ExprKind::Prim { prim: Prim::BytesDefault, args: vec![] });
            f.body.as_mut().unwrap().value = Some(Box::new(expr));
            f.span
        };
        let at = inject("dsp.first");
        inject("dsp.second");
        m.graph = ItemGraph::of(&m);
        for flow in &m.flows {
            assert_eq!(onsa_interp::unsupported(&m, &[flow.fns.render.unwrap()]).len(), 1);
        }
        let run = |filter: &str, compare: bool| {
            let opts = TestOptions {
                flows: true,
                filter: Some(filter.into()),
                backends: compare.then_some(super::backends::Backends::All),
                edit_c: Some(|_, _, _| panic!("unexpected C build")),
                ..Default::default()
            };
            run_tests(&sources, &m, &opts).unwrap()
        };
        let TestRun::Unsupported(ds) = run("", false) else { panic!() };
        assert_eq!(ds.len(), 1);
        assert_eq!(ds[0].code, onsa_diag::Code::E0200);
        assert_eq!(ds[0].span, at);
        let TestRun::Unsupported(ds) = run("bad", true) else { panic!() };
        assert_eq!(ds.len(), 2); // Interpreter and C.
        assert!(ds.iter().all(|d| d.code == onsa_diag::Code::E0200 && d.span == at));
        assert!(matches!(run("missing", false), TestRun::NoMatch));
        let TestRun::Ran(r) = run("skip", true) else { panic!() };
        assert!(r.tests.is_empty());
        let TestRun::Ran(r) = run("good", true) else { panic!() };
        assert_eq!(r.tests.len(), 1);
    }

    #[test]
    fn comparison_includes_rendered_and_checked_flows_once() {
        let (_, m) = lower(&[(
            "dsp.onsa",
            r#"@export pub flow z(x: F32 at sample) -> F32 at sample { x }
@export pub flow a(x: F32 at sample) -> F32 at sample { x }
@export pub flow bits(n: U32 at sample) -> U32 at sample { n }
test "renders" {
  let _ = bits.render([1], 48000.0)
  let _ = a.render([1.0], 48000.0)
}"#,
        )]);
        let s = select(&m, &TestOptions { flows: true, ..Default::default() }).unwrap();
        assert_eq!(super::backends::flows(&m, &s.roots(&m)), [0, 1, 2]);
    }

    /// The seed is made of `--seed`, the module path and the name (S-245). The spec promises no difference of the values
    /// (§11.8), so this asks it of the seed and not of a run.
    #[test]
    fn the_random_seed_takes_the_option_the_module_and_the_name() {
        let seed = |module: &str, name: &str, option| {
            let mark = TestMark { module: module.to_string(), name: name.to_string() };
            random_seed(&mark.full_name(), option)
        };
        let base = seed("m", "a", 0);
        assert_ne!(seed("m", "a", 1), base);
        assert_ne!(seed("n", "a", 0), base);
        assert_ne!(seed("m", "b", 0), base);
    }

    /// S-1570: a panic in the work of `init` or `param` of a part that runs whatever a branch around it chooses (§11.5)
    /// has a note under its line, of the innermost such part, its stage and the outermost branch that stage does not
    /// decide; a panic of another stage, of a part in no branch, or under a branch the stage
    /// decides has none.
    #[test]
    fn a_panic_of_a_part_that_runs_whatever_is_chosen_has_a_note() {
        let src = r#"flow add(x: I32 at sample, g: I32 at param) -> I32 at sample {
  x + 1000 / (g - 7)
}
flow ini(x: I32 at sample, k: I32 at init) -> I32 at sample {
  x + 1000 / (k - 7)
}
flow smp(x: I32 at sample, g: I32 at param) -> I32 at sample {
  1000 / (x - 7) + g
}
pub flow arg(x: I32 at sample, d: I32 at param) -> I32 at sample {
  if x > 1 { if d != 0 { add~(x, 100 / d) } else { x } } else { x }
}
pub flow inner(x: I32 at sample, d: I32 at param) -> I32 at sample {
  if x > 1 { add~(x, d) } else { x }
}
pub flow arm(x: I32 at sample, n: I32 at init) -> I32 at sample {
  match x > 1 { true => ini~(x, n), false => x }
}
pub flow by_param(x: I32 at sample, d: I32 at param, n: I32 at init) -> I32 at sample {
  if d > 0 { ini~(x, n) } else { x }
}
pub flow in_par(x: I32 at sample, d: I32 at param) -> I32 at sample {
  let v = par i in 0..<2 { if x > 1 { add~(x, d) } else { x } }
  v[0] + v[1]
}
pub flow nested(x: I32 at sample, d: I32 at param, n: I32 at init) -> I32 at sample {
  if x > 1 { add~(
    ini~(x, n), d) } else { x }
}
pub flow param_param(x: I32 at sample, d: I32 at param) -> I32 at sample {
  if d > 0 { add~(x, d) } else { x }
}
pub flow chosen(x: I32 at sample, d: I32 at param) -> I32 at sample {
  if x > 1 { smp~(x, d) } else { x }
}
pub flow outside(x: I32 at sample, d: I32 at param) -> I32 at sample {
  add~(x, d)
}
pub flow plain(x: I32 at sample, d: I32 at param) -> I32 at sample {
  (if x > 1 { add~(x, d) } else { x }) + 1000 / (d - 8)
}
pub flow guard(x: I32 at sample, d: I32 at param) -> I32 at sample {
  match d { 0 => x, _ if x > 0 => add~(x, d), _ => x }
}
pub flow multiline(x: I32 at sample, d: I32 at param) -> I32 at sample {
  if x > 1 &&
    x < 100 { add~(x, d) } else { x }
}
test "arg" { assert arg.render(arg.Params { d: 0 }, [1], 8.0).out[0] == 1 }
test "inner" { assert inner.render(inner.Params { d: 7 }, [1], 8.0).out[0] == 1 }
test "arm" { assert arm.render(arm.Config { n: 7 }, [1], 8.0).out[0] == 1 }
test "by_param" { assert by_param.render(by_param.Config { n: 7 }, by_param.Params { d: 0 }, [1], 8.0).out[0] == 1 }
test "in_par" { assert in_par.render(in_par.Params { d: 7 }, [1], 8.0).out[0] == 2 }
test "nested" { assert nested.render(nested.Config { n: 7 }, nested.Params { d: 1 }, [1], 8.0).out[0] == 1 }
test "param_param" { assert param_param.render(param_param.Params { d: 7 }, [1], 8.0).out[0] == 1 }
test "chosen" { assert chosen.render(chosen.Params { d: 1 }, [7], 8.0).out[0] == 1 }
test "outside" { assert outside.render(outside.Params { d: 7 }, [1], 8.0).out[0] == 1 }
test "plain" { assert plain.render(plain.Params { d: 8 }, [1], 8.0).out[0] == 1 }
test "guard" { assert guard.render(guard.Params { d: 7 }, [1], 8.0).out[0] == 1 }
test "multiline" { assert multiline.render(multiline.Params { d: 7 }, [1], 8.0).out[0] == 1 }
"#;
        let (sources, m) = lower(&[("dsp.onsa", src)]);
        let TestRun::Ran(r) = run_tests(&sources, &m, &TestOptions::default()).unwrap() else { panic!() };
        let text = r.render_text(&sources);
        let line = |t: &str| src.lines().position(|l| l.contains(t)).unwrap() + 1;
        let note = |stage: &str, part: &str, branch: &str| {
            format!(
                "note: the `{stage}` stage of the part at dsp.onsa:{}, with the arguments it reads there, runs whatever {branch} and the branches inside it choose, which is not decided by `{stage}` (§11.5)",
                line(part)
            )
        };
        let want = [
            ("arg", Some(note("param", "add~(x, 100 / d)", "`if x > 1`"))),
            ("inner", Some(note("param", "add~(x, d) } else", "`if x > 1`"))),
            ("arm", Some(note("init", "ini~(x, n), false", "`match x > 1`"))),
            ("by_param", Some(note("init", "if d > 0 { ini~", "`if d > 0`"))),
            ("in_par", Some(note("param", "par i in", "`if x > 1`"))),
            ("nested", Some(note("init", "    ini~(x, n), d)", "`if x > 1`"))),
            ("param_param", None),
            ("chosen", None),
            ("outside", None),
            // A panic of the plain expression beside a part in a branch, not of the part (`free_part`'s `contains`).
            ("plain", None),
            ("guard", Some(note("param", "_ if x > 0 => add~", "the guard `x > 0` of `match d`"))),
            ("multiline", Some(note("param", "x < 100 { add~", "`if x > 1 && x < 100`"))),
        ];
        assert_eq!(r.failed(), want.len(), "{text}");
        for (name, note) in want {
            let head = format!("test dsp \"{name}\" failed at ");
            let at = text.find(&head).unwrap_or_else(|| panic!("{name}: {text}"));
            let mut lines = text[at..].lines().skip(1).take_while(|l| !l.starts_with("test "));
            let got = lines.find_map(|l| l.trim_start().starts_with("note:").then(|| l.trim_start().to_string()));
            assert_eq!(got, note, "{name}: {text}");
        }
    }

    /// R-719 (§11.5): even the test for reaching a later arm must skip an untaken branch.
    #[test]
    fn folded_match_in_part_argument() {
        let src = r#"const ON: Bool = false
flow pass(x: I32 at sample) -> I32 at sample { x }
pub flow f(x: I32 at sample) -> I32 at sample {
  pass~(if x > 0 && false { match !ON { true => x, false => 1 +% 2 } } else { x })
}
test "skipped" {
  let y = f.render([4, -1], 8.0)
  assert y.out[0] == 4 && y.out[1] == -1
}
"#;
        let (sources, m) = lower(&[("dsp.onsa", src)]);
        let TestRun::Ran(r) = run_tests(&sources, &m, &TestOptions::default()).unwrap() else { panic!() };
        assert_eq!((r.passed(), r.failed()), (1, 0), "{}", r.render_text(&sources));
    }

    /// S-1513: a chain of whole blocks still supplies the constant value (§11.3).
    #[test]
    fn nested_whole_constant_blocks() {
        let src = "pub flow f(x: I32 at sample) -> I32 at sample {
  let g = { { let a = 1 +% 2
              a } }
  x * g
}";
        lower(&[("dsp.onsa", src)]);
    }

    /// R-716: a part's fold controls the init of an inner let in its argument, per replica (§11.3, §11.5).
    #[test]
    fn folded_part_inner_let_at_init() {
        let src = r#"flow add(x: I32 at sample, g: I32 at param) -> I32 at sample { x + g }
pub flow live(x: I32 at sample, k: I32 at init, p: I32 at param) -> I32 at sample {
  if x > 0 && true { add~(x, { let a = 100 / k
    a + p }) } else { x }
}
pub flow partial(x: I32 at sample, k: I32 at init, p: I32 at param) -> I32 at sample {
  let y = par i in 0..<2 { if x > 0 && i == 0 { add~(x, { let a = 100 / k
    a + p }) } else { x } }
  y[1]
}
test "values" {
  let b = live.render(live.Config { k: 2 }, live.Params { p: 1 }, [3, 4], 8.0)
  assert b.out[0] == 54 && b.out[1] == 55
  let c = partial.render(partial.Config { k: 2 }, partial.Params { p: 1 }, [3, 4], 8.0)
  assert c.out[0] == 3 && c.out[1] == 4
}
test "init" { let _ = partial.init(partial.Config { k: 0 }, 8.0) }
"#;
        let (sources, m) = lower(&[("dsp.onsa", src)]);
        let TestRun::Ran(r) = run_tests(&sources, &m, &TestOptions::default()).unwrap() else { panic!() };
        assert_eq!((r.passed(), r.failed()), (1, 1), "{}", r.render_text(&sources));
        let failure = r.tests.iter().find(|t| t.name == "init").unwrap().failure.as_ref().unwrap();
        assert_eq!(failure.message, "division by zero");
        assert_eq!(failure.span.text_in(src), "100 / k");
    }

    /// R-716: exercise the first lowering, before replanning removes the whole part (Gone).
    #[test]
    fn folded_part_inner_let_before_removal() {
        let src = r#"flow add(x: I32 at sample, g: I32 at param) -> I32 at sample { x + g }
pub flow off(x: I32 at sample, k: I32 at init, p: I32 at param) -> I32 at sample {
  if x > 0 && false { add~(x, { let a = 100 / k
    a + p }) } else { x }
}
test "off" {
  let a = off.render(off.Config { k: 0 }, off.Params { p: 1 }, [3, 4], 8.0)
  assert a.out[0] == 3 && a.out[1] == 4
}
"#;
        let (sources, a) = analyze(&[("dsp.onsa", src)]);
        let mut inputs = onsa_sema::ConstInputs::default();
        let checked = crate::lower_round(&a, Purpose::TestFlows, &mut inputs).unwrap();
        assert_eq!(inputs.never.len(), 1);
        let TestRun::Ran(r) = run_tests(&sources, checked.core().unwrap(), &TestOptions::default()).unwrap() else {
            panic!()
        };
        assert_eq!((r.passed(), r.failed()), (1, 0), "{}", r.render_text(&sources));
    }

    /// M11-10 U6b1, S-1555, S-1570: of a part a fold rules out and one that runs whatever is chosen, in the order of
    /// the text, the `param` stage of the first does not run, so the panic and its note are of the second.
    #[test]
    fn a_panic_beside_a_part_never_taken_notes_the_part_that_runs() {
        let src = r#"const NEVER: Bool = false
flow add(x: I32 at sample, g: I32 at param) -> I32 at sample {
  x + 1000 / (g - 7)
}
pub flow beside(x: I32 at sample, gate: Bool at sample, d: I32 at param) -> I32 at sample {
  let a = if gate && NEVER { add~(x, d) } else { x }
  let b = if x > 1 { add~(x, d) } else { x }
  a + b
}
test "beside" { assert beside.render(beside.Params { d: 7 }, beside.In { x: [1], gate: [true] }, 8.0).out[0] == 2 }
"#;
        let (sources, m) = lower(&[("dsp.onsa", src)]);
        let TestRun::Ran(r) = run_tests(&sources, &m, &TestOptions::default()).unwrap() else { panic!() };
        let text = r.render_text(&sources);
        assert_eq!(r.failed(), 1, "{text}");
        let line = src.lines().position(|l| l.contains("if x > 1 { add~")).unwrap() + 1;
        let note = format!(
            "note: the `param` stage of the part at dsp.onsa:{line}, with the arguments it reads there, runs whatever `if x > 1` and the branches inside it choose, which is not decided by `param` (§11.5)"
        );
        assert!(text.lines().any(|l| l.trim_start() == note), "{text}");
    }
}
