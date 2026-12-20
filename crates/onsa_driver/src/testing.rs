//! `onsa test` (spec §11.8, §18.1, §18.2; T3-8, W2-10): which tests run,
//! running them in the interpreter, and their results as the text of
//! `spec/tools.md` §4 and the JSON document of §18.1.
//!
//! A test is a function of Core with a [`onsa_core::TestMark`]: its module
//! path and name identify it (S-55, R-68). The order of the steps (§18.2,
//! S-242): the checks and the E0200 that do not depend on the target come
//! first, on the whole package (the caller has lowered it), then `--filter`
//! is matched on every test of the package, then the tests are narrowed to
//! the module of a file passed inside the package (§15.1, S-286, S-311),
//! then the E0200 of the interpreter that the selected tests reach (§15.2,
//! W2-13), then the tests run.

use onsa_diag::{Diagnostic, SourceMap, Span};
use serde::Serialize;

use crate::backends::{self, Comparison, Difference};
use crate::build::CcError;
use crate::{InternalError, debug_contract, fill_found, guard_on_stack, reduce};

/// Options of `onsa test`.
#[derive(Debug, Default, Clone)]
pub struct TestOptions {
    /// Run only the tests whose full name text (§11.8) holds this text.
    pub filter: Option<String>,
    /// Mixed into each test's random seed (§11.8).
    pub seed: u64,
    /// Run only the tests of this module (`dsp.voice`), not of the modules
    /// below it: that of the file passed inside a package (§18.2, S-286).
    pub module: Option<String>,
    /// The selected target's floating-point environment, strict by default (§18.2).
    pub fp: onsa_interp::FpMode,
    pub compare_c: bool,
    #[cfg(test)]
    pub(crate) edit_c: Option<fn(&std::path::Path, bool, &mut String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TestStatus {
    Ok,
    Failed,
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
    pub compared: Option<usize>,
    pub stats: std::collections::BTreeMap<String, backends::wire::Stats>,
}

impl TestReport {
    pub fn failed(&self) -> usize {
        self.tests.iter().filter(|t| t.status() == TestStatus::Failed).count()
    }

    pub fn passed(&self) -> usize {
        self.tests.len() - self.failed()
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
        for t in &self.tests {
            match &t.failure {
                None => out.push_str(&format!("test {} ok\n", t.full_name())),
                Some(f) => {
                    let at = onsa_interp::shown_at(f.span, f.calls.iter().copied());
                    let file = sources.file(at.file);
                    let line = file.line_col(at.start).line;
                    let mut lines = message_lines(&f.message);
                    let first = lines.next().unwrap_or_default();
                    out.push_str(&format!("test {} failed at {}:{line}: {first}\n", t.full_name(), file.name()));
                    for rest in lines.map(continued).chain(f.value_lines()) {
                        out.push_str(&format!("{rest}\n"));
                    }
                }
            }
        }
        for (flow, stats) in &self.stats {
            out.push_str(&format!("compared {flow} with the normal build: "));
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
    pub fn render_json(&self, sources: &SourceMap, diagnostics: &[Diagnostic]) -> String {
        #[derive(Serialize)]
        struct Document<'a> {
            tests: Vec<Record<'a>>,
        }
        #[derive(Serialize)]
        struct Record<'a> {
            module: &'a str,
            name: &'a str,
            status: &'static str,
            #[serde(skip_serializing_if = "Option::is_none")]
            failure: Option<Failure<'a>>,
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
        let tests = self
            .tests
            .iter()
            .map(|t| Record {
                module: &t.module,
                name: &t.name,
                status: match t.status() {
                    TestStatus::Ok => "ok",
                    TestStatus::Failed => "failed",
                },
                failure: t.failure.as_ref().map(|f| Failure {
                    kind: if f.backend.is_some() { "backend" } else { f.origin.kind() },
                    backend: f.backend.as_ref(),
                    message: &f.message,
                    span: onsa_diag::json_span(sources, f.span),
                    calls: f.calls.iter().map(|&s| Call { span: onsa_diag::json_span(sources, s) }).collect(),
                    left: f.shown.as_ref().map(|[l, _]| l.as_str()),
                    right: f.shown.as_ref().map(|[_, r]| r.as_str()),
                    input: f.input.as_deref(),
                }),
            })
            .collect();
        onsa_diag::to_json_document(sources, diagnostics, &Document { tests })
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
    /// The selected tests ran: those `--filter` selected (every test without
    /// it) of the module of [`TestOptions::module`] (of every module without
    /// it). None of them is a success with nothing run (S-286).
    Ran(TestReport),
    /// `--filter` selected no test: a usage error, exit code 2 (§18.2).
    NoMatch,
    /// Cannot prepare or start the C comparison (exit 2).
    EnvironmentError(String),
    /// The selected tests reach forms the interpreter of this version cannot
    /// run: E0200 for each (spec §15.2, §18.1, S-224, S-242), and no test ran.
    Unsupported(Vec<Diagnostic>),
}

/// Run the tests of the lowered module that `opts` selects (T3-8). `assert`
/// failures and panics (spec §9.2) fail the test and name the position; a
/// failure of the interpreter itself is an internal error (S-67, R-137).
///
/// `--filter` is matched first, on every test of the package (S-242,
/// S-311): a filter that selects no test is [`TestRun::NoMatch`]; an empty
/// one, as no filter, selects every test, so a package without tests runs
/// nothing and is not a usage error (S-286). Then the selected tests are
/// narrowed to [`TestOptions::module`], which may leave none: nothing runs
/// and it is no error (S-286, S-311). Then, before any test runs, the forms
/// the interpreter cannot run that the tests left reach (spec §15.2: the
/// tests that run are the entries) are E0200, all at once
/// ([`onsa_interp::unsupported`]). The interpreter
/// evaluates a `const` only when the run reads it, so no `const` outside
/// that reach is evaluated. The interpreter runs on the stack of a command
/// (R-05).
pub fn run_tests(
    sources: &SourceMap,
    module: &onsa_core::Module,
    opts: &TestOptions,
) -> Result<TestRun, InternalError> {
    guard_on_stack(|| {
        let selected = select(module, opts.filter.as_deref());
        if selected.is_empty() && opts.filter.as_deref().is_some_and(|f| !f.is_empty()) {
            return Ok(TestRun::NoMatch);
        }
        let selected: Vec<_> = match opts.module.as_deref() {
            Some(m) => selected.into_iter().filter(|(_, mark)| mark.module == m).collect(),
            None => selected,
        };
        let roots: Vec<onsa_core::FnId> = selected.iter().map(|&(id, _)| id).collect();
        let mut diagnostics: Vec<_> =
            onsa_interp::unsupported(module, &roots).iter().map(onsa_interp::Unsupported::diagnostic).collect();
        let flows = if opts.compare_c { backends::flows(module, &roots) } else { vec![] };
        if !flows.is_empty() {
            diagnostics.extend(onsa_backend_c::test_unit::unsupported(module, &flows));
        }
        if diagnostics.is_empty() {
            let cmp = match Comparison::build(sources, module, opts, &flows) {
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

/// The tests of `module` whose full name text holds `filter` (all of them
/// without one: an empty filter is a part of every text), ordered by module,
/// then name (§18.1).
fn select<'m>(module: &'m onsa_core::Module, filter: Option<&str>) -> Vec<(onsa_core::FnId, &'m onsa_core::TestMark)> {
    let mut tests: Vec<(onsa_core::FnId, &onsa_core::TestMark)> = module
        .fns
        .iter()
        .enumerate()
        .filter_map(|(i, f)| Some((onsa_core::FnId(i as u32), f.test.as_ref()?)))
        .filter(|(_, mark)| filter.is_none_or(|text| mark.full_name().contains(text)))
        .collect();
    tests.sort_by(|a, b| (&a.1.module, &a.1.name).cmp(&(&b.1.module, &b.1.name)));
    tests
}

/// FNV-1a over the full name followed by the eight bytes of `--seed` (S-245).
fn random_seed(mark: &onsa_core::TestMark, seed: u64) -> u64 {
    mark.full_name()
        .bytes()
        .chain(seed.to_le_bytes())
        .fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3))
}

fn run_selected(
    module: &onsa_core::Module,
    tests: &[(onsa_core::FnId, &onsa_core::TestMark)],
    opts: &TestOptions,
    cmp: Comparison,
) -> TestRun {
    let cmp = std::cell::RefCell::new(cmp);
    let observe = |r: onsa_interp::Rendered| cmp.borrow_mut().observe(module, r);
    let mut interp = onsa_interp::Interp::with_fp(module, opts.fp);
    if opts.compare_c {
        interp.on_render(&observe);
    }
    let mut report = TestReport::default();
    for &(id, mark) in tests {
        interp.set_seed(random_seed(mark, opts.seed));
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
    let cmp = cmp.into_inner();
    report.compared = opts.compare_c.then_some(cmp.compared);
    report.stats = cmp.stats;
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
    let mut calls = source_calls(module, test, &p.calls);
    // SPEC-GAP(S-1445): the call of render itself is the primary location.
    let span = if backend.is_some() { calls.remove(0) } else { p.span };
    TestFailure {
        message: p.message,
        span,
        backend,
        calls,
        origin: p.origin,
        shown: p.shown.map(|v| *v),
        input: p.input,
    }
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

    /// The seed is made of `--seed`, the module path and the name (S-245). The spec promises no difference of the values
    /// (§11.8), so this asks it of the seed and not of a run.
    #[test]
    fn the_random_seed_takes_the_option_the_module_and_the_name() {
        let seed = |module: &str, name: &str, option| {
            random_seed(&TestMark { module: module.to_string(), name: name.to_string() }, option)
        };
        let base = seed("m", "a", 0);
        assert_ne!(seed("m", "a", 1), base);
        assert_ne!(seed("n", "a", 0), base);
        assert_ne!(seed("m", "b", 0), base);
    }
}
