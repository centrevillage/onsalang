//! The Core verifier at the stage boundaries (R-82): a Core that breaks a
//! rule comes back as a failure with the stage, the item, the rule and the
//! item's Core, and every arm of the case runner turns a stage's failure
//! into a failed case.

use std::path::Path;

use onsa_core::{
    BinOp, Block, Bounds, Callee, ConstId, Expr, ExprKind, FnId, Lit, LocalId, MsgId, Overflow, PanicOrigin, Place,
    Rule, Stmt, StmtKind, TyKind, TypeId, Types, VerifyError,
};
use onsa_driver::{BuildError, CoreStage, LowerError, VerifyFailure};
use onsa_tests::case::{Case, CaseKind, Setup};
use onsa_tests::run::{HostSteps, Problem, RunOptions, StageFailure, Stages, run_case_with, stage_problem};

const SRC: &str = "const K: I32 = 3\n\npub fn f(x: I32) -> I32 {\n  x + K\n}\n";

/// [`SRC`] checked.
fn analyzed() -> (onsa_driver::Loaded, onsa_driver::Analyzed) {
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", SRC)).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
    (loaded, analyzed)
}

/// The lowered Core of [`SRC`]; lowering verifies it.
fn core() -> (onsa_driver::Loaded, onsa_core::Module) {
    let (loaded, analyzed) = analyzed();
    let module = onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    (loaded, module)
}

/// Replace the body of `t.f` by `stmts` and `value`.
fn set_body(m: &mut onsa_core::Module, stmts: Vec<Stmt>, value: Expr) {
    let f = m.fns.iter_mut().find(|f| f.name == "t.f").expect("t.f");
    f.body = Some(Block { stmts, value: Some(Box::new(value)) });
}

fn span_of_f(m: &onsa_core::Module) -> onsa_diag::Span {
    m.fns.iter().find(|f| f.name == "t.f").expect("t.f").span
}

fn bool_lit(span: onsa_diag::Span) -> Expr {
    Expr::new(Types::BOOL, span, ExprKind::Lit(Lit::Bool(true)))
}

/// The Core of [`SRC`] with `t.f` returning a `Bool`, and the verifier's failure.
fn broken() -> (onsa_driver::Loaded, VerifyFailure) {
    let (loaded, mut m) = core();
    let span = span_of_f(&m);
    set_body(&mut m, Vec::new(), bool_lit(span));
    let v = onsa_driver::verify_core(&m, CoreStage::Lower).expect_err("the verifier accepts a broken Core");
    (loaded, v)
}

#[test]
fn a_broken_function_is_reported_with_its_stage_rule_and_core() {
    let (_, m) = core();
    assert_eq!(onsa_driver::verify_core(&m, CoreStage::Lower), Ok(()));
    let (loaded, v) = broken();
    assert_eq!(v.stage, CoreStage::Lower);
    assert_eq!(v.error.fn_name, "t.f");
    assert!(v.error.message.contains("type mismatch"), "{v}");
    assert_eq!((v.error.rule, v.error.span), (Rule::V01, Some(span_of_f(&core().1))), "{v}");
    // The Core of the item, and only of it.
    assert!(v.item_core.starts_with("fn t.f("), "{}", v.item_core);
    assert!(v.item_core.contains("true"), "{}", v.item_core);
    assert!(!v.item_core.contains("const t.K"), "{}", v.item_core);
    let report = v.report();
    for part in ["internal error", "lowering", "V-01", "`t.f`", "type mismatch", "fn t.f("] {
        assert!(report.contains(part), "`{part}` missing from:\n{report}");
    }
    // The same report through the lowering error: the internal error of S-67.
    let rendered = LowerError::Internal(v.clone().into()).render(&loaded.sources);
    assert!(rendered.starts_with(&report), "{rendered}");
    assert!(rendered.contains("a bug in the compiler"), "{rendered}");
    // The position of the node, from the verifier.
    assert!(rendered.contains("  --> t.onsa:3:"), "{rendered}");
}

/// Lowering verifies its own output (W8-02 U5c): its failure is the
/// verifier's at the stage of lowering, with the rule and the position.
#[test]
fn the_verify_failure_of_lowering_is_reported_at_its_stage() {
    let (loaded, v) = broken();
    let (error, item_core) = (v.error.clone(), v.item_core.clone());
    let lowered = LowerError::from(onsa_core::LowerFailure::Verify { error, item_core });
    let LowerError::Internal(_) = &lowered else { panic!("not an internal error: {lowered:?}") };
    let rendered = lowered.render(&loaded.sources);
    assert!(rendered.starts_with(&v.report()), "{rendered}");
    for part in ["the output of lowering", "V-01", "`t.f`", "  --> t.onsa:3:", "a bug in the compiler"] {
        assert!(rendered.contains(part), "`{part}` missing from:\n{rendered}");
    }
}

/// An internal error of the normalization of the order (W8-03 C3b2) is
/// one of its own origin, and an internal error (exit 101).
#[test]
fn the_internal_error_of_the_order_has_its_origin() {
    let span = onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0);
    let message = "the normal form of the order: a block not flattened at a child".to_string();
    let lowered = LowerError::from(onsa_core::LowerFailure::Order { span, message: message.clone() });
    let LowerError::Internal(e) = &lowered else { panic!("not an internal error: {lowered:?}") };
    assert_eq!((&e.origin, e.span, &e.message), (&onsa_driver::Origin::Order, Some(span), &message));
}

/// The one way of lowering, in every build (no flag turns the verifier
/// off): the driver's stage enters the verifier once, inside lowering.
#[test]
fn lowering_runs_the_verifier_once() {
    let (_, analyzed) = analyzed();
    let (lowered, times) = onsa_diag::timing::record(|| onsa_driver::lower_core(&analyzed));
    assert!(lowered.is_ok());
    let entered = |p| times.phases.iter().find(|&&(q, _, _)| q == p).map(|&(_, _, n)| n);
    use onsa_diag::timing::Phase;
    assert_eq!((entered(Phase::Lower), entered(Phase::Verify)), (Some(1), Some(1)), "{times:?}");
}

#[test]
fn a_broken_const_is_reported_at_the_const_stage() {
    let (_, mut m) = core();
    let c = m.consts.iter_mut().find(|c| c.name == "t.K").expect("t.K");
    *c = onsa_core::ConstDef::new(c.name.clone(), c.ty, c.span, c.decl, onsa_core::ConstInit::Expr(bool_lit(c.span)));

    let v = onsa_driver::verify_core(&m, CoreStage::Consts).expect_err("the verifier accepts a broken Core");
    assert_eq!(v.stage, CoreStage::Consts);
    assert_eq!(v.error.fn_name, "t.K");
    assert!(v.item_core.starts_with("const t.K: I32 = true"), "{}", v.item_core);
    assert!(v.report().contains("the build-time `const` evaluation"), "{}", v.report());
}

/// W1-05/b: a local out of range. The verifier reports it as a value, and
/// the report (with the item's Core) is made without a panic.
#[test]
fn a_local_out_of_range_is_reported_without_a_panic() {
    let (_, mut m) = core();
    let span = span_of_f(&m);
    set_body(&mut m, Vec::new(), Expr::new(Types::int(onsa_core::IntKind::I32), span, ExprKind::Local(LocalId(999))));
    let v = onsa_driver::verify_core(&m, CoreStage::Lower).expect_err("the verifier accepts a local out of range");
    assert_eq!(v.error.fn_name, "t.f");
    assert!(v.error.message.contains("local out of range"), "{v}");
    assert!(v.item_core.contains("<bad local 999>"), "{}", v.item_core);
    let report = v.report();
    for part in ["`t.f`", "local out of range", "<bad local 999>"] {
        assert!(report.contains(part), "`{part}` missing from:\n{report}");
    }
}

/// The dump marks every id out of range instead of panicking (the verifier
/// itself is not run here: its own checks of these ids, V-20, are
/// `onsa_core`'s tests).
#[test]
fn the_dump_marks_ids_out_of_range() {
    let (_, mut m) = core();
    let span = span_of_f(&m);
    let unit = |kind| Stmt { span, kind: StmtKind::Expr(Expr::new(Types::UNIT, span, kind)) };
    let mut other = Types::default();
    let n = m.tys.kinds().len();
    let far = (0..).map(|i| other.intern(TyKind::Array(Types::U32, i))).find(|t| t.index() > n).expect("a type");
    let stmts = vec![
        Stmt { span, kind: StmtKind::Let(LocalId(998), Expr::new(Types::BOOL, span, ExprKind::Lit(Lit::Bool(true)))) },
        unit(ExprKind::Call { callee: Callee::Fn(FnId(999)), args: Vec::new() }),
        unit(ExprKind::Const(ConstId(999))),
        unit(ExprKind::Struct { ty: TypeId(999), fields: Vec::new() }),
        unit(ExprKind::Variant { ty: TypeId(997), tag: 0, fields: Vec::new() }),
        // A type of another table, out of this one.
        Stmt { span, kind: StmtKind::Expr(Expr::new(far, span, ExprKind::Unset)) },
    ];
    let value = Expr::new(
        m.tys.intern(TyKind::Struct(TypeId(996))),
        span,
        ExprKind::Panic { msg: MsgId(999), origin: PanicOrigin::Panic, shown: Vec::new() },
    );
    set_body(&mut m, stmts, value);
    let text = onsa_core::dump_item(&m, "t.f");
    for part in [
        "let <bad local 998>: <bad local 998> = true",
        "<bad fn 999>()",
        "<bad const 999>",
        "<bad type 999> {}",
        "<bad type 997>.0",
        "panic(<bad message 999>)",
        &format!("unset:<bad ty {}>", far.index()),
    ] {
        assert!(text.contains(part), "`{part}` missing from:\n{text}");
    }
    // The whole module too.
    assert!(onsa_core::dump(&m).contains("<bad fn 999>()"));
}

#[test]
fn every_kind_of_stage_failure_is_an_internal_error() {
    let (loaded, v) = broken();
    let sources = &loaded.sources;
    let internal: onsa_driver::InternalError = v.clone().into();
    let lower = LowerError::Internal(internal.clone());
    let build = BuildError::Internal { sources: sources.clone(), error: Box::new(internal.clone()) };
    for (failure, at) in [
        (StageFailure::Lower(&lower), None),
        (StageFailure::Build { target: "host", error: &build }, Some("build of `host`")),
    ] {
        let Problem::Internal(text) = stage_problem(sources, failure) else {
            panic!("not an internal error: {failure:?}")
        };
        for part in ["internal error", "`t.f`", "type mismatch", "fn t.f("] {
            assert!(text.contains(part), "`{part}` missing from:\n{text}");
        }
        assert_eq!(text.contains("build of"), at.is_some(), "{text}");
        if let Some(at) = at {
            assert!(text.contains(at), "{text}");
        }
    }
}

// ---------------------------------------------------------------- the runner's arms

fn injected(what: &str) -> VerifyFailure {
    VerifyFailure {
        stage: CoreStage::Lower,
        error: VerifyError {
            rule: Rule::V01,
            fn_name: "m.f".into(),
            span: None,
            message: format!("injected at {what}"),
        },
        item_core: String::new(),
    }
}

/// Stages that fail with the verifier, each with its own message.
const FAILING: Stages = Stages {
    lower_core: |_, _| Err(LowerError::Internal(injected("lower_core").into())),
    build: |_, _, _| {
        Err(BuildError::Internal {
            sources: onsa_diag::SourceMap::default(),
            error: Box::new(injected("build").into()),
        })
    },
    interface: |_, _| Err(injected("interface").into()),
};

/// [`FAILING`] but for lowering, the driver's: the interface is made of the
/// check's lowering (S-224), which fails before it in [`FAILING`].
const LOWERING: Stages = Stages { lower_core: onsa_driver::lower_evaluated, ..FAILING };

/// A case that reaches every stage: a target (the build), `mode = "test"`
/// (lowering) and the golden interface.
const CASE: &str = "// onsa.toml
// [package]
// name = \"m\"
// edition = \"2026\"
//
// [targets.a]
// kind = \"source\"
// lang = \"c\"
// platform = \"host\"
// panic = \"trap\"
// provides = []
//
// [test]
// mode = \"test\"
// golden = [\"core\", \"interface\"]

pub fn f(x: I32) -> I32 {
  x + 1
}

test \"f\" {
  assert f(1) == 2
}
";

/// Every arm of the runner that gets a stage's failure reports it: a
/// swallowed arm loses its message. The interface is of the check's
/// lowering, so it is reached when that lowering does not fail.
#[test]
fn the_runner_reports_the_failure_of_every_stage() {
    let frag = onsa_tests::fragment::parse(CASE).expect("fragment").expect("a fragment");
    let input = onsa_driver::PackageInput {
        manifest: frag.manifest_source("m.onsa"),
        files: vec![onsa_driver::SourceFile { path: "m.onsa".into(), text: CASE.into() }],
        ..Default::default()
    };
    let case = Case {
        path: "tests/verify/m.onsa".into(),
        kind: CaseKind::File,
        name: "m".into(),
        setup: Ok(Setup { input, test: frag.test }),
    };
    let opts = RunOptions { golden: onsa_tests::golden::Update::Off, host_steps: HostSteps::Run };
    for (stages, reported) in [(&FAILING, ["lower_core", "build"]), (&LOWERING, ["build", "interface"])] {
        let run = run_case_with(stages, Path::new("/nonexistent"), &case, opts);
        assert!(run.ran, "{:?}", run.problems);
        let failed: Vec<&String> = run
            .problems
            .iter()
            .filter_map(|p| match p {
                Problem::Internal(t) => Some(t),
                _ => None,
            })
            .collect();
        assert_eq!(failed.len(), 2, "{:?}", run.problems);
        for what in reported {
            let hit = failed.iter().find(|t| t.contains(&format!("injected at {what}")));
            let Some(text) = hit else { panic!("the failure of `{what}` is not reported: {:?}", run.problems) };
            assert!(text.contains("`m.f`"), "{text}");
            assert_eq!(text.contains("build of `a`"), what == "build", "{text}");
        }
        // Nothing ran on the Core that did not come, and the tests ran on the one that came.
        assert_eq!(run.tests.is_empty(), reported[0] == "lower_core", "{:?}", run.tests);
    }
}

// ---------------------------------------------------------------- V-22 of a lowered Core (W8-02 U5b)

/// Structs `S0` to `S{n}`, each holding the next, and `const`s that read
/// each other, each writing up to 100 levels of the value of `C0`: a value
/// `n + 1` structs deep, past `CORE_DEPTH_LIMIT`. `folded`: each `const`
/// after the one it reads, so the check folds the value of `C0`; else before,
/// and `C0` passes its value through a call. Lowering writes the initializer
/// of each alone, and the build-time evaluation its value
/// (`onsa_interp::consts::evaluate`).
fn const_chain(n: usize, folded: bool) -> String {
    let mut s: String = (0..n).map(|i| format!("pub struct S{i} {{\n  a: S{},\n}}\n", i + 1)).collect();
    s += &format!("pub struct S{n} {{\n  b: U32,\n}}\nfn pass(x: S0) -> S0 {{\n  x\n}}\n");
    let (mut i, mut consts) = (0, Vec::new());
    while i < n {
        let (end, k) = ((i + 100).min(n), consts.len());
        let open: String = (i..end).map(|j| format!("S{j} {{ a: ")).collect();
        let inner = if end == n { format!("S{n} {{ b: 7 }}") } else { format!("C{}", k + 1) };
        let value = format!("{open}{inner}{}", " }".repeat(end - i));
        let value = if k == 0 && !folded { format!("pass({value})") } else { value };
        consts.push(format!("pub const C{k}: S{i} = {value}\n"));
        i = end;
    }
    if folded {
        consts.reverse();
    }
    s + &consts.concat() + "@export\npub fn get() -> U32 {\n  let _ = C0\n  7\n}\n"
}

/// [`const_chain`] and a flow with `C0` as an initial value, which lowering
/// writes whole in its `init`: the form left of R-319, accepted as an
/// internal error (W8-02).
fn initial_value_chain(n: usize) -> String {
    const_chain(n, true)
        + "rt fn mk(x: F32) -> S0 {\n  let _ = x\n  C0\n}\nrt fn left(p: S0) -> F32 {\n  let _ = p\n  1.0\n}\n"
        + "pub flow g(x: F32 at sample) -> F32 at sample {\n  left(prev~(mk(x), C0))\n}\n"
}

fn on_large_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    onsa_diag::stack::spawn("depth", f).unwrap().join().unwrap()
}

/// Lowering `src`, a package of the file `m.onsa` with a C target: the error
/// rendered (none: empty) and whether the verifier's phase ran; with
/// `build`, the build of the target (and its error).
fn lowered(src: String, build: bool) -> (String, bool) {
    const MANIFEST: &str = "[package]\nname = \"m\"\nedition = \"2026\"\n\n[export]\nprefix = \"m_\"\n\n[targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic = \"poison\"\nprovides = []\n";
    on_large_stack(move || {
        let manifest = onsa_driver::ManifestSource {
            path: "onsa.toml".into(),
            text: MANIFEST.into(),
            form: onsa_driver::ManifestForm::File,
        };
        let file = onsa_driver::SourceFile { path: "m.onsa".into(), text: src };
        let input = onsa_driver::PackageInput { manifest: Some(manifest), files: vec![file], ..Default::default() };
        let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
        let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap();
        assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
        let (rendered, times) = onsa_diag::timing::record(|| {
            if build {
                let built = onsa_driver::build_analyzed(&loaded, &analyzed, "host");
                built.err().map(|e| match e {
                    BuildError::Internal { sources, error } => error.render(&sources),
                    e => format!("not an internal error: {e:?}"),
                })
            } else {
                onsa_driver::lower_core(&analyzed).err().map(|e| e.render(&loaded.sources))
            }
        });
        let verified = times.phases.iter().any(|&(p, _, n)| p == onsa_diag::timing::Phase::Verify && n > 0);
        (rendered.unwrap_or_default(), verified)
    })
}

/// An initial value that nests past the limit stops lowering right after
/// the items are lowered (V-22 before the walks, which recurse), before the
/// verifier of the stage, and with no Core of the item.
#[test]
fn an_initial_value_too_deep_stops_lowering_before_the_walks() {
    let n = onsa_core::CORE_DEPTH_LIMIT as usize;
    // The value is under a few nodes of the body of `init`.
    assert_eq!(lowered(initial_value_chain(n - 16), false), (String::new(), true));
    let (rendered, verified) = lowered(initial_value_chain(n), false);
    for part in [
        "internal error",
        "the output of lowering",
        "V-22",
        "`m.g.init`",
        format!("deeper than {n}").as_str(),
        "  --> m.onsa:",
    ] {
        assert!(rendered.contains(part), "`{part}` missing from:\n{rendered}");
    }
    assert!(!rendered.contains("Core of the item") && !verified, "{rendered}");
}

/// Of a Core too deep and an unsupported feature, the E0200 (a Core with
/// placeholders is dropped anyway).
#[test]
fn of_a_core_too_deep_the_e0200s_come_first() {
    let unsupported = "pub fn go() -> Str {\n  \"abc\"\n}\n";
    let n = onsa_core::CORE_DEPTH_LIMIT as usize;
    let (rendered, _) = lowered(format!("{}{unsupported}", initial_value_chain(n)), false);
    assert!(rendered.contains("error[E0200]") && !rendered.contains("V-22"), "{rendered}");
}

/// An evaluated value is in the flat table, outside the depth of the Core
/// (R-319): a chain of `const`s whose values nest past the limit builds.
/// The limit of the values themselves comes with the evaluator (S-1353, W9-11).
#[test]
fn a_value_the_build_evaluates_may_nest_deeper_than_the_core() {
    let n = onsa_core::CORE_DEPTH_LIMIT as usize;
    for (levels, folded) in [(n - 2, false), (n + 64, false), (n - 2, true), (n + 64, true)] {
        assert_eq!(lowered(const_chain(levels, folded), true).0, "", "{levels} levels, folded: {folded}");
    }
}

/// The form the user accepted (W8-02, R-319): an initial value past the
/// limit is an internal error of the command, exit 101, as `onsa` runs it.
#[test]
fn an_initial_value_too_deep_is_an_internal_error_of_the_command() {
    let text = initial_value_chain(onsa_core::CORE_DEPTH_LIMIT as usize).replace("@export\n", "");
    let request =
        onsa_tests::serve::Request { words: "dump --core".into(), files: vec![("m.onsa".into(), text.into())] };
    let answer = onsa_tests::serve::answer(&request);
    let err = String::from_utf8_lossy(&answer.err);
    assert_eq!((answer.code, answer.out.is_empty()), (101, true), "{err}");
    assert!(err.contains("V-22") && err.contains("`m.g.init`") && !err.contains("Core of the item"), "{err}");
}

// The net under the limit of the Core's depth (V-22) and the stack (R-592):
// every form of `onsa_tests::deep_forms::FORMS`, at the source depth 256
// (§2.5), lowers as it is and in the normal form, and the Core of each takes
// no more than `LINE_NODES_A_LEVEL` nodes a level of source and `BASE_NODES`
// besides. The limit of V-22 (16 a level) is above the line: a form past the
// line is a form the limit was not measured on.

use onsa_tests::deep_forms::{self, BASE_NODES, FORMS, Fit, Form, LINE_NODES_A_LEVEL, SOURCE_LIMIT};

/// `src` (a package `t` of one file) checked and lowered twice, as it is (the
/// normal form skipped) and in the normal form: the Cores, or the error of
/// lowering rendered. Runs on the stack of a command.
fn lowered_twice(src: &str) -> Result<[onsa_core::Module; 2], String> {
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", src)).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
    let skip = onsa_core::LowerOptions { skip_normalize: true, ..Default::default() };
    let as_it_is = onsa_driver::lower_core_with(&analyzed, &skip).map_err(|e| e.render(&loaded.sources))?;
    let normal = onsa_driver::lower_core(&analyzed).map_err(|e| e.render(&loaded.sources))?;
    assert_eq!((as_it_is.form, normal.form), (onsa_core::verify::Form::Lowered, onsa_core::verify::Form::Normal));
    Ok([as_it_is, normal])
}

/// The Core depth of what `form` lowers to: its function `t.f_<name>` (and
/// what a flow is made of).
fn core_depth_of(module: &onsa_core::Module, form: &Form) -> u32 {
    let own = format!("t.f_{}", form.name);
    deep_forms::item_depth(module, &own).unwrap_or_else(|| panic!("no Core function of `{own}`"))
}

/// The nodes of the Core a level of the source of `form` takes, from the
/// depths of two small sources (the same on the two forms of the Core).
fn nodes_a_level(forms: &[(&Form, Fit)]) -> Vec<[f64; 2]> {
    let (n1, n2) = (16, 32);
    let parts = |n: usize| -> Vec<(&Form, usize)> { forms.iter().map(|(f, _)| (*f, n)).collect() };
    let (d1, d2) = (lowered_twice(&deep_forms::package(&parts(n1))), lowered_twice(&deep_forms::package(&parts(n2))));
    let (d1, d2) = (d1.expect("16 wraps of every form"), d2.expect("32 wraps of every form"));
    forms
        .iter()
        .map(|(f, fit)| {
            let dl = f64::from((fit.levels(n2) - fit.levels(n1)) as u32);
            let slope = |i: usize| f64::from(core_depth_of(&d2[i], f) - core_depth_of(&d1[i], f)) / dl;
            [slope(0), slope(1)]
        })
        .collect()
}

#[test]
fn every_deep_form_at_the_source_limit_stays_within_the_core_line() {
    let (table, over) = on_large_stack(|| {
        let forms: Vec<(&Form, Fit)> = FORMS.iter().map(|f| (f, deep_forms::fit(f))).collect();
        let parts: Vec<(&Form, usize)> = forms.iter().map(|(f, fit)| (*f, fit.n)).collect();
        // Every form reaches the limit (a form of two levels a wrap and an odd base, one under),
        // and none passes it: the check would stop it (E0006).
        for (f, fit) in &forms {
            let levels = fit.levels(fit.n);
            assert!(levels + fit.per > SOURCE_LIMIT && levels <= SOURCE_LIMIT, "{}: {levels} levels", f.name);
        }
        assert_eq!(forms.iter().map(|(_, fit)| fit.levels(fit.n)).max(), Some(SOURCE_LIMIT));
        let src = deep_forms::package(&parts);
        let (mut table, mut over) = (String::new(), Vec::<String>::new());
        match lowered_twice(&src) {
            Ok(cores) => {
                let mut slopes = None;
                for (f, fit) in &forms {
                    let levels = fit.levels(fit.n);
                    let line = LINE_NODES_A_LEVEL * levels + BASE_NODES;
                    let depths = [core_depth_of(&cores[0], f), core_depth_of(&cores[1], f)];
                    let a_level = |d: u32| f64::from(d) / levels as f64;
                    table += &format!(
                        "{:<18} {levels:>3} levels  lowered {:>4} ({:>4.1})  normal {:>4} ({:>4.1})\n",
                        f.name,
                        depths[0],
                        a_level(depths[0]),
                        depths[1],
                        a_level(depths[1])
                    );
                    for (i, what) in ["as it is", "normal"].into_iter().enumerate() {
                        if depths[i] as usize > line {
                            // The nodes a level, from two small sources (only when a form is over).
                            let slopes = slopes.get_or_insert_with(|| nodes_a_level(&forms));
                            let k = forms.iter().position(|(g, _)| g.name == f.name).unwrap();
                            over.push(format!(
                                "`{}`, {what}: {} nodes at {levels} levels, over the line of {line}; {:.1} nodes a level",
                                f.name, depths[i], slopes[k][i]
                            ));
                        }
                    }
                }
            }
            Err(whole) => {
                // The error names one function: lower each form alone to name them all.
                over.push(format!("the package of every form does not lower: {}", whole.lines().next().unwrap_or("")));
                let slopes = nodes_a_level(&forms);
                for (k, (f, fit)) in forms.iter().enumerate() {
                    if let Err(e) = lowered_twice(&deep_forms::source(f, fit.n)) {
                        let (a, b) = (slopes[k][0], slopes[k][1]);
                        over.push(format!(
                            "`{}` does not lower at {} levels ({a:.1} nodes a level as it is, {b:.1} normal): {}",
                            f.name,
                            fit.levels(fit.n),
                            e.lines().next().unwrap_or("")
                        ));
                    }
                }
            }
        }
        (table, over)
    });
    println!("{} forms: nodes of the Core at the limit (and a level)\n{table}", FORMS.len());
    assert!(over.is_empty(), "past the line of {LINE_NODES_A_LEVEL} nodes a level:\n{}", over.join("\n"));
}

/// One level more than the limit is E0006 at the check, for forms of one and
/// two levels a wrap (the check itself is safe there).
#[test]
fn a_deep_form_one_level_past_the_source_limit_is_e0006() {
    on_large_stack(|| {
        for name in ["guard2", "try_chain", "iftilde", "blocks"] {
            let form = FORMS.iter().find(|f| f.name == name).expect(name);
            let fit = deep_forms::fit(form);
            let check = |n: usize| {
                let src = deep_forms::source(form, n);
                let mut loaded =
                    onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", src)).unwrap();
                let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap();
                onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics)
            };
            assert_eq!(check(fit.n), "", "{name} at {} levels", fit.levels(fit.n));
            let past = check(fit.n + 1);
            assert!(past.contains("E0006"), "{name} at {} levels: {past}", fit.levels(fit.n + 1));
        }
    })
}

/// W8-03 C4a: the lowering marks its Core as in the normal form of the order
/// (`Module::form`), not when the normalization is left out, and a stage
/// verifies a Core in its form: two calls in one tree (V-10) do not go
/// through the stage of the constants as normal, and go through as lowered.
#[test]
fn a_stage_verifies_the_core_in_its_form() {
    const CALLS: &str = "fn g(x: I32) -> I32 {\n  x + 1\n}\n\npub fn f(x: I32) -> I32 {\n  g(x)\n}\n";
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", CALLS)).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let skip = onsa_core::LowerOptions { skip_normalize: true, ..Default::default() };
    let lowered =
        onsa_driver::lower_core_with(&analyzed, &skip).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    assert_eq!(lowered.form, onsa_core::verify::Form::Lowered);
    let mut m = onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    assert_eq!(m.form, onsa_core::verify::Form::Normal);
    let f = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
    let call = m.fns[f].body.as_ref().and_then(|b| b.value.as_deref()).expect("`g(x)`").clone();
    let mut outer = call.clone();
    let ExprKind::Call { args, .. } = &mut outer.kind else { panic!("not a call: {call:?}") };
    args[0].expr = call;
    set_body(&mut m, Vec::new(), outer);
    let e = onsa_driver::verify_core(&m, CoreStage::Consts).expect_err("`g(g(x))` in the normal form");
    assert_eq!(e.error.rule, Rule::V10, "{}", e.error.message);
    m.form = onsa_core::verify::Form::Lowered;
    onsa_driver::verify_core(&m, CoreStage::Consts).expect("`g(g(x))` as lowered");
}

/// A Core at the limit, of the form that takes the most stack a node
/// (nested calls that take and return a struct by value, in the C backend;
/// `CORE_DEPTH_LIMIT`), goes through every stage after lowering on the
/// stack of a command: the verifier, the fold, the copies, the dump and the
/// interpreter. The C backend reads the normal form of the order only
/// (`Form::Normal`), where no call is in a tree of another: of it, a body
/// of the same depth in that form, a sum that wraps `a +% (a +% …)`.
#[test]
fn a_core_at_the_limit_goes_through_every_stage() {
    const NESTED: &str = "pub struct S {\n  a: I32,\n  b: I32,\n}\n\nfn g(s: S) -> S {\n  S { a: s.b, b: s.a }\n}\n\npub fn f(s: S) -> S {\n  g(s)\n}\n\npub fn h(a: I32) -> I32 {\n  f(S { a: a, b: 4 }).a\n}\n";
    on_large_stack(|| {
        let mut loaded =
            onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", NESTED)).unwrap();
        let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap();
        let mut m = onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        let f = m.fns.iter().position(|f| f.name == "t.f").expect("t.f");
        let call = m.fns[f].body.as_ref().and_then(|b| b.value.as_deref()).expect("`g(s)`").clone();
        let with_arg = |e: Expr| {
            let mut c = call.clone();
            let ExprKind::Call { args, .. } = &mut c.kind else { panic!("not a call: {call:?}") };
            args[0].expr = e;
            c
        };
        let ExprKind::Call { args, .. } = &call.kind else { panic!("not a call: {call:?}") };
        // The body, the calls and `s`.
        let calls = (0..onsa_core::CORE_DEPTH_LIMIT - 2).fold(args[0].expr.clone(), |e, _| with_arg(e));
        set_body(&mut m, Vec::new(), calls);
        // Made by hand, not in the normal form of the order: verified as lowered.
        m.form = onsa_core::verify::Form::Lowered;
        // The copies of the new body (V-20).
        m.moves = onsa_core::lower::moves::collect(&m);
        onsa_driver::verify_core(&m, CoreStage::Lower).expect("a Core at the limit");
        onsa_core::lower::fold::fold_module(&mut m.clone());
        assert!(onsa_core::dump(&m).contains("t.g(t.g("));
        let s = onsa_interp::Value::Struct(vec![onsa_interp::Value::I32(3), onsa_interp::Value::I32(4)]);
        let got = onsa_interp::Interp::new(&m).call(FnId(f as u32), vec![s]);
        // An even number of swaps.
        assert!(
            matches!(&got, Ok(onsa_interp::Value::Struct(v)) if matches!(v[..], [onsa_interp::Value::I32(3), onsa_interp::Value::I32(4)])),
            "{got:?}"
        );
        let mut n = onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        assert_eq!(n.form, onsa_core::verify::Form::Normal);
        let h = n.fns.iter_mut().find(|f| f.name == "t.h").expect("t.h");
        let (i32t, at) = (Types::int(onsa_core::IntKind::I32), h.span);
        let a = Expr::new(i32t, at, ExprKind::Local(h.params[0].local));
        let sum = (0..onsa_core::CORE_DEPTH_LIMIT - 2).fold(a.clone(), |e, _| {
            let (lhs, rhs) = (Box::new(a.clone()), Box::new(e));
            Expr::new(i32t, at, ExprKind::Binary { op: BinOp::Add, overflow: Overflow::Wrap, lhs, rhs })
        });
        h.body = Some(Block { stmts: Vec::new(), value: Some(Box::new(sum)) });
        n.moves = onsa_core::lower::moves::collect(&n);
        onsa_driver::verify_core(&n, CoreStage::Lower).expect("a Core at the limit in the normal form");
        let opts = onsa_backend_c::EmitOptions {
            package: "t".into(),
            prefix: Some("t_".into()),
            export_fns: vec!["t.h".into()],
            ..Default::default()
        };
        let c = onsa_backend_c::emit(&n, &opts).unwrap_or_else(|e| panic!("{e:?}"));
        assert!(c.source.matches("onsa_wadd_i32(").count() >= onsa_core::CORE_DEPTH_LIMIT as usize - 2);
    })
}

/// The C backend reads the normal form of the order (V-09, V-10, V-24,
/// V-30, V-31): a Core in another form is an internal error, not C made
/// of what it does not hold.
#[test]
fn the_c_backend_takes_the_normal_form_only() {
    let (_, analyzed) = analyzed();
    let mut m = onsa_driver::lower_evaluated(&analyzed, onsa_driver::Purpose::Check).unwrap();
    let opts =
        onsa_backend_c::EmitOptions { prefix: Some("t_".into()), export_fns: vec!["t.f".into()], ..Default::default() };
    assert!(onsa_backend_c::emit(&m, &opts).is_ok());
    m.form = onsa_core::verify::Form::Lowered;
    let emit = std::panic::AssertUnwindSafe(|| onsa_backend_c::emit(&m, &opts));
    let bug = std::panic::catch_unwind(emit).expect_err("an internal error");
    let bug = bug.downcast::<onsa_diag::internal::InternalBug>().expect("an internal error");
    assert!(bug.message.contains("not in the normal form"), "{}", bug.message);
}

/// W8-03 U6a: an alias not written through (`LocalKind::Alias { write:
/// false }`) of an element of a borrowed aggregate parameter, a pointer into
/// a `const` one in C, is `const T* q = &(*xs)…`, and the C compiles under
/// `-Werror` with clang and gcc-15 (no qualifier discarded, §13.4). Lowering
/// makes no such alias yet (W8-04, the borrowed bindings), so the Core is
/// made here. Fails without `clang` and `gcc-15` on the PATH (Q-07).
#[test]
fn an_alias_not_written_through_of_a_borrowed_parameter_compiles_without_a_warning() {
    const SRC: &str = "fn g(xs: [[F32; 2]; 2]) -> F32 {\n  xs[1][0]\n}\n\n@export\npub fn h(a: F32) -> F32 {\n  g([[a, a], [a, a]])\n}\n";
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", SRC)).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    let mut m = onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let g = m.fns.iter_mut().find(|f| f.name == "t.g").expect("t.g");
    let (xs, span) = (g.params[0].local, g.span);
    let TyKind::Array(row, _) = *m.tys.kind(g.params[0].ty) else { panic!("{:?}", g.params[0]) };
    let q = LocalId(g.locals.len() as u32);
    g.locals.push(onsa_core::Local { name: "q".into(), ty: row, kind: onsa_core::LocalKind::Alias { write: false } });
    let k = |v| Box::new(Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(v))));
    let place = Place::Index(Box::new(Place::Local(xs)), k(1), span, Bounds::Checked);
    let base = Box::new(Expr::new(row, span, ExprKind::Local(q)));
    let f32t = Types::float(onsa_core::FloatKind::F32);
    let value = Expr::new(f32t, span, ExprKind::Index { base, index: k(0), bounds: Bounds::Checked });
    g.body = Some(Block { stmts: vec![Stmt { span, kind: StmtKind::Alias(q, place) }], value: Some(Box::new(value)) });
    m.moves = onsa_core::lower::moves::collect(&m);
    onsa_driver::verify_core(&m, CoreStage::Lower).expect("an alias of a borrowed place");
    let opts = onsa_backend_c::EmitOptions {
        package: "t".into(),
        prefix: Some("t_".into()),
        export_fns: vec!["t.h".into()],
        ..Default::default()
    };
    let unit = onsa_backend_c::emit(&m, &opts).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(unit.source.contains("const ") && unit.source.contains("* q = &"), "{}", unit.source);
    let dir = onsa_tests::c::scratch_dir("onsa_test", "alias_const");
    let mut files = unit.headers.clone();
    files.extend([
        ("onsa.h".to_string(), unit.runtime_header.clone()),
        ("onsa__runtime.h".to_string(), unit.internal_header.clone()),
        ("t.c".to_string(), unit.source.clone()),
    ]);
    onsa_tests::c::write_files(&dir, &files).unwrap();
    let flags = ["-std=c11".to_string(), "-ffp-contract=off".to_string(), "-fno-fast-math".to_string()];
    let compiled: Vec<_> = ["c-clang", "c-gcc"]
        .into_iter()
        .map(|name| match onsa_tests::c::item(name).map(|i| i.check) {
            Some(onsa_tests::c::Check::Unit(t)) => onsa_tests::c::compile_object(&t, &flags, &dir, "t.c"),
            _ => Err(format!("no item `{name}`")),
        })
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    for r in compiled {
        r.unwrap_or_else(|e| panic!("{e}\n{}", unit.source));
    }
}
