//! §11.6, §13.4, §15.2, §18.1. The observer sees only completed renders.
use crate::{Loaded, Origin, PackageInput, Purpose, TestOptions, TestRun, analyze_loaded, lower_evaluated, run_tests};
use std::{
    path::{Path, PathBuf},
    sync::Mutex,
};

fn lower(src: &str) -> (onsa_diag::SourceMap, onsa_core::Module) {
    let mut l = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
    let a = analyze_loaded(&mut l).unwrap();
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&l.sources, &a.diagnostics));
    (l.sources, lower_evaluated(&a, Purpose::Test).unwrap())
}

const MIXED: &str = r#"use std.math.exp
use std.test.{check, gen}
flow gain(x: F32 at sample) -> F32 at sample { x * 2.0 }
flow curve(x: F32 at sample) -> F32 at sample { exp(x) }
@fp(relaxed)
flow loose(x: F32 at sample) -> F32 at sample { x }
flow echo(m: U32 at event) -> U32 at event { Some(m) }
test "mixed" {
  check(3, gen.f32(2.0, 2.0), fn(x: F32) -> Bool {
    let o = gain.render([x], 48000.0)
    o.out[0] == 4.0
  })
  let _ = curve.render([0.5], 48000.0)
  let _ = loose.render([1.0], 48000.0)
  let _ = echo.render([echo.Event.m(1, 7)], 3, 48000.0)
  let _ = echo.render([], 0, 48000.0)
}
test "alone" { assert true }"#;

#[test]
fn selected_renders() {
    let (sources, m) = lower(MIXED);
    assert!(m.exports.flows.is_empty());
    static BUILDS: Mutex<Vec<(PathBuf, bool)>> = Mutex::new(vec![]);
    let mut opts = TestOptions {
        compare_c: true,
        edit_c: Some(|dir, soft, _| BUILDS.lock().unwrap().push((dir.to_owned(), soft))),
        ..Default::default()
    };
    let run = |opts: &TestOptions| {
        let TestRun::Ran(r) = run_tests(&sources, &m, opts).unwrap() else { panic!() };
        r
    };
    let r = run(&opts);
    assert_eq!((r.failed(), r.compared), (0, Some(7)), "{r:?}");
    assert_eq!(r.stats.keys().collect::<Vec<_>>(), ["t.curve", "t.loose"]);
    let builds = BUILDS.lock().unwrap();
    assert_eq!(builds.iter().map(|b| b.1).collect::<Vec<_>>(), [true, false]);
    assert!(builds.iter().all(|(dir, _)| !dir.exists()));
    opts.filter = Some("alone".into());
    opts.edit_c = Some(|_, _, _| panic!("no C for this selection"));
    assert_eq!(run(&opts).compared, Some(0));
    opts.compare_c = false;
    assert_eq!(run(&opts).compared, None);
}

const ERRORS: &str = r#"use std.test.{check, gen}
flow gain(x: F32 at sample) -> F32 at sample { x }
fn helper() uses {Alloc} {
  let _ = gain.render([1.0], 48000.0)
}
test "a" {
  helper()
  helper()
}
test "b" {
  check(3, gen.f32(2.0, 2.0), fn(x: F32) -> Bool {
    let o = gain.render([x], 48000.0)
    o.out[0] == 2.0
  })
}
test "c" { let _ = gain.render([3.0], 48000.0) }
test "d" { let _ = gain.render([4.0], 48000.0) }
test "e" { let _ = gain.render([5.0], 48000.0) }
test "f" { assert false }"#;

static DIR: Mutex<PathBuf> = Mutex::new(PathBuf::new());

fn inject(dir: &Path, _: bool, src: &mut String) {
    *DIR.lock().unwrap() = dir.to_owned();
    let at = src.find("onsa__test_write(&(uint32_t){0}").unwrap();
    src.insert_str(
        at,
        r#"
    switch ((int)a0.ptr[0]) {
      case 1: out.ptr[0] = 9; break;
      case 2: onsa__test_panic("C only", "t.onsa", 2); break;
      case 3: _Exit(76);
      case 4: _Exit(77);
    }
"#,
    );
}

#[test]
fn first_failure_and_restart() {
    let (sources, m) = lower(ERRORS);
    let mut opts = TestOptions { compare_c: true, edit_c: Some(inject), ..Default::default() };
    let run = |opts: &TestOptions| {
        let result = run_tests(&sources, &m, opts);
        let dir = DIR.lock().unwrap().clone();
        assert!(!dir.as_os_str().is_empty() && !dir.exists(), "{dir:?}");
        result
    };
    let TestRun::Ran(r) = run(&opts).unwrap() else { panic!() };
    assert_eq!((r.failed(), r.compared), (5, Some(5)), "{r:?}");
    let pos = |s: onsa_diag::Span| {
        let p = sources.file(s.file).line_col(s.start);
        (p.line, p.col)
    };
    for (i, part) in ["out[0]", "C only (t.onsa:2)", "signal", "60"].iter().enumerate() {
        let f = r.tests[i].failure.as_ref().unwrap();
        assert_eq!(f.backend.as_ref().unwrap().flow, "t.gain");
        assert!(f.message.contains(part), "{f:?}");
        let (span, calls) =
            [((4, 11), vec![(7, 3)]), ((12, 13), vec![(11, 3)]), ((16, 20), vec![]), ((17, 20), vec![])][i].clone();
        assert_eq!(pos(f.span), span);
        assert_eq!(f.calls.iter().copied().map(pos).collect::<Vec<_>>(), calls);
        assert_eq!(f.input.as_deref(), (i == 1).then_some("2.0"));
    }
    assert!(r.tests[4].failure.is_none());
    assert!(r.tests[5].failure.as_ref().unwrap().backend.is_none());
    opts.edit_c = Some(|dir, _, src| {
        *DIR.lock().unwrap() = dir.to_owned();
        *src = src.replace("onsa__test_write(&(uint32_t){0}", "onsa__test_write(&(uint32_t){9}");
    });
    assert!(run(&opts).unwrap_err().message.contains("status"));
    opts.edit_c = Some(|dir, _, src| {
        *DIR.lock().unwrap() = dir.to_owned();
        src.push_str("\n#error reject\n");
    });
    assert_eq!(run(&opts).unwrap_err().origin, Origin::GeneratedC { hot_section: false });
}

pub(super) fn edited(
    mut unit: onsa_backend_c::CUnit,
    dir: &Path,
    soft: bool,
    opts: &TestOptions,
) -> onsa_backend_c::CUnit {
    if let Some(edit) = opts.edit_c {
        edit(dir, soft, &mut unit.source);
    }
    unit
}

#[test]
fn failed_renders_are_not_in_the_statistics() {
    let (sources, m) = lower(
        r#"use std.math.exp
flow curve(x: F32 at sample) -> F32 at sample { exp(x) }
test "a" { let _ = curve.render([1.0], 48000.0) }
test "b" { let _ = curve.render([2.0, 2.0], 48000.0) }
test "c" { let _ = curve.render([0.0], 48000.0) }
test "d" { let _ = curve.render([0.0, 0.0], 48000.0) }"#,
    );
    let opts = TestOptions {
        compare_c: true,
        edit_c: Some(|_, soft, src| {
            let at = src.find("onsa__test_write(&(uint32_t){0}").unwrap();
            src.insert_str(
                at,
                if soft {
                    "if (a0.ptr[0] == 1) out.ptr[0] = 9;\n"
                } else {
                    r#"
                if (a0.ptr[0] == 1) _Exit(4);
                if (a0.ptr[0] == 2) {
                    out.ptr[0] = 100;
                    out.ptr[1] = INFINITY;
                } else if (n == 1) out.ptr[0] = 2;
                "#
                },
            );
        }),
        ..Default::default()
    };
    let TestRun::Ran(r) = run_tests(&sources, &m, &opts).unwrap() else { panic!() };
    assert_eq!((r.failed(), r.compared), (2, Some(4)), "{r:?}");
    let stats = &r.stats["t.curve"];
    assert_eq!(stats.max_error, 1.);
    assert!((stats.db().unwrap() - 10. * 3f64.log10()).abs() < 1e-10);
}

#[test]
fn c_entries_are_init_and_process() {
    // Str is rejected before run_tests and a flow cannot allocate a Buf.
    // Use a written function that allocates as each entry in turn.
    let (sources, mut m) = lower(
        r#"flow gain(x: F32 at sample) -> F32 at sample { x }
fn alloc() uses {Alloc} { let _: Buf[F32] = Buf.filled(1, 1.0) }
test "a" { let _ = gain.render([1.0], 8.0) }
test "b" { alloc() }"#,
    );
    let alloc = onsa_core::FnId(m.fns.iter().position(|f| f.name == "t.alloc").unwrap() as u32);
    let opts = TestOptions {
        compare_c: true,
        filter: Some(r#""a""#.into()),
        edit_c: Some(|_, _, _| panic!("E0200 before cc")),
        ..Default::default()
    };
    let init = m.flows[0].fns.init;
    for entry in ["init", "process"] {
        if entry == "init" {
            m.flows[0].fns.init = alloc;
        } else {
            m.flows[0].fns.init = init;
            m.flows[0].fns.process = Some(alloc);
        }
        let TestRun::Unsupported(ds) = run_tests(&sources, &m, &opts).unwrap() else { panic!() };
        assert!(!ds.is_empty());
        assert!(ds.iter().all(|d| d.code == onsa_diag::Code::E0200 && sources.file(d.span.file).line_col(d.span.start).line == 2));
    }
}
