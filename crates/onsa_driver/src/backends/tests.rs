//! §11.6, §13.4, §15.2, §18.1. The observer sees only completed renders.
use super::Backends;
use crate::{Loaded, Origin, PackageInput, Purpose, TestOptions, TestRun, analyze_loaded, lower_evaluated, run_tests};
use std::{
    path::{Path, PathBuf},
    sync::Mutex,
};

fn lower(src: &str) -> (onsa_diag::SourceMap, onsa_core::Module) {
    lower_file("t.onsa", src)
}

fn lower_file(path: &str, src: &str) -> (onsa_diag::SourceMap, onsa_core::Module) {
    let mut l = Loaded::from_input(PackageInput::single_file(path, src)).unwrap();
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
@fp(relaxed)
flow both(x: F32 at sample) -> F32 at sample { exp(x) }
flow echo(m: U32 at event) -> U32 at event { Some(m) }
test "mixed" {
  check(3, gen.f32(2.0, 2.0), fn(x: F32) -> Bool {
    let o = gain.render([x], 48000.0)
    o.out[0] == 4.0
  })
  let _ = curve.render([0.5], 48000.0)
  let _ = both.render([1.0], 48000.0)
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
        backends: Some(Backends::All),
        edit_c: Some(|dir, soft, src| {
            BUILDS.lock().unwrap().push((dir.to_owned(), soft));
            for (name, checked, normal) in
                [("gain", true, false), ("curve", true, true), ("loose", false, true), ("both", false, true)]
            {
                let call = format!("t__{name}__process__guarded(state,");
                assert_eq!(src.contains(&call), if soft { checked } else { normal }, "{name} soft={soft}");
            }
            // If stdout leaks into the reply, an early terminator fails promptly
            // instead of making the reader wait for a spurious chunk length.
            src.insert_str(0, "#include <stdio.h>\n");
            let at = src.find("switch (flow) {").unwrap();
            src.insert_str(at, "fwrite(&(uint64_t){0}, 8, 1, stdout); fflush(stdout);\n");
        }),
        ..Default::default()
    };
    let run = |opts: &TestOptions| {
        let TestRun::Ran(r) = run_tests(&sources, &m, opts).unwrap() else { panic!() };
        r
    };
    let r = run(&opts);
    assert_eq!((r.failed(), r.compared), (0, Some(8)), "{r:?}");
    assert_eq!(r.stats.keys().collect::<Vec<_>>(), ["t.both", "t.curve", "t.loose"]);
    assert_eq!(r.wasm_stats.keys().collect::<Vec<_>>(), ["t.both", "t.loose"]);
    let builds = BUILDS.lock().unwrap();
    assert_eq!(builds.iter().map(|b| b.1).collect::<Vec<_>>(), [true, false]);
    assert!(builds.iter().all(|(dir, _)| !dir.exists()));
    opts.filter = Some("alone".into());
    opts.edit_c = Some(|_, _, _| panic!("no C for this selection"));
    assert_eq!(run(&opts).compared, Some(0));
    opts.backends = None;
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
    let mut opts = TestOptions { backends: Some(Backends::All), edit_c: Some(inject), ..Default::default() };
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
        backends: Some(Backends::All),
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
    assert!(r.render_text(&sources).contains("compared t.curve with the normal build: max error 1e0, 4.8 dB\n"));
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
        backends: Some(Backends::All),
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

#[test]
fn zero_outputs_need_both_initialization_and_writes() {
    let (sources, m) = lower(
        r#"flow z(x: F32 at sample) -> F32 at sample { prev~(x * 0.0, 0.0) }
test "z" { let _ = z.render([1.0, 2.0, 3.0], 48000.0) }"#,
    );
    let mut opts = TestOptions { backends: Some(Backends::All), ..Default::default() };
    let run = |opts: &TestOptions| {
        let TestRun::Ran(r) = run_tests(&sources, &m, opts).unwrap() else { panic!() };
        r
    };
    assert_eq!(run(&opts).failed(), 0);
    for (missing, index) in [("process", 0), ("sample", 1), ("init", 0)] {
        opts.edit_c = Some(match missing {
            "process" => |_, _, s| *s = s.replace("t__z__process__guarded(state, a0, out);", ""),
            "sample" => |_, _, s| *s = s.replace("output.ptr[i] = v;", "if (i != 1) output.ptr[i] = v;"),
            _ => |_, _, s| {
                // Leave the delay cell untouched but initialize the flags.
                let start = s.find("memset(&(*out)").unwrap();
                let end = start + s[start..].find('}').unwrap();
                s.replace_range(start..end, "out->_poisoned = false; out->_initialized = true;");
            },
        });
        let r = run(&opts);
        let msg = r.tests[0].message().expect(missing);
        assert!(msg.contains(&format!("out[{index}] is 0.0 in the interpreter and ")), "{missing}: {msg}");
    }
}

/// §13.4, §18.1, tools §4. One changed bit, also inside check, a non-finite
/// normal result from a nested flow, and a panic in C alone.
#[test]
fn backend_failure_reports() {
    use serde_json::{Value, json};
    const GAIN: &str = "pub flow gain(x: F32 at sample) -> F32 at sample { x }";
    const OUTER: &str = "@fp(relaxed) flow inner(x: F32 at sample) -> F32 at sample { x }
pub flow gain(x: F32 at sample) -> F32 at sample { inner~(x) }";
    const CALL: &str = "let _ = gain.render([1.0], 48000.0)";
    let property = format!("check(1, gen.u32(5, 5), fn(n: U32) -> Bool {{\n  {CALL}\n  n == 5\n}})");
    for case in ["bit", "check", "normal", "panic", "normal panic"] {
        let check = case == "check";
        let normal = case.starts_with("normal");
        let flow = if normal { OUTER } else { GAIN };
        let body = if check { &property } else { CALL };
        let src = format!(
            "use std.test.{{check, gen}}\n{flow}\ntest \"diff\" {{\n  {body}\n}}\ntest \"other\" {{ assert true }}"
        );
        let (sources, m) = lower_file("m.onsa", &src);
        let opts = TestOptions {
            backends: Some(Backends::All),
            fp: crate::platform("host").unwrap().fp_arch().fp_mode(case == "bit").unwrap(),
            edit_c: Some(match case {
                "normal" => |_, soft, s| {
                    assert!(!soft);
                    *s = s.replace("output.ptr[i] = v;", "output.ptr[i] = INFINITY;");
                },
                "panic" | "normal panic" => |_, _, s| {
                    let at = s.find("output.ptr[i] = v;").unwrap();
                    s.insert_str(at, "onsa__test_panic(\"only C\", \"m.onsa\", 2);");
                },
                _ => |_, _, s| *s = s.replace("output.ptr[i] = v;", "output.ptr[i] = 0x1.000002p0f;"),
            }),
            ..Default::default()
        };
        let TestRun::Ran(r) = run_tests(&sources, &m, &opts).unwrap() else { panic!() };
        let text = r.render_text(&sources);
        assert!(text.starts_with("test m \"diff\" failed at m.onsa:"), "{case}: {text}");
        assert!(text.contains("\ntest m \"other\" ok\n"));
        assert!(text.ends_with("1 passed, 1 failed, 1 compared\n"));
        assert_eq!(text.contains("    input: 5\n"), check);
        assert!(!text.contains("compared m.gain with the normal build"), "{case}: {text}");
        let build = if normal { "the normal build" } else { "the C" };
        assert!(text.contains(&format!("{build} of m.gain ")), "{case}: {text}");
        assert_eq!(text.contains("§15.5"), case == "bit");
        assert_eq!(text.contains("only C (m.onsa:2)"), case.ends_with("panic"));
        let doc: Value = serde_json::from_str(&r.render_json(&sources, &[])).unwrap();
        assert_eq!(doc["diagnostics"], json!([]));
        assert_eq!(doc["tests"][1], json!({"module":"m","name":"other","status":"ok"}));
        let t = &doc["tests"][0];
        assert_eq!(t["module"], "m");
        assert_eq!(t["name"], "diff");
        assert_eq!(t["status"], "failed");
        let f = &t["failure"];
        assert_eq!(f["kind"], "backend");
        assert_eq!(f["backend"], "c");
        assert_eq!(f["flow"], "m.gain");
        assert!(f["message"].is_string());
        assert_eq!(f["span"]["file"], "m.onsa");
        assert_eq!(f["span"]["line"], if check || normal { 5 } else { 4 });
        assert_eq!(f["calls"].as_array().unwrap().len(), usize::from(check));
        assert!(f.get("left").is_none() && f.get("right").is_none());
        assert_eq!(f.get("input"), check.then_some(&json!("5")));
        assert!(doc.get("compared").is_none() && doc.get("stats").is_none());
    }
}

#[test]
fn cannot_write_generated_source() {
    let (sources, m) = lower(ERRORS);
    let opts = TestOptions {
        backends: Some(Backends::All),
        edit_c: Some(|dir, _, _| std::fs::create_dir(dir.join("unit.c")).unwrap()),
        ..Default::default()
    };
    let TestRun::EnvironmentError(msg) = run_tests(&sources, &m, &opts).unwrap() else { panic!() };
    assert!(msg.contains("cannot write") && msg.contains("unit.c"));
}

#[test]
fn normal_build_without_a_ratio() {
    let mut report = crate::TestReport { compared: Some(2), ..Default::default() };
    report.stats.entry("m.empty".into()).or_default().other = true;
    report.stats.entry("m.silent".into()).or_default().max_error = 1.;
    let text = report.render_text(&onsa_diag::SourceMap::default());
    assert!(text.contains("m.empty with the normal build: no difference; other values differ\n"));
    assert!(text.contains("m.silent with the normal build: max error 1e0\n"));
}

#[test]
fn wasm_aggregate_ports() {
    let (sources, m) = lower(
        r#"pub struct Tap { n: I16, k: F64 }
pub struct Co { bypass: Bool, taps: [Tap; 2] }
flow mix(base: Tap at init, co: Co at param, bias: (I16, F64) at param, x: Tap at event) -> Tap at event {
  let (n, k) = bias
  if co.bypass { None } else {
    Some(Tap { n: base.n + 2 * co.taps[0].n + 3 * co.taps[1].n + 4 * n + 5 * x.n,
               k: base.k + 2.0 * co.taps[0].k + 3.0 * co.taps[1].k + 4.0 * k + 5.0 * x.k })
  }
}
test "mix" {
  let cfg = mix.Config { base: Tap { n: 2, k: 3.5 } }
  let co = Co { bypass: false, taps: [Tap { n: 4, k: 5.5 }, Tap { n: 6, k: 7.5 }] }
  let p = mix.Params { co: co, bias: (8, 9.5) }
  let r = mix.render(cfg, p, [mix.Event.x(1, Tap { n: 10, k: 11.5 })], 3, 48000.0)
  assert r.out.len() == 1
  let (pos, y) = r.out[0]
  assert pos == 1 && y.n == 110 && y.k == 132.5
}"#,
    );
    let opts = TestOptions { backends: Some(Backends::Wasm), ..Default::default() };
    let TestRun::Ran(r) = run_tests(&sources, &m, &opts).unwrap() else { panic!() };
    assert_eq!((r.failed(), r.compared), (0, Some(1)), "{r:?}");
}

#[test]
fn wasm_enum_port() {
    let (sources, m) = lower(
        r#"pub enum Shape { Off, On(U8) }
flow echo(x: Shape at event) -> Shape at event { Some(x) }
flow start(s: Shape at init, x: F32 at sample) -> F32 at sample { match s { Shape.On(_) => x, Shape.Off => 0.0 } }
test "enum" { let _ = echo.render([echo.Event.x(0, Shape.On(7))], 1, 48000.0) }
test "init" { let _ = start.render(start.Config { s: Shape.On(7) }, [1.0], 48000.0) }"#,
    );
    let opts = TestOptions { backends: Some(Backends::All), ..Default::default() };
    let TestRun::Unsupported(ds) = run_tests(&sources, &m, &opts).unwrap() else { panic!() };
    assert_eq!(ds.len(), 2, "{ds:?}");
    assert!(
        ds.iter()
            .all(|d| d.code == onsa_diag::Code::E0200 && d.notes.iter().any(|n| n.message.contains("--backends c")))
    );
}

#[test]
fn wasm_replies_and_restart() {
    let (sources, m) = lower(ERRORS);
    let run = |edit| {
        let opts = TestOptions { backends: Some(Backends::Wasm), edit_wasm: Some(edit), ..Default::default() };
        run_tests(&sources, &m, &opts)
    };
    let TestRun::Ran(r) = run(|js| {
        let at = js.find("if (status === 1)").unwrap();
        js.insert_str(
            at,
            r#"
            if (name.endsWith("_process")) {
                const x = result[0].readFloatLE();
                if (x === 1) result[0][0] ^= 1;
                if (x === 2) status = 1;
            }
        "#,
        );
    })
    .unwrap() else {
        panic!()
    };
    assert_eq!((r.failed(), r.compared), (3, Some(5)), "{r:?}");
    for (i, part) in ["out[0] is 1.0 in the interpreter and 1.0000001 in WASM", "panics"].iter().enumerate() {
        let f = r.tests[i].failure.as_ref().unwrap();
        assert!(f.message.contains(part), "{f:?}");
        let b = f.backend.as_ref().unwrap();
        assert_eq!((b.backend, b.flow.as_str()), ("wasm", "t.gain"));
    }
    assert!(r.tests[2].failure.is_none());
    let short = run(|js| {
        let at = js.find("const b = Buffer.concat([u32(payload.length)").unwrap();
        js.insert_str(at, "fs.writeSync(1, u32(4)); process.exit(0);");
    });
    assert!(short.unwrap_err().message.contains("host status"));
    // Before any test runs: a node that is too old or that stops is the environment's, a module it refuses ours.
    fn swap(js: &mut String, old: &str, new: &str) {
        assert!(js.contains(old));
        *js = js.replacen(old, new, 1);
    }
    type Edit = fn(&mut String);
    let cases: [(Edit, &str); 2] = [
        (|js| swap(js, "if (!WebAssembly.validate", "if (WebAssembly.validate"), "exception instructions"),
        (|js| swap(js, "fs.writeSync(1, Buffer.of(1));", "process.exit(3);"), "(exit status: 3)"),
    ];
    for (edit, part) in cases {
        let TestRun::EnvironmentError(msg) = run(edit).unwrap() else { panic!("{part}") };
        assert!(msg.contains(part), "{msg}");
    }
    let refused = run(|js| swap(js, "fs.readFileSync(process.argv[2])", "Buffer.of(0)"));
    assert!(refused.unwrap_err().message.contains("node refuses the .wasm"));
    let extra = run(|js| {
        let at = js.find("const payload = Buffer.concat(parts)").unwrap();
        js.insert_str(at, "parts.push(Buffer.alloc(1));");
    });
    assert!(extra.unwrap_err().message.contains("trailing render bytes"));
}
