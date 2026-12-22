//! One Node invocation per batch (host cases, scalar vectors).
use onsa_backend_wasm::Check;
use onsa_core::{
    Expr, ExprKind, IntKind, Module, Types,
    export::{self, ExportNames, PanicMode},
};
use onsa_driver::{Loaded, Purpose, analyze_loaded, lower_evaluated};
use onsa_tests::{
    case,
    host::{
        PATTERN, compare,
        plan::{self, Callee, Op, SeqPlan},
    },
    scalar::Scalar,
    vectors::{
        bind::{self, Shape},
        data::Data,
        item,
        judge::{self, Got, Verdict},
    },
};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    process::{Command, Stdio},
};

type Record = (i32, Vec<u8>, i32, u32);

// The C runtime's check messages (runtime/c/onsa__runtime.h). Explicit
// panic and assert messages are already in Core.
fn message(id: i32, messages: &[String]) -> &str {
    let checks = [
        (Check::Add, "integer overflow in `+`"),
        (Check::Sub, "integer overflow in `-`"),
        (Check::Mul, "integer overflow in `*`"),
        (Check::Div, "integer overflow in `/`"),
        (Check::Abs, "integer overflow in `abs`"),
        (Check::Neg, "integer overflow in negation"),
        (Check::Zero, "division by zero"),
        (Check::Shift, "shift amount exceeds the bit width"),
        (Check::Nan, "conversion of NaN to an integer"),
        (Check::Index, "index out of range"),
        (Check::Stack, "shadow stack overflow"),
        (Check::Range, "float out of range for the integer type"),
    ];
    match id {
        0 => panic!("missing panic message"),
        n if n > 0 => &messages[n as usize - 1],
        _ => checks.into_iter().find(|(k, _)| *k as i32 == id).unwrap().1,
    }
}

fn compare_step(p: &SeqPlan, k: usize, messages: &[String], rec: Record) {
    let (status, bytes, msg, line) = rec;
    let step = &p.steps[k];
    let label = format!("{}: {}", p.name, step.label(k));
    assert_eq!(bytes.len() + 4, plan::record_len(&step.op), "{label}");
    let mut errors = vec![];
    let record = compare::Record { status: Some(status), payload: &bytes };
    assert!(compare::step(p, k, &record, &mut errors) > 0, "{label}");
    assert!(errors.is_empty(), "{label}: {errors:?}");
    if status == 1 {
        assert!(bytes.iter().all(|&b| b == PATTERN), "{label}: wrote result on panic");
    }
    if step.expects_panic() {
        assert_eq!(status, 1, "{label}");
        let got = message(msg, messages);
        assert!(compare::matches_panic(step, got, &line.to_string()), "{label}: {got} at line {line}");
    }
}

#[test]
fn wasm() {
    onsa_diag::stack::run(run);
}

fn exports(m: &Module, loaded: &Loaded, analyzed: &onsa_driver::Analyzed) -> export::ExportPlan {
    let prefix = loaded.manifest().unwrap().export.value.prefix.as_ref().map(|p| p.value.as_str());
    let mut ds = vec![];
    let names = ExportNames::checked(&analyzed.analysis, prefix, false, &mut ds);
    assert!(ds.is_empty(), "{ds:?}");
    export::plan(m, PanicMode::Poison, names)
}

fn run() {
    let (cases, errors) = case::collect_files(&case::repo_root(), &|path| path.starts_with("tests/spec/host/wasm_"));
    assert!(errors.is_empty(), "{errors:?}");
    let mut batch = vec![];
    let mut expected = vec![];
    let mut count = 0;
    let mut boundary_checks = 0;
    for case in cases {
        let setup = case.setup.unwrap();
        let mut loaded = Loaded::from_input(setup.input).unwrap();
        assert!(loaded.manifest_diagnostics().is_empty(), "{:?}", loaded.manifest_diagnostics());
        let analyzed = analyze_loaded(&mut loaded).unwrap();
        assert!(analyzed.diagnostics.is_empty(), "{:?}", analyzed.diagnostics);
        // Check already lowers for Target::UNSELECTED (four-byte pointers).
        let m = lower_evaluated(&analyzed, Purpose::Check).unwrap();
        assert_eq!(m.layouts().target.ptr, 4);
        let manifest = loaded.manifest().unwrap();
        let mut exports = exports(&m, &loaded, &analyzed);
        // Until U6, check each deferred entry still hits exactly the named shape.
        let (shape, names): (_, &[&str]) = if case.path.ends_with("/wasm_place.onsa") {
            ("Alias", &["wasm_place.nested", "wasm_place.inouts", "wasm_place.deep_frames"])
        } else if case.path.ends_with("/wasm_build.onsa") {
            (
                "Exits",
                &[
                    "wasm_build.results",
                    "wasm_build.options",
                    "wasm_build.shapes",
                    "wasm_build.grades",
                    "wasm_build.many_variants",
                ],
            )
        } else {
            ("", &[])
        };
        let mut pending = BTreeSet::new();
        for &name in names {
            let mut one = self::exports(&m, &loaded, &analyzed);
            one.fns.retain(|e| m.fn_(e.fn_).name == name);
            assert_eq!(one.fns.len(), 1, "{name}");
            let (_, got) = onsa_backend_wasm::emit(&m, &one, &loaded.sources)
                .expect_err("remove the supported entry from the U6 list");
            assert_eq!(got, shape, "{name}");
            pending.insert(name);
        }
        exports.fns.retain(|e| !pending.contains(m.fn_(e.fn_).name.as_str()));
        let bytes = onsa_backend_wasm::emit(&m, &exports, &loaded.sources).unwrap_or_else(|(at, shape)| {
            panic!("{}:{}: unsupported {shape}", case.path, loaded.sources.file(at.file).line_col(at.start).line)
        });
        let mut calls = vec![];
        let mut plans = vec![];
        for s in setup.test.host.iter().filter(|s| s.fn_.is_some()) {
            assert!(manifest.targets.contains_key(&s.target), "{}: {}", case.path, s.target);
            let p = plan::plan(s, &m).unwrap();
            let Callee::Fn(f) = &p.callee else { unreachable!() };
            if pending.remove(f.as_str()) {
                continue;
            }
            let export = exports.fns.iter().find(|e| &m.fn_(e.fn_).name == f).unwrap();
            assert!(!p.steps.is_empty(), "{}: no steps", p.name);
            for step in &p.steps {
                let Op::Fn { args, ret, .. } = &step.op else { unreachable!() };
                let args: Vec<_> = args
                    .iter()
                    .map(|arg| {
                        assert!(!arg.span);
                        let v = &arg.values[0];
                        use onsa_interp::Value;
                        match v {
                            Value::Bool(b) => return json!(u8::from(*b)),
                            Value::Char(c) => return json!(*c as u32),
                            Value::F32(x) => return json!(x.to_le_bytes()),
                            Value::F64(x) => return json!(x.to_le_bytes()),
                            _ => {}
                        }
                        let n = v.to_i128().unwrap();
                        if arg.scalar.size() == 8 { json!(n.to_string()) } else { json!(n as i64) }
                    })
                    .collect();
                calls.push(json!({"name":export.symbol,"args":args,"size":ret.map_or(0,|t|t.size())}));
            }
            plans.push(p);
        }
        assert!(pending.is_empty(), "{pending:?}");
        let extra = case.path.ends_with("/wasm_int_args.onsa");
        if extra {
            // S-1486 (4), provisional. The host TOML only accepts in-range arguments and signed i64.
            calls.push(json!({"name":"wia_total","args":[255,300,65535,65537],"size":4}));
            calls.push(json!({"name":"wia_flip","args":[u64::MAX.to_string()],"size":8}));
            boundary_checks += 1;
        }
        let boolean = case.path.ends_with("/wasm_int32_gaps.onsa");
        if boolean {
            calls.push(json!({"name":"wig_either","args":[0,2],"size":1}));
            boundary_checks += 1;
        }
        assert!(!calls.is_empty(), "{}: no function steps", case.path);
        count += calls.len();
        batch.push(json!({"bytes":bytes,"calls":calls,"pattern":PATTERN}));
        expected.push((m.messages, plans, extra, boolean));
    }
    assert!(count > 0, "no WASM host steps");
    assert_eq!(boundary_checks, 2);
    let output = node(include_str!("../src/wasm.js"), &batch);
    let records: Vec<Record> = serde_json::from_slice(&output).unwrap();
    assert_eq!(records.len(), count);
    let mut records = records.into_iter();
    for (messages, plans, extra, boolean) in expected {
        for p in plans {
            for k in 0..p.steps.len() {
                compare_step(&p, k, &messages, records.next().unwrap());
            }
        }
        if boolean {
            assert_eq!(records.next().unwrap(), (0, vec![1], 0, 0));
        }
        if extra {
            assert_eq!(records.next().unwrap(), (0, 43_i32.to_le_bytes().to_vec(), 0, 0));
            assert_eq!(records.next().unwrap(), (0, (u64::MAX - 3).to_le_bytes().to_vec(), 0, 0));
        }
    }
}

fn node(script: &str, batch: &impl serde::Serialize) -> Vec<u8> {
    let mut node = Command::new("node")
        .args(["-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("install Node.js and put node on PATH");
    node.stdin.take().unwrap().write_all(&serde_json::to_vec(batch).unwrap()).unwrap();
    let output = node.wait_with_output().unwrap();
    assert!(output.status.success(), "node: {}", output.status);
    output.stdout
}

#[test]
fn scalar_vectors_and_every_operation_of_a_narrow_type_converts_back_to_it() {
    onsa_diag::stack::run(vectors);
}

// A narrow store would hide high bits. Run the same operations with an
// outer lossless cast, so the entire local is observable (design/04-core).
fn widen_results(m: &mut Module, plan: &mut export::ExportPlan) {
    plan.fns.retain_mut(|e| {
        let f = &mut m.fns[e.fn_.0 as usize];
        if !matches!(m.tys.kind(f.ret), onsa_core::TyKind::Int(k) if k.bits() < 32) {
            return false;
        }
        let result = &mut f.body.as_mut().unwrap().value;
        let x = result.take().unwrap();
        f.ret = Types::int(IntKind::I32);
        *result = Some(Box::new(Expr::new(f.ret, x.span, ExprKind::Cast(x))));
        e.ret = Some(f.ret);
        true
    });
    assert!(!plan.fns.is_empty());
}

fn vectors() {
    let root = case::repo_root();
    let data = Data::load(&root).unwrap();
    let fixture = item::load_fixture(&root, "scalar").unwrap();
    let mut m = lower_evaluated(&fixture.analyzed, Purpose::Check).unwrap();
    let mut plan = exports(&m, &fixture.loaded, &fixture.analyzed);
    let sources = &fixture.loaded.sources;
    let bound = bind::bind(&data, "scalar", &m, &fixture.exported).unwrap();
    let symbols: BTreeMap<_, _> = plan.fns.iter().map(|f| (&m.fn_(f.fn_).name, &f.symbol)).collect();
    let symbol = |id: usize| symbols[&bound.callees[id].name].clone();
    let plans = bind::plan(&data, &bound).unwrap();
    assert!(!plans.is_empty());
    assert_eq!(plans.len(), data.rows.len());
    let mut calls = vec![];
    for group in plans.chunk_by(|a, b| a.op == b.op) {
        let i = group[0].op;
        let (name, some) = match group[0].shape {
            Shape::Plain(id) => (symbol(id), None),
            Shape::Opt { some, val } => (symbol(val), Some(symbol(some))),
        };
        let ty = data.types_of(i);
        let types: Vec<_> = ty.args.iter().map(|s| (s.size() == 8, matches!(s, Scalar::F32 | Scalar::F64))).collect();
        let rows: Vec<_> = group.iter().map(|p| &data.rows[p.row].args).collect();
        let narrow = match ty.ret {
            Scalar::Int(k) if k.bits() < 32 => Some(k.signed()),
            _ => None,
        };
        calls.push((name, types, ty.ret.size(), rows, narrow, some));
    }
    assert_eq!(calls.len(), data.ops.len());
    let bytes = onsa_backend_wasm::emit(&m, &plan, sources).unwrap();
    widen_results(&mut m, &mut plan);
    let widened = onsa_backend_wasm::emit(&m, &plan, sources).unwrap();
    let output = node(include_str!("../src/vectors/wasm.js"), &(bytes, widened, calls));
    let mut records = output.as_slice();
    for p in &plans {
        let op = &data.ops[p.op];
        let ret = data.types_of(p.op).ret;
        let (record, rest) = records.split_at(1 + ret.size());
        records = rest;
        let got = match (record[0], p.shape) {
            (0, Shape::Plain(_)) => vec![Got::Value(ret.read(&record[1..]).unwrap())],
            (1, _) => vec![Got::Panic(String::new())],
            (2, Shape::Opt { .. }) => vec![Got::Value(onsa_interp::Value::Bool(false))],
            (3, Shape::Opt { .. }) => {
                vec![Got::Value(onsa_interp::Value::Bool(true)), Got::Value(ret.read(&record[1..]).unwrap())]
            }
            s => panic!("{}: status {s:?}", op.id),
        };
        assert_eq!(judge::judge(p, &got), Verdict::Pass, "{}: {:?}", op.id, data.rows[p.row]);
    }
    assert!(records.is_empty());
}

fn fixture(source: &str) -> (Loaded, Module, export::ExportPlan) {
    let header = r#"// onsa.toml
// [package]
// name = "m"
// edition = "2026"
// [export]
// prefix = "w_"
// [test]
// spec = ["§3.5", "§5.2", "§12.5", "§14.4"]

"#;
    let text = format!("{header}{source}");

    let frag = onsa_tests::fragment::parse(&text).unwrap().unwrap();
    let input = onsa_driver::PackageInput {
        manifest: frag.manifest_source("m.onsa"),
        files: vec![onsa_driver::SourceFile { path: "m.onsa".into(), text }],
        ..Default::default()
    };
    let mut loaded = Loaded::from_input(input).unwrap();
    let analyzed = analyze_loaded(&mut loaded).unwrap();
    assert!(analyzed.diagnostics.is_empty(), "{:?}", analyzed.diagnostics);
    let m = lower_evaluated(&analyzed, Purpose::Check).unwrap();
    let plan = exports(&m, &loaded, &analyzed);
    (loaded, m, plan)
}

#[test]
fn parameter_limit_includes_out() {
    onsa_diag::stack::run(|| {
        for n in [999, 1000, 1001] {
            let args = (0..n).map(|i| format!("p{i}: I32")).collect::<Vec<_>>().join(", ");
            let (loaded, m, plan) = fixture(&format!("@export\npub fn f({args}) -> I32 {{ p0 }}\n"));
            let emit = || onsa_backend_wasm::emit(&m, &plan, &loaded.sources);
            if n == 999 {
                emit().unwrap();
            } else {
                let err = std::panic::catch_unwind(emit).unwrap_err();
                let bug = err.downcast::<onsa_diag::internal::InternalBug>().unwrap();
                assert_eq!(bug.span, Some(m.fn_(plan.fns[0].fn_).span));
                assert!(bug.message.contains("1001"), "{}", bug.message);
            }
        }
    });
}

// WASM only. Each recursive call reserves 1 MiB before it writes anything.
// At 4096 frames an unchecked 32-bit stack pointer wraps back to the data.
#[test]
fn shadow_stack() {
    onsa_diag::stack::run(|| {
        let (loaded, m, plan) = fixture(
            r#"const TABLE: [U32; 2] = [17, 19]
@export
pub fn deep(n: U32, i: U32) -> U32 {
  var r: U32 = 90
  if n > 0 {
    r = deep(n - 1, i)
  }
  let pad: [U32; 262144] = [r; 262144]
  pad[i] + TABLE[i]
}

fn bump(inout x: I16) -> I16 {
  x = x + 1
  x
}

fn read(xs: [I16; 3]) -> I16 {
  xs[2]
}

@export
pub fn once() -> I16 {
  var x: I16 = 3
  let xs = [bump(inout x); 3]
  read(xs) + x
}
"#,
        );
        let bytes = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        let span = m.fn_(plan.fns.iter().find(|f| f.symbol == "w_deep").unwrap().fn_).span;
        let line = loaded.sources.file(span.file).line_col(span.start).line;
        let batch = json!([{"bytes":bytes,"pattern":PATTERN,"calls":[
            {"name":"w_deep","args":[4095,0],"size":4},
            {"name":"w_deep","args":[0,1],"size":4},
            {"name":"w_once","args":[],"size":2}
        ]}]);
        let records: Vec<Record> = serde_json::from_slice(&node(include_str!("../src/wasm.js"), &batch)).unwrap();
        assert_eq!(
            records,
            [
                (1, vec![PATTERN; 4], Check::Stack as i32, line),
                (0, 109u32.to_le_bytes().to_vec(), 0, 0),
                (0, 8i16.to_le_bytes().to_vec(), 0, 0),
            ]
        );
    });
}

#[test]
fn init_result_starts_at_zero() {
    onsa_diag::stack::run(|| {
        let (loaded, mut m, plan) = fixture(
            r#"fn init() -> (U32, U32) {
  var x: (U32, U32) = (1, 2)
  x.1 = 7
  x
}

@export
pub fn probe() -> U32 {
  let p = init()
  p.0 + p.1
}
"#,
        );
        // Model flow init. Only the second field is written, in dirty memory.
        let f = m.fns.iter_mut().find(|f| f.name == "m.init").unwrap();
        let r = f.ret_local.as_mut().unwrap();
        assert_eq!(r.by, onsa_core::ResultBy::Let);
        let body = f.body.as_mut().unwrap();
        assert!(matches!(body.stmts.remove(0).kind, onsa_core::StmtKind::Let(l, _) if l == r.local));
        r.by = onsa_core::ResultBy::Fields;
        let bytes = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        let batch = json!([{"bytes":bytes,"pattern":PATTERN,"calls":[{"name":"w_probe","args":[],"size":4}]}]);
        let records: Vec<Record> = serde_json::from_slice(&node(include_str!("../src/wasm.js"), &batch)).unwrap();
        assert_eq!(records, [(0, 7u32.to_le_bytes().to_vec(), 0, 0)]);
    });
}

#[test]
fn wide_tag_and_sparse_switch() {
    onsa_diag::stack::run(|| {
        let variants = (0..256).map(|i| format!("V{i}, ")).collect::<String>();
        let (loaded, m, plan) = fixture(&format!(
            r#"enum E {{ {variants} Last(U8, I64), }}

fn read(e: E) -> I64 {{
  match e {{
    E.Last(a, b) => (a as I64) + b,
    E.V0 => 10,
    E.V2 => 20,
    _ => 30,
  }}
}}

@export
pub fn tags(v: I64) -> I64 {{
  read(E.Last(5, v)) + read(E.V0) * 100 + read(E.V2) * 10000 + read(E.V255) * 1000000
}}
"#
        ));
        let bytes = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        let batch = json!([{"bytes":bytes,"pattern":PATTERN,"calls":[{"name":"w_tags","args":["37"],"size":8}]}]);
        let records: Vec<Record> = serde_json::from_slice(&node(include_str!("../src/wasm.js"), &batch)).unwrap();
        assert_eq!(records, [(0, 30201042i64.to_le_bytes().to_vec(), 0, 0)]);
    });
}
