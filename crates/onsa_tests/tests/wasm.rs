//! One Node invocation per batch (host cases, scalar vectors).
use onsa_core::prims::Check;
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
        data::{Data, Expect},
        item,
        judge::{self, Got, Verdict},
    },
};
use serde_json::json;
use std::{
    collections::BTreeMap,
    io::Write,
    process::{Command, Stdio},
};

type Record = (i32, Vec<u8>, String, u32);

fn compare_step(p: &SeqPlan, k: usize, rec: Record) {
    let (status, bytes, msg, line) = rec;
    let step = &p.steps[k];
    let label = format!("{}: {}", p.name, step.label(k));
    assert_eq!(bytes.len() + 4, plan::record_len(&step.op), "{label}");
    let mut errors = vec![];
    let record = compare::Record { status: (!matches!(step.op, Op::Reset)).then_some(status), payload: &bytes };
    let n = compare::step(p, k, &record, &mut errors);
    if matches!(step.op, Op::Reset) {
        assert_eq!(status, 0, "{label}");
    } else {
        assert!(n > 0, "{label}");
    }
    assert!(errors.is_empty(), "{label}: {errors:?}");
    if status == 1 && matches!(step.op, Op::Fn { .. }) {
        assert!(bytes.iter().all(|&b| b == PATTERN), "{label}: wrote result on panic");
    }
    if step.expects_panic() {
        assert_eq!(status, 1, "{label}");
        let got = msg.as_str();
        assert_ne!(line, 0, "{label}: missing panic record");
        assert!(compare::matches_panic(step, got, &line.to_string()), "{label}: {got} at line {line}");
    }
}

#[test]
fn wasm() {
    onsa_diag::stack::run(run);
}

#[path = "homes/generated.rs"]
mod generated;

// §5.1–5.4, §11.4, §11.6, §12.7. Run both generated packages in one Node batch.
#[test]
fn generated_homes() {
    use generated::*;
    onsa_diag::stack::run(|| {
        let inputs = [("copies", program()), ("rings", source())];
        let cases = inputs.into_iter().map(|(name, text)| {
            let mut frag = onsa_tests::fragment::parse(&text).unwrap().unwrap();
            let path = format!("{name}.onsa");
            let input = onsa_driver::PackageInput {
                manifest: frag.manifest_source(&path),
                files: vec![onsa_driver::SourceFile { path: path.clone(), text }],
                ..Default::default()
            };
            let mut loaded = Loaded::from_input(input.clone()).unwrap();
            let analyzed = analyze_loaded(&mut loaded).unwrap();
            assert!(analyzed.diagnostics.is_empty(), "{:?}", analyzed.diagnostics);
            let m = lower_evaluated(&analyzed, Purpose::Test).unwrap();
            let it = onsa_interp::Interp::new(&m);
            if name == "copies" {
                copy_results(&it, &mut frag.test.host, None);
            } else {
                for pair in frag.test.host.chunks_exact_mut(2) {
                    let want = samples(&it, &pair[1]);
                    assert!(!want.is_empty());
                    for seq in pair {
                        set_samples(seq, &want);
                    }
                }
            }
            let setup = Ok(case::Setup { input, test: frag.test });
            case::Case { path, kind: case::CaseKind::File, name: name.into(), setup }
        });
        let (builds, sequences, _, _, skipped, _, _) = run_batch(cases);
        assert!(skipped.is_empty());
        assert_eq!((builds, sequences), (2, CASES + TUPLES.len() + 2 * ROWS.len()));
    });
}

fn exports(m: &Module, loaded: &Loaded, analyzed: &onsa_driver::Analyzed) -> export::ExportPlan {
    let prefix = loaded.manifest().unwrap().export.value.prefix.as_ref().map(|p| p.value.as_str());
    let mut ds = vec![];
    let names = ExportNames::checked(&analyzed.analysis, prefix, false, &mut ds);
    assert!(ds.is_empty(), "{ds:?}");
    export::plan(m, PanicMode::Poison, names)
}

fn run() {
    let root = case::repo_root();
    let (paths, errors) = case::host_paths(&root);
    assert!(errors.is_empty(), "{errors:?}");
    let list = onsa_tests::pending::Pending::load(&root).unwrap();
    let held = std::sync::atomic::AtomicUsize::new(0);
    let paths = std::sync::Mutex::new(paths.into_iter());
    let groups = onsa_tests::single_files::on_stacks(3, |_| {
        run_batch(std::iter::from_fn(|| {
            loop {
                let case = paths.lock().unwrap().next()?.read(&root);
                let hosts = |c: &case::Case| c.setup.as_ref().map_or(0, |s| s.test.host.len());
                let before = hosts(&case);
                let case = case::unlisted(&list, case);
                held.fetch_add(before - case.as_ref().map_or(0, hosts), std::sync::atomic::Ordering::Relaxed);
                if case.is_some() {
                    return case;
                }
            }
        }))
    });
    let mut skipped = BTreeMap::new();
    let (mut packages, mut sequences, mut steps, mut boundary_checks) = (0, 0, 0, 0);
    let (mut flows, mut flow_steps) = (0, 0);
    for (n, s, k, b, counts, f, g) in groups {
        flows += f;
        flow_steps += g;
        packages += n;
        sequences += s;
        steps += k;
        boundary_checks += b;
        for (reason, (n, k)) in counts {
            let (total, steps) = skipped.entry(reason).or_insert((0, 0));
            *total += n;
            *steps += k;
        }
    }
    assert_eq!((flows, flow_steps), (748, 2712));
    assert!(sequences > flows, "no WASM function steps");
    // M11-05 U4a: the C host case becomes active before WASM supports its Params.
    if list.get(onsa_tests::pending::Kind::TestCase, "tests/host/knob_params_c.onsa").is_none() {
        assert_eq!(skipped.remove(&(true, "grouped knobs")), Some((1, 6)));
    }
    assert_eq!(
        skipped,
        BTreeMap::from([
            ((false, "panic"), (54, 215)),
            ((false, "strict-ftz"), (3, 3)),
            ((true, "panic"), (2, 4)),
            ((true, "strict-ftz"), (3, 6)),
        ])
    );
    assert_eq!(boundary_checks, 2);
    eprintln!(
        "{packages} builds {sequences} sequences {} steps, including {flows} flows / {flow_steps} steps, skipped {skipped:?}, \
         pending {} sequences",
        steps - 3,
        held.into_inner()
    );
}

type Skips = BTreeMap<(bool, &'static str), (usize, usize)>;

fn run_batch(cases: impl Iterator<Item = case::Case>) -> (usize, usize, usize, usize, Skips, usize, usize) {
    let mut batch = vec![];
    let mut expected = vec![];
    let mut count = 0;
    let mut boundary_checks = 0;
    let mut skipped = BTreeMap::new();
    let mut sequences = 0;
    for case in cases {
        let setup = case.setup.unwrap();
        let hosts = setup.test.host.iter();
        let mut loaded = Loaded::from_input(setup.input).unwrap();
        let hosts: Vec<_> = hosts
            .filter(|s| {
                let t = onsa_driver::resolve_target(&loaded, &s.target).unwrap().settings;
                let reason = if !t.platform.hosted {
                    "no OS"
                } else if t.panic != PanicMode::Poison {
                    "panic"
                } else if t.fp_ftz {
                    "strict-ftz"
                } else {
                    return true;
                };
                let (n, steps) = skipped.entry((s.flow.is_some(), reason)).or_insert((0, 0));
                *n += 1;
                *steps += s.steps.len();
                false
            })
            .collect();
        if hosts.is_empty() {
            continue;
        }

        assert!(loaded.manifest_diagnostics().is_empty(), "{:?}", loaded.manifest_diagnostics());
        let analyzed = analyze_loaded(&mut loaded).unwrap();
        assert!(analyzed.diagnostics.is_empty(), "{:?}", analyzed.diagnostics);
        for target in hosts.iter().map(|s| &s.target).collect::<std::collections::BTreeSet<_>>() {
            let mut hosts: Vec<_> = hosts.iter().copied().filter(|s| &s.target == target).collect();
            let settings = onsa_driver::resolve_target(&loaded, target).unwrap().settings;
            let m = onsa_tests::conformance::lower_wasm(&analyzed, settings).unwrap();
            assert_eq!(m.layouts().target.ptr, 4);
            let mut exports = exports(&m, &loaded, &analyzed);

            // The test emitter bypasses the build diagnostic for unsupported knobs.
            hosts.retain(|s| {
                if exports.flows.iter().any(|e| s.flow.as_ref() == Some(&m.flows[e.flow].name) && e.grouped()) {
                    let (n, steps) = skipped.entry((true, "grouped knobs")).or_insert((0, 0));
                    *n += 1;
                    *steps += s.steps.len();
                    return false;
                }
                true
            });
            if hosts.is_empty() {
                continue;
            }
            exports.flows.retain(|e| hosts.iter().any(|s| s.flow.as_ref() == Some(&m.flows[e.flow].name)));
            exports.fns.retain(|e| hosts.iter().any(|s| s.fn_.as_ref() == Some(&m.fn_(e.fn_).name)));
            let bytes = onsa_driver::guard(|| onsa_backend_wasm::emit_for_test(&m, &exports, &loaded.sources))
                .unwrap_or_else(|e| panic!("{}: {}", case.path, e.render(&loaded.sources)))
                .unwrap_or_else(|e| panic!("{}: {e:?}", case.path));
            let mut calls = vec![];
            let mut plans = vec![];
            for s in hosts {
                let p = plan::plan(s, &m).unwrap();
                let f = match &p.callee {
                    Callee::Flow(name) => {
                        calls.push(flow_calls(name, &p));
                        plans.push(p);
                        continue;
                    }
                    Callee::Fn(f) => f,
                };
                let export = exports.fns.iter().find(|e| &m.fn_(e.fn_).name == f).unwrap();
                assert!(!p.steps.is_empty(), "{}: no steps", p.name);
                for step in &p.steps {
                    let Op::Fn { args, ret, .. } = &step.op else { unreachable!() };
                    let args: Vec<_> = args
                        .iter()
                        .map(|arg| {
                            if arg.span {
                                let mut bytes = vec![];
                                for v in &arg.values {
                                    arg.scalar.bytes(v, &mut bytes);
                                }
                                return json!({"bytes":bytes,"len":arg.values.len()});
                            }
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
            sequences += plans.len();
            let extra = case.path.ends_with("/wasm_int_args.onsa");
            if extra {
                // S-1486 (4). The host TOML only accepts in-range arguments and signed i64.
                calls.push(json!({"name":"wia_total","args":[255,300,65535,65537],"size":4}));
                calls.push(json!({"name":"wia_flip","args":[u64::MAX.to_string()],"size":8}));
            }
            let boolean = case.path.ends_with("/wasm_int32_gaps.onsa");
            if boolean {
                calls.push(json!({"name":"wig_either","args":[0,2],"size":1}));
            }
            assert!(!calls.is_empty(), "{}: no host steps", case.path);
            count += plans.iter().map(|p| p.steps.len()).sum::<usize>() + usize::from(boolean) + 2 * usize::from(extra);
            boundary_checks += usize::from(extra) + usize::from(boolean);
            batch.push(json!({"bytes":bytes,"calls":calls,"pattern":PATTERN}));
            expected.push((plans, extra, boolean));
        }
    }
    let output = node(HOST, &batch);
    let records: Vec<Record> = serde_json::from_slice(&output).unwrap();
    assert_eq!(records.len(), count);
    let mut records = records.into_iter();
    let (mut flows, mut flow_steps) = (0, 0);
    for (plans, extra, boolean) in expected {
        for p in plans {
            if matches!(p.callee, Callee::Flow(_)) {
                flows += 1;
                flow_steps += p.steps.len();
            }
            for k in 0..p.steps.len() {
                compare_step(&p, k, records.next().unwrap());
            }
        }
        if boolean {
            assert_eq!(records.next().unwrap(), (0, vec![1], String::new(), 0));
        }
        if extra {
            assert_eq!(records.next().unwrap(), (0, 43_i32.to_le_bytes().to_vec(), String::new(), 0));
            assert_eq!(records.next().unwrap(), (0, (u64::MAX - 3).to_le_bytes().to_vec(), String::new(), 0));
        }
    }
    (batch.len(), sequences, count, boundary_checks, skipped, flows, flow_steps)
}

const HOST: &str = concat!(include_str!("../../../runtime/js/onsa_test_host.js"), "\n", include_str!("../src/wasm.js"));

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

fn vector_check(id: &str, kind: &str) -> Check {
    match (id.split_once('.').unwrap().1, kind) {
        ("add", "overflow") => Check::Add,
        ("sub", "overflow") => Check::Sub,
        ("mul", "overflow") => Check::Mul,
        ("div" | "div_euclid", "overflow") => Check::Div,
        ("abs", "overflow") => Check::Abs,
        ("neg", "overflow") => Check::Neg,
        (_, "div-zero") => Check::Zero,
        (_, "shift") => Check::Shift,
        (_, "nan") => Check::Nan,
        (_, "range") => Check::Range,
        _ => panic!("{id}: unknown panic:{kind}"),
    }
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
    let split = output.iter().position(|&b| b == b'\n').unwrap();
    let messages: Vec<String> = serde_json::from_slice(&output[..split]).unwrap();
    let mut records = &output[split + 1..];
    for p in &plans {
        let op = &data.ops[p.op];
        let ret = data.types_of(p.op).ret;
        let (record, rest) = records.split_at(5 + ret.size());
        records = rest;
        let got = match (record[0], p.shape) {
            (0, Shape::Plain(_)) => vec![Got::Value(ret.read(&record[5..]).unwrap())],
            (1, _) => {
                let row = &data.rows[p.row];
                let Expect::Panic(kind) = &row.expect else { panic!("{}: unexpected panic {row:?}", op.id) };
                let id = i32::from_le_bytes(record[1..5].try_into().unwrap());
                let want = vector_check(&op.id, kind).message();
                let got = messages[id as usize].as_str();
                assert_eq!(got, want, "{}: {row:?}", op.id);
                vec![Got::Panic(got.into())]
            }
            (2, Shape::Opt { .. }) => vec![Got::Value(onsa_interp::Value::Bool(false))],
            (3, Shape::Opt { .. }) => {
                vec![Got::Value(onsa_interp::Value::Bool(true)), Got::Value(ret.read(&record[5..]).unwrap())]
            }
            s => panic!("{}: status {s:?}", op.id),
        };
        assert_eq!(judge::judge(p, &got), Verdict::Pass, "{}: {:?}", op.id, data.rows[p.row]);
    }
    assert!(records.is_empty());
}

fn fixture(source: &str) -> (Loaded, Module, export::ExportPlan) {
    target_fixture(source, "")
}

fn target_fixture(source: &str, settings: &str) -> (Loaded, Module, export::ExportPlan) {
    let header = r#"// onsa.toml
// [package]
// name = "m"
// edition = "2026"
// [export]
// prefix = "w_"
// [targets.host]
// kind = "source"
// lang = "c"
// platform = "host"
// provides = []
// [test]
// spec = ["§3.5", "§5.2", "§9.2", "§11.6", "§11.7", "§12.4", "§12.5", "§14.2", "§14.4"]

"#;
    let header = header.replace("// [test]", &format!("{settings}// [test]"));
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
    let settings = onsa_driver::resolve_target(&loaded, "host").unwrap().settings;
    let m = onsa_tests::conformance::lower_wasm(&analyzed, settings).unwrap();
    let plan = exports(&m, &loaded, &analyzed);
    (loaded, m, plan)
}

fn public_wasm(mut loaded: Loaded) -> Vec<u8> {
    let analyzed = analyze_loaded(&mut loaded).unwrap();
    assert!(analyzed.diagnostics.is_empty(), "{:?}", analyzed.diagnostics);
    let settings = onsa_driver::resolve_target(&loaded, "host").unwrap().settings;
    let m = onsa_tests::conformance::lower_wasm(&analyzed, settings).unwrap();
    let plan = exports(&m, &loaded, &analyzed);
    assert!(!plan.flows.is_empty() || !plan.fns.is_empty());
    onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap()
}

#[test]
fn wasm_section() {
    onsa_diag::stack::run(|| {
        let dir = case::repo_root().join("crates/onsa_tests/tests/data/wasm_section");
        let mut batch = vec![];
        for name in ["events", "fns", "io", "params", "state"] {
            let path = dir.join(name);
            let bytes = public_wasm(onsa_driver::load(Some(&path)).unwrap());
            let expected = std::fs::read_to_string(path.join("expected.json")).unwrap();
            batch.push(json!({"bytes":bytes,"expected":expected}));
        }
        node(include_str!("../src/wasm_flow.js"), &batch);
    });
}

// §11.6, §11.11. Read the payload itself for a constant and a runtime event.
#[test]
fn event_payloads() {
    onsa_diag::stack::run(|| {
        let (loaded, m, plan) = fixture(
            r#"flow pair(a: () at event, b: F64 at event) -> F64 at sample {
  b at sample
}
const FIRST: pair.Event = pair.Event.b(0, 1.25)
@export
pub fn sum(v: F64) -> F64 {
  var st = pair.init(8.0)
  var out: [F64; 2] = [0.0; 2]
  let events: [pair.Event; 2] = [FIRST, pair.Event.b(1, v)]
  pair.process(inout st, events, inout out)
  out[0] + out[1]
}
"#,
        );
        let bytes = onsa_backend_wasm::emit_for_test(&m, &plan, &loaded.sources).unwrap();
        let batch = json!([{"bytes":bytes, "pattern":PATTERN,"calls":[{"name":"w_sum","args":[2.5],"size":8}]}]);
        let records: Vec<Record> = serde_json::from_slice(&node(HOST, &batch)).unwrap();
        assert_eq!(records, [(0, 3.75f64.to_le_bytes().to_vec(), String::new(), 0)]);
    });
}

#[test]
fn constant_calls() {
    onsa_diag::stack::run(|| {
        let (mut cases, errors) = case::collect_files(&case::repo_root(), &|s| s.ends_with("/flow_const_calls_c.onsa"));
        assert!(errors.is_empty(), "{errors:?}");
        let bytes = public_wasm(Loaded::from_input(cases.pop().unwrap().setup.unwrap().input).unwrap());
        node("new WebAssembly.Module(Uint8Array.from(JSON.parse(require('fs').readFileSync(0))))", &bytes);
    });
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
        let bytes = onsa_backend_wasm::emit_for_test(&m, &plan, &loaded.sources).unwrap();
        let span = m.fn_(plan.fns.iter().find(|f| f.symbol == "w_deep").unwrap().fn_).span;
        let line = loaded.sources.file(span.file).line_col(span.start).line;
        let batch = json!([{"bytes":bytes,"pattern":PATTERN,"calls":[
            {"name":"w_deep","args":[4095,0],"size":4},
            {"name":"w_deep","args":[0,1],"size":4},
            {"name":"w_once","args":[],"size":2}
        ]}]);
        let records: Vec<Record> = serde_json::from_slice(&node(HOST, &batch)).unwrap();
        assert_eq!(
            records,
            [
                (1, vec![PATTERN; 4], Check::Stack.message().into(), line),
                (0, 109u32.to_le_bytes().to_vec(), String::new(), 0),
                (0, 8i16.to_le_bytes().to_vec(), String::new(), 0),
            ]
        );
    });
}

// Read a length or a length-prefixed section/function body from this small fixture.
fn leb(bytes: &mut &[u8]) -> usize {
    let mut value = 0;
    for shift in (0..32).step_by(7) {
        let b = bytes[0];
        *bytes = &bytes[1..];
        value |= usize::from(b & 127) << shift;
        if b < 128 {
            return value;
        }
    }
    panic!("invalid wasm length")
}

fn chunk<'a>(bytes: &mut &'a [u8]) -> &'a [u8] {
    let n = leb(bytes);
    let (chunk, rest) = bytes.split_at(n);
    *bytes = rest;
    chunk
}

fn section(wasm: &[u8], want: u8) -> &[u8] {
    let mut sections = &wasm[8..];
    loop {
        let id = sections[0];
        sections = &sections[1..];
        let section = chunk(&mut sections);
        if id == want {
            return section;
        }
    }
}

fn bodies(wasm: &[u8]) -> Vec<&[u8]> {
    let mut code = section(wasm, 10);
    (0..leb(&mut code)).map(|_| chunk(&mut code)).collect()
}

/// The initial pages of the one memory.
fn initial_pages(wasm: &[u8]) -> usize {
    let mut memory = section(wasm, 5);
    assert_eq!(leb(&mut memory), 1);
    leb(&mut &memory[1..])
}

/// Where a body enters a frame and its size: `global.get $sp; i32.const n; i32.sub`.
fn frames(body: &[u8]) -> Vec<(usize, usize)> {
    let at = body.windows(3).enumerate().filter(|(_, w)| *w == [0x23, 3, 0x41]);
    at.filter_map(|(i, _)| {
        let mut rest = &body[i + 3..];
        let n = leb(&mut rest);
        (rest.first() == Some(&0x6b)).then_some((i, n))
    })
    .collect()
}

/// The frames of at least `least` bytes of every body, by the index of the body.
fn large_frames(wasm: &[u8], least: usize) -> Vec<(usize, usize)> {
    let bodies = bodies(wasm).into_iter().enumerate();
    bodies.flat_map(|(k, b)| frames(b).into_iter().filter(|f| f.1 >= least).map(move |f| (k, f.1))).collect()
}

// One parameterless flow, no math or function values. Only the three
// roots remain, in Core order, between panic and the five ABI wrappers.
fn process<'a>(wasm: &'a [u8], f: &onsa_core::FlowFns) -> &'a [u8] {
    let code = bodies(wasm);
    assert_eq!(code.len(), 1 + 3 + 5);
    let id = f.c_process().unwrap();
    code[1 + [f.init, f.reset].iter().filter(|&&x| x < id).count()]
}

#[test]
fn ring_tick_without_copy_or_frame() {
    onsa_diag::stack::run(|| {
        let (loaded, m, plan) = fixture(
            r#"pub struct Ring: Default { buf: [F32; 4096], w: U32 }
rt fn push(r: Ring, x: F32) -> Ring {
  var o = r
  o.buf[r.w] = x
  o.w = (r.w + 1) % 4096
  o
}
@export
pub flow ring(x: F32 at sample) -> F32 at sample {
  let r = push(prev~(^r), x)
  r.buf[r.w]
}
"#,
        );
        let wasm = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        let body = process(&wasm, &m.flows[plan.flows[0].flow].fns);
        // The sample loop: exclude the checks of the buffers and the control phase before it.
        let start = body.windows(2).position(|w| w == [0x03, 0x40]).unwrap();
        let end = body.windows(3).rposition(|w| w == [0x0c, 0, 0x0b]).unwrap();
        let body = &body[start..end];
        // The only copy left is push's conditional copy for distinct buffers.
        let mut copies = body.windows(4).enumerate().filter(|(_, w)| *w == [0xfc, 10, 0, 0]);
        let (i, _) = copies.next().unwrap();
        assert!(body[..i].windows(3).any(|w| w == [0x47, 0x04, 0x40]), "i32.ne; if before memory.copy");
        assert!(copies.next().is_none(), "extra memory.copy");
        assert!(!body.windows(2).any(|w| w == [0x24, 3]), "global.set $sp");
    });
}

/// R-666 (§12.7): no function has a frame for a local it does not declare.
/// The 4 MiB state is read in `__tick` only, and lives in a home there.
#[test]
fn unused_large_locals_take_no_frame() {
    onsa_diag::stack::run(|| {
        let source = |n: u32| {
            format!(
                "pub struct Mem: Default {{ layer: [[F32; {n}]; 2] }}
rt fn put(m: Mem, i: U32, x: F32) -> Mem {{
  var o = m
  o.layer[0][i % {n}] = x
  o
}}
@export
pub flow f(x: F32 at sample) -> F32 at sample {{
  let i = prev~(^i) +% 1
  let m: Mem = prev~(^n)
  let y = m.layer[0][(i +% 1) % {n}]
  let n = put(m, i, x)
  y
}}
"
            )
        };
        let emit = |n| {
            let (loaded, m, plan) = fixture(&source(n));
            onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap()
        };
        let (large, small) = (emit(524_288), emit(4));
        assert_eq!(large_frames(&large, 1024), []);
        assert_eq!(initial_pages(&large), initial_pages(&small));
    });
}

/// R-666 (§12.7): a sample stage keeps the frame of the array it declares
/// (entered in the sample loop), the other functions have none.
#[test]
fn tick_keeps_the_frame_of_its_own_array() {
    onsa_diag::stack::run(|| {
        let (loaded, m, plan) = fixture(
            "@export
pub flow f(x: F32 at sample) -> F32 at sample {
  let a = [x; 65536]
  let p = prev~(^p) + a[3] + a[7]
  p
}
",
        );
        let wasm = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        let body = process(&wasm, &m.flows[plan.flows[0].flow].fns);
        let k = bodies(&wasm).iter().position(|b| *b == body).unwrap();
        assert_eq!(large_frames(&wasm, 1024), [(k, 262_144)]);
        let start = body.windows(2).position(|w| w == [0x03, 0x40]).unwrap();
        assert!(frames(body).iter().all(|f| f.0 > start), "the frame is entered in the sample loop");
    });
}

/// R-666 (§11.6, §12.7): the array of the `param` stage has one frame, the
/// one of `__ctl`, entered before the loop of the samples.
#[test]
fn param_stage_frame_out_of_the_sample_loop() {
    onsa_diag::stack::run(|| {
        let (loaded, m, plan) = fixture(
            "@export
pub flow f(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.75) k: F32 at param) -> F32 at sample {
  let tab = [k; 1000]
  let c = tab[7] + tab[9]
  x * c
}
",
        );
        let wasm = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        let [(k, 4000)] = large_frames(&wasm, 1024)[..] else { panic!("{:?}", large_frames(&wasm, 1024)) };
        let body = bodies(&wasm)[k];
        let start = body.windows(2).position(|w| w == [0x03, 0x40]).unwrap();
        assert!(frames(body).iter().all(|f| f.0 < start), "the frame is entered before the sample loop");
        assert!(!body[start..].windows(2).any(|w| w == [0x24, 3]), "global.set $sp in the sample loop");
    });
}

/// R-666 (§7.3, §12.7): a function value lowered in a function has a frame
/// for its own array only, not for the locals of the function around it.
#[test]
fn closure_frame_of_its_own_locals() {
    onsa_diag::stack::run(|| {
        let (loaded, m, plan) = fixture(
            "use std.array
fn g(x: F32, sel: Bool) -> F32 {
  let big = [x; 1000]
  let h = fn(i: U32) -> F32 {
    let inner = [F32.from(i); 500]
    inner[2] * 2.0
  }
  let h2 = fn(i: U32) -> F32 { 1.0 }
  let t: [F32; 16] = array.from_fn(if sel { h } else { h2 })
  big[3] + t[5]
}
@export
pub flow f(x: F32 at sample) -> F32 at sample {
  let c = g(sample_rate(), sample_rate() > 1.0)
  x * c
}
",
        );
        let wasm = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        let mut sizes: Vec<_> = large_frames(&wasm, 1000).into_iter().map(|f| f.1).collect();
        sizes.sort_unstable();
        // `inner` in `h`; `big` and `t` in `g`.
        assert_eq!(sizes, [2000, 4000 + 64]);
    });
}

#[test]
fn inline_four_calls() {
    onsa_diag::stack::run(|| {
        let source = |n| {
            format!(
                "rt fn twice(x: F32) -> F32 {{ x + x }}\n@export\npub flow four() -> F32 at sample {{\n  let a0: F32 = prev~(^a{n}, 1.0)\n{}  a{n}\n}}\n",
                (1..=n).map(|i| format!("  let a{i} = twice(a{})\n", i - 1)).collect::<String>()
            )
        };
        let (loaded, m, plan) = fixture(&source(4));
        let wasm = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        let body = process(&wasm, &m.flows[plan.flows[0].flow].fns);
        // 0x10 can also be a local index. Skip declarations and the
        // immediates of the instructions used by this flow.
        let mut ops = body;
        for _ in 0..leb(&mut ops) {
            leb(&mut ops);
            ops = &ops[1..];
        }
        while let Some((&op, rest)) = ops.split_first() {
            ops = rest;
            let immediates = match op {
                0x10 => panic!("call"),
                0x02 | 0x03 | 0x0c | 0x0d | 0x20..=0x22 | 0x41 => 1,
                0x2a | 0x38 => 2,
                0x0b | 0x4f | 0x6a | 0x6c | 0x92 => 0,
                _ => panic!("unexpected opcode {op:x}"),
            };
            for _ in 0..immediates {
                leb(&mut ops);
            }
        }

        // 500 calls and their arguments plus 500 copies of three nodes
        // exceed the budget. At least one private function must remain.
        let (loaded, m, plan) = fixture(&source(500));
        let wasm = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        assert!(bodies(&wasm).len() > 1 + 3 + 5);

        // So do 500 functions of one call each: their sizes add up.
        let calls = (0..500).map(|i| format!("  let a{} = f{i}(a{i})\n", i + 1)).collect::<String>();
        let fns = (0..500).map(|i| format!("rt fn f{i}(x: F32) -> F32 {{ x + {i}.0 }}\n")).collect::<String>();
        let wasm = emit_source(&format!(
            "{fns}@export\npub flow many() -> F32 at sample {{\n  let a0: F32 = prev~(^a500, 1.0)\n{calls}  a500\n}}\n"
        ));
        assert!(bodies(&wasm).len() > 1 + 3 + 5);
    });
}

fn emit_source(source: &str) -> Vec<u8> {
    let (loaded, m, plan) = fixture(source);
    onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap()
}

#[test]
fn aggregate_parameter_limit() {
    onsa_diag::stack::run(|| {
        // 8 leaves each: at 125 only an environment goes over 1,000.
        // Direct and indirect calls need the same fallback.
        for n in [125, 126] {
            let params = (0..n).map(|i| format!("p{i}: E")).collect::<Vec<_>>().join(", ");
            let args = vec!["e"; n].join(", ");
            let types = vec!["E"; n].join(", ");
            let last = n - 1;
            let wasm = emit_source(&format!(
                "struct E {{ a: [U32; 4], b: [U32; 4] }}
fn many({params}) -> U32 {{ p0.a[0] +% p{last}.b[3] }}
fn invoke(f: fn!({types}) -> U32, e: E) -> U32 {{ f.({args}) }}
@export
pub fn go(x: U32) -> U32 {{
  let e = E {{ a: [x; 4], b: [x; 4] }}
  let f: fn({types}) -> U32 = many
  many({args}) +% f.({args}) +% invoke(fn({params}) -> U32 {{ p0.a[0] +% p{last}.b[3] +% x }}, e)
}}"
            ));
            assert!(wasm.len() < 20_000);
        }
    });
}

#[test]
fn aggregate_call_locals() {
    onsa_diag::stack::run(|| {
        let calls = "  buf[0] = mk(x)\n".repeat(100);
        let wasm = emit_source(&format!(
            "fn mk(x: U32) -> [U32; 4] {{ [x; 4] }}
@export
pub fn go(x: U32) -> U32 {{
  var buf = [[0; 4]; 16]
{calls}  buf[0][0]
}}"
        ));
        let max = bodies(&wasm)
            .into_iter()
            .map(|mut body| {
                let mut n = 0;
                for _ in 0..leb(&mut body) {
                    n += leb(&mut body);
                    body = &body[1..];
                }
                n
            })
            .max()
            .unwrap();
        assert!(max < 200, "{max} locals");
    });
}

#[test]
fn nested_from_fn_size() {
    onsa_diag::stack::run(|| {
        let mut functions = String::from("use std.array\n");
        let mut expr = String::from("x");
        for i in 1..=8 {
            let body = |arg: &str| {
                format!("{{ let a{i}: [U32; 4] = array.from_fn(fn(i{i}) {{ {arg} +% i{i} }})\n a{i}[0] +% a{i}[3] }}")
            };
            let arg = if i == 1 { "x".into() } else { format!("f{}(x)", i - 1) };
            functions.push_str(&format!("fn f{i}(x: U32) -> U32 {}\n", body(&arg)));
            expr = format!("({})", body(&expr));
        }
        for (prefix, value) in [("use std.array\n", expr.as_str()), (&functions, "f8(x)")] {
            let (loaded, mut m, plan) = fixture(&format!("{prefix}@export\npub fn go(x: U32) -> U32 {{ {value} }}"));
            // from_fn is not rt. Mark the lowered helpers to exercise the inliner too.
            for f in &mut m.fns {
                if f.name.starts_with("m.f") {
                    f.rt = true;
                }
            }
            let wasm = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
            assert_eq!(bodies(&wasm).len(), 3); // panic, go, wrapper
            assert!(wasm.len() < 5_000, "{} bytes", wasm.len());
        }
    });
}

#[test]
fn nested_empty_types() {
    onsa_diag::stack::run(|| {
        let array = (0..13).fold("()".to_string(), |t, _| format!("[{t}; 4]"));
        let mut structs = String::from("struct S0 {}\n");
        for i in 0..20 {
            structs.push_str(&format!("struct S{} {{ a: S{i}, b: S{i} }}\n", i + 1));
        }
        for (prefix, ty) in [("", array.as_str()), (structs.as_str(), "S20")] {
            let wasm = emit_source(&format!(
                "{prefix}fn id(z: {ty}) -> {ty} {{ z }}
@export
pub fn go(x: U32) -> U32 {{
  let f: fn({ty}) -> {ty} = id
  let _ = f
  x
}}"
            ));
            // Even without scalar leaves, id must use memory.copy.
            assert!(bodies(&wasm).iter().any(|b| b.windows(4).any(|w| w == [0xfc, 10, 0, 0])));
            assert!(wasm.len() < 2_000);
        }
    });
}

// Lowering names both tuples. Put them back into the calls to exercise
// simultaneous argument temporaries of the same type in the backend.
fn nested_arguments() -> Vec<u8> {
    let (loaded, mut m, plan) = fixture(
        "fn add(p: (U32, U32)) -> U32 { p.0 +% p.1 }
@export
pub fn nested(n: U32) -> U32 { add((n, add((2, 3)))) }",
    );
    let body = m.fns.iter_mut().find(|f| f.name == "m.nested").unwrap().body.as_mut().unwrap();
    assert_eq!(body.stmts.len(), 2);
    let mut call = body.value.as_deref_mut().unwrap();
    while let Some(stmt) = body.stmts.pop() {
        let onsa_core::StmtKind::Let(_, arg) = stmt.kind else { panic!() };
        let ExprKind::Call { args, .. } = &mut call.kind else { panic!() };
        args[0].expr = arg;
        let ExprKind::Tuple(fields) = &mut args[0].expr.kind else { panic!() };
        call = &mut fields[1];
    }
    onsa_backend_wasm::emit_for_test(&m, &plan, &loaded.sources).unwrap()
}

#[test]
fn init_result_starts_at_zero() {
    onsa_diag::stack::run(|| {
        let (loaded, mut m, plan) = fixture(
            r#"fn init() -> (U32, U32, [U32; 7]) {
  var x: (U32, U32, [U32; 7]) = (1, 2, [3; 7])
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
        let bytes = onsa_backend_wasm::emit_for_test(&m, &plan, &loaded.sources).unwrap();
        let batch = json!([
            {"bytes":bytes,"pattern":PATTERN,"calls":[{"name":"w_probe","args":[],"size":4}]},
            {"bytes":nested_arguments(),"pattern":PATTERN,"calls":[{"name":"w_nested","args":[10],"size":4}]}
        ]);
        let records: Vec<Record> = serde_json::from_slice(&node(HOST, &batch)).unwrap();
        assert_eq!(records, [7u32, 15].map(|n| (0, n.to_le_bytes().to_vec(), String::new(), 0)));
    });
}

#[test]
fn wide_tag_and_sparse_switch() {
    onsa_diag::stack::run(|| {
        let variants = (0..256).map(|i| format!("V{i}, ")).collect::<String>();
        let (loaded, m, plan) = fixture(&format!(
            r#"enum E {{ {variants} Last(U8, I64), }}

const TABLE: [E; 2] = [E.V0, E.Last(7, 35)]

@export
pub fn lookup(i: U32) -> I64 {{
  read(TABLE[i])
}}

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
        let bytes = onsa_backend_wasm::emit_for_test(&m, &plan, &loaded.sources).unwrap();
        let batch = json!([{"bytes":bytes,"pattern":PATTERN,"calls":[
            {"name":"w_tags","args":["37"],"size":8},
            {"name":"w_lookup","args":[1],"size":8},
        ]}]);
        let records: Vec<Record> = serde_json::from_slice(&node(HOST, &batch)).unwrap();
        assert_eq!(records, [30201042i64, 42].map(|v| (0, v.to_le_bytes().to_vec(), String::new(), 0)));
    });
}

#[test]
fn unsupported_through_function_values() {
    onsa_diag::stack::run(|| {
        let (loaded, m, plan) = fixture(include_str!("../../../tests/spec/module/target_std_c_fn_value.onsa"));
        let ds = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap_err();
        assert_eq!(ds.len(), 3);
        assert!(
            ds.iter()
                .all(|d| d.code == onsa_diag::Code::E0200 && d.feature == Some(onsa_diag::unsupported::Feature::StdFn))
        );
    });
}

// S-1471: a module with ported code carries its notices, one without it (also when a constant is
// made with such a function) does not.
#[test]
fn notices_of_ported_code() {
    onsa_diag::stack::run(|| {
        for (body, ported) in [("math.sin(x) * K", true), ("x * K", false)] {
            let source =
                format!("use std.math\nconst K: F32 = math.sin(1.0)\n@export\npub fn f(x: F32) -> F32 {{ {body} }}\n");
            let (loaded, m, plan) = fixture(&source);
            let bytes = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
            for text in [
                "\"notices\":",
                "Rich Felker",
                "2017-2018, Arm Limited",
                "Permission is hereby granted, free of charge",
                "Developed at SunPro",
                "Developed at SunSoft",
                "Copyright 2004 Sun Microsystems",
            ] {
                assert_eq!(bytes.windows(text.len()).any(|w| w == text.as_bytes()), ported, "{body}: {text}");
            }
        }
    });
}

#[test]
fn transcendental_bits() {
    onsa_diag::stack::run(|| {
        use onsa_core::prim::MathFn;
        let mut src = String::from("use std.math\n");
        let mut tables = vec![];
        for op in MathFn::ALL.into_iter().filter(|f| !f.is_exact()) {
            for scalar in [Scalar::F32, Scalar::F64] {
                let ty = scalar.name();
                let name = op.name();
                let suffix = ty.to_lowercase();
                let (param, arg) = if op.arity() == 2 { (format!(", y: {ty}"), ", y") } else { (String::new(), "") };
                src.push_str(&format!(
                    "@export\npub fn via_{name}_{suffix}(x: {ty}{param}) -> {ty} {{ math.{name}(x{arg}) }}\n"
                ));
                tables.push((op, scalar));
            }
        }
        let (loaded, m, mut plan) = fixture(&src);
        assert_eq!(plan.fns.len(), 18);
        let bytes = onsa_backend_wasm::emit_for_test(&m, &plan, &loaded.sources).unwrap();
        let interp = onsa_interp::Interp::new(&m);
        let mut calls = vec![];
        let mut expected = vec![];
        for (op, scalar) in tables {
            let name = op.name();
            let ty = scalar.name();
            let id = interp.fn_by_name(&format!("m.via_{name}_{}", ty.to_lowercase())).unwrap();
            let f = plan.fns.iter().find(|f| f.fn_ == id).unwrap();
            let path = format!("tests/precision/{name}.{}.bin", ty.to_lowercase());
            let data = std::fs::read(case::repo_root().join(path)).unwrap();
            let size = scalar.size();
            let stride = size * (op.arity() + 1);
            assert_eq!(&data[..8], b"ONSAPREC");
            assert_eq!(data.len(), 24 + 4096 * stride);
            for row in data[24..].chunks_exact(stride).step_by(8) {
                let args: Vec<_> = row[..stride - size].chunks_exact(size).collect();
                let inputs = args.iter().map(|a| scalar.read(a).unwrap()).collect();
                let mut want = vec![];
                scalar.bytes(&interp.call(id, inputs).unwrap(), &mut want);
                expected.push((f.symbol.as_str(), want));
                calls.push(json!({"name": f.symbol,"args":args,"size":size}));
            }
        }
        let output = node(HOST, &[json!({"bytes":bytes,"calls":calls,"pattern":PATTERN})]);
        let records: Vec<Record> = serde_json::from_slice(&output).unwrap();
        assert_eq!(records.len(), 18 * 512);
        for (i, ((name, want), (status, got, _, _))) in expected.into_iter().zip(records).enumerate() {
            assert_eq!((status, got), (0, want), "{name} row {}", (i % 512) * 8);
        }
        plan.fns.clear();
        let empty = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
        let (loaded, m, plan) = fixture("fn unused() {}\n");
        assert_eq!(empty, onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap());
    });
}

fn flow_calls(name: &str, p: &SeqPlan) -> serde_json::Value {
    assert!(!p.steps.is_empty());
    let mut steps = vec![];
    for step in &p.steps {
        steps.push(match &step.op {
            Op::Init { null_bulk, .. } => json!({"init":true, "null":null_bulk}),
            Op::Reset => json!({"reset":true}),
            Op::Process { params, frames, inputs, outputs, events, events_out, .. } => {
                let ins = inputs.as_deref().unwrap_or_default();
                let outs = outputs.as_deref().unwrap_or_default();
                let input: Vec<_> = ins.iter().map(|i| json!({"place":i.place})).collect();
                let output: Vec<_> = outs
                    .iter()
                    .map(|o| {
                        let inplace = if let plan::Before::Inplace(i) = o.before { Some(i) } else { None };
                        json!({"place":o.place, "inplace":inplace})
                    })
                    .collect();
                let events: Vec<_> = events.iter().flatten().map(|e| (e.pos, &e.input)).collect();
                json!({
                    "frames":frames, "region":plan::region_len(ins,outs,*frames),
                    "params":params.is_some(), "input":input, "output":output, "events":events,
                    "cap":events_out.as_ref().map(|o| o.cap)
                })
            }
            Op::Fn { .. } => unreachable!(),
        });
    }
    json!({"flow":name, "steps":steps, "data":plan::input_bytes(p,p.steps.len())})
}

// §9.2, §11.6, §11.7, §12.4, §14.2, §14.4. Use the public module here,
// including for a mixed package and a flow without params.
#[test]
fn public_api_and_independent_states() {
    onsa_diag::stack::run(|| {
        let probe = r#"@export
@latency(samples: 7, seconds: 0.25)
pub flow probe(n: U32 at init, @param(min: 0, max: 100, default: 3) k: U32 at param, x: U32 at sample) -> U32 at sample {
  @mem(bulk) let d = delay~(x, 2, 5)
  let extra = 100 / n
  d + extra + k + 12 / x
}

@export
pub flow three(
  x: F32 at sample,
  @param(default: 1.0, min: 0.0, max: 2.0) a: F32 at param,
  @param(default: 2.0, min: 0.0, max: 4.0) b: F32 at param,
  @param(default: 3.0, min: 0.0, max: 6.0) c: F32 at param,
) -> F32 at sample {
  x * a + b * c
}

@export
pub fn fault() -> U32 { panic("エラー") }

@export
pub fn again() -> U32 { panic("エラー") }

fn unused() -> U32 { panic("unused text") }
"#;
        let mut batch = vec![];
        for messages in [true, false] {
            let (loaded, m, plan) =
                target_fixture(probe, &format!("// panic_messages = {messages}\n// memory = {{ bulk = true }}\n"));
            let bytes = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
            let state = m.fn_(m.flows[plan.flows[0].flow].fns.init).ret;
            let size = onsa_core::size_align(&m, state).0;
            let bulk = onsa_core::target::bulk_size_align(&m, state).0;
            assert!(bulk > 0 && size < 128 && bulk < 128);
            for text in ["エラー", "m.onsa", "division by zero", "unused text"] {
                let hits = bytes.windows(text.len()).filter(|w| *w == text.as_bytes()).count();
                assert_eq!(hits, usize::from(messages && text != "unused text"), "{text}");
            }
            batch.push(json!({"bytes":bytes,"size":size,"bulk":bulk,"messages":messages,
                "names":["w_probe_init","w_probe_reset","w_probe_process","w_probe_params_default",
                "w_probe_latency","w_probe_param_index","w_fault","w_again",
                "w_three_init","w_three_reset","w_three_process","w_three_params_default","w_three_latency","w_three_param_index"]}));
        }
        for (src, names) in [
            ("@export\npub fn ping() {}\n", vec!["w_ping"]),
            (
                "@export\npub flow id(x: U32 at sample) -> U32 at sample { x }\n",
                vec!["w_id_init", "w_id_reset", "w_id_process", "w_id_latency", "w_id_param_index"],
            ),
        ] {
            let (loaded, m, plan) = fixture(src);
            let bytes = onsa_backend_wasm::emit(&m, &plan, &loaded.sources).unwrap();
            batch.push(json!({"bytes":bytes,"names":names}));
        }
        node(include_str!("../src/wasm_flow.js"), &batch);
    });
}

#[test]
fn checks_match_c_runtime() {
    // The shadow stack belongs to WASM alone.
    let header = include_str!("../../../runtime/c/onsa__runtime.h");
    for check in [
        Check::Add,
        Check::Sub,
        Check::Mul,
        Check::Div,
        Check::Abs,
        Check::Neg,
        Check::Zero,
        Check::Shift,
        Check::Nan,
        Check::Range,
        Check::Index,
        Check::Slice,
        Check::Length,
    ] {
        assert!(header.contains(&format!("ONSA__MSG(\"{}\")", check.message())), "{}", check.message());
    }
}
