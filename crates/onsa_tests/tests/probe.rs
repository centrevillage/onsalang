//! tools §6, §11.3–6, §11.9–11, §14.2, §14.4. Run the same frames on both
//! sides of the probe switch. Decode the caller's bytes with the driver's resolver.
use onsa_core::{FloatKind, IntKind, export::FlowExport};
use onsa_driver::{
    AuditionForm, Loaded, PackageInput, audition_with_probes,
    flow_plan::{
        probes::{self, ProbeBody, Scalar},
        with_probes,
    },
};
use onsa_tests::c;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs,
    io::Write as _,
    path::Path,
    process::{Command, Stdio},
};

#[derive(Deserialize)]
struct Cases {
    case: Vec<Case>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    id: String,
    src: String,
    flow: String,
    frames: usize,
    #[serde(default)]
    inputs: BTreeMap<String, Vec<Value>>,
    #[serde(default)]
    set: BTreeMap<String, f32>,
    #[serde(default)]
    events: Vec<Event>,
    reset_after: Option<usize>,
    expect: BTreeMap<String, Vec<Value>>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Event {
    frame: usize,
    input: String,
    value: Option<f32>,
}

struct Run {
    size: usize,
    emit: bool,
    probes: Vec<ProbeBody>,
}

fn caller(case: &Case, e: &FlowExport, prefix: &str, driver: &mut String) {
    let t = format!("{prefix}_f");
    let upper = t.to_uppercase();
    writeln!(driver, "{{ static _Alignas({upper}_ALIGN) unsigned char mem[{upper}_SIZE]; {t} *s = (void*)mem;")
        .unwrap();
    let mut cfg = String::new();
    if !e.init.is_empty() {
        writeln!(driver, "{t}_config cfg = {{").unwrap();
        for (k, _) in &e.init {
            writeln!(driver, ".{k}={},", case.set[k]).unwrap();
        }
        driver.push_str("};\n");
        cfg.push_str("&cfg,");
    }
    writeln!(driver, "status({t}_init(s,NULL,{cfg}48000));").unwrap();
    let mut args = String::new();
    if !e.params.is_empty() {
        writeln!(driver, "{t}_params p = {{").unwrap();
        for (k, ..) in &e.params {
            writeln!(driver, ".{k}={},", case.set[k]).unwrap();
        }
        driver.push_str("};\n");
        args.push_str("&p,");
    }
    for i in 0..case.frames {
        driver.push_str("{\n");
        let mut call = args.clone();
        if !e.events.is_empty() {
            let es: Vec<_> = case.events.iter().filter(|x| x.frame == i).collect();
            if es.is_empty() {
                call.push_str("NULL,0,");
            } else {
                writeln!(driver, "{t}_event events[{}] = {{0}};", es.len()).unwrap();
                for (j, event) in es.iter().enumerate() {
                    if let Some(x) = event.value {
                        writeln!(driver, "events[{j}].v.{}={x};", event.input).unwrap();
                    }
                }
                write!(call, "events,{},", es.len()).unwrap();
            }
        }
        if let Some(input) = &e.input {
            let xs: Vec<_> = input
                .signals
                .iter()
                .map(|sig| {
                    let x = &case.inputs[&sig.name][i];
                    let ty = if x.is_boolean() { "bool" } else { "float" };
                    format!("&({ty}){{{x}}}")
                })
                .collect();
            if xs.len() == 1 {
                write!(call, "{},", xs[0]).unwrap();
            } else {
                write!(call, "&({t}_in){{{}}},", xs.join(",")).unwrap();
            }
        }
        if e.event_out.is_some() {
            writeln!(
                driver,
                "{t}_out_event data[1]; {t}_events_out y={{data,1,0}};
                status({t}_process(s,{call}&y,1)); if(y.len>1) return 4;
                fwrite(&y.len,4,1,stdout); fwrite(data,8,y.len,stdout);"
            )
            .unwrap();
        } else {
            writeln!(driver, "float y=0; status({t}_process(s,{call}&y,1)); fwrite(&y,4,1,stdout);").unwrap();
        }
        driver.push_str("fwrite(mem,1,sizeof mem,stdout); }\n");
        if case.reset_after == Some(i) {
            writeln!(driver, "{t}_reset(s);").unwrap();
        }
    }
    driver.push_str("}\n");
}

fn run(cases: &[Case], form: AuditionForm, dir: &Path) -> (Vec<Run>, Vec<u8>) {
    let mut sources = vec![String::from("driver.c")];
    let mut headers = String::new();
    let mut driver = include_str!("probe/driver.c").to_owned();
    let mut trials = vec![];
    let mut runs = vec![];
    for case in cases {
        assert!(case.frames > 0 && !case.expect.is_empty());
        assert_eq!(case.flow, "f");
        let mut loaded = Loaded::from_input(PackageInput::single_file("m.onsa", &case.src)).unwrap();
        let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
        assert!(a.diagnostics.is_empty(), "{} {:?}", case.id, a.diagnostics);
        for on in [false, true] {
            let out = audition_with_probes(&loaded, &a, &case.flow, form, on).unwrap();
            let e = &out.plan.flows[0];
            let (plan, probes) = with_probes(&a, &out.module, e.flow, on.then_some(&loaded.sources)).unwrap();
            let size = plan.bodies[0].fast as usize;
            let emit = e.event_out.is_some();
            assert_eq!(case.events.is_empty(), e.events.is_empty());
            for x in &case.events {
                assert_eq!(e.events.len(), 1);
                assert_eq!(x.input, e.events[0].0);
                assert!(x.frame < case.frames);
            }
            let n = runs.len();
            runs.push(Run { size, emit, probes });
            match form {
                AuditionForm::C => {
                    // As in hot_swap, rename only the export prefix for linking.
                    let prefix = format!("v{n}");
                    let rename =
                        |s: &str| s.replace("play_", &format!("{prefix}_")).replace("PLAY_", &format!("V{n}_"));
                    for (file, bytes) in out.files {
                        if file.starts_with("onsa") {
                            if n == 0 {
                                fs::write(dir.join(file), bytes).unwrap();
                            }
                            continue;
                        }
                        let file = rename(&file);
                        fs::write(dir.join(&file), rename(std::str::from_utf8(&bytes).unwrap())).unwrap();
                        if file.ends_with(".c") {
                            sources.push(file);
                        } else {
                            writeln!(headers, "#include \"{file}\"").unwrap();
                        }
                    }
                    caller(case, e, &prefix, &mut driver);
                }
                AuditionForm::Wasm => {
                    let cfg: Vec<_> = e.init.iter().map(|(k, _)| case.set[k]).collect();
                    let params: Vec<_> = e.params.iter().map(|(k, ..)| case.set[k]).collect();
                    let inputs: Vec<_> =
                        e.input.iter().flat_map(|i| &i.signals).map(|s| &case.inputs[&s.name]).collect();
                    trials.push(json!({"id":case.id,"wasm":out.files[0].1,"size":size,"frames":case.frames,
                        "cfg":cfg,"params":params,"inputs":inputs,"events":case.events,"hasEvents":e.event_ty.is_some(),
                        "emit":emit,"reset_after":case.reset_after}));
                }
            }
        }
    }
    let result = match form {
        AuditionForm::C => {
            fs::write(dir.join("headers.h"), headers).unwrap();
            fs::write(dir.join("driver.c"), driver + "return 0;\n}\n").unwrap();
            // Each generated unit has private symbols. Compile in three batches, link once.
            std::thread::scope(|scope| {
                for group in sources.chunks(sources.len().div_ceil(3)) {
                    scope.spawn(move || {
                        let out = Command::new("cc")
                            .current_dir(dir)
                            .args(c::CFLAGS)
                            .args(["-O0", "-I.", "-c"])
                            .args(group)
                            .output()
                            .unwrap();
                        assert!(out.status.success(), "{}", c::head(&String::from_utf8_lossy(&out.stderr)));
                    });
                }
            });
            let objects = sources.iter().map(|file| Path::new(file).with_extension("o"));
            let out = Command::new("cc").current_dir(dir).args(objects).args(["-lm", "-o", "run"]).output().unwrap();
            assert!(out.status.success(), "{}", c::head(&String::from_utf8_lossy(&out.stderr)));
            Command::new(dir.join("run")).output().unwrap()
        }
        AuditionForm::Wasm => {
            let mut node = Command::new("node")
                .args(["-e", include_str!("probe/wasm.js")])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            node.stdin.take().unwrap().write_all(&serde_json::to_vec(&trials).unwrap()).unwrap();
            node.wait_with_output().unwrap()
        }
    };
    assert!(result.status.success(), "{form:?}: {}", result.status);
    (runs, result.stdout)
}

fn take<'a>(trace: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (a, b) = trace.split_at(n);
    *trace = b;
    a
}

fn check(cases: &[Case], runs: &[Run], mut trace: &[u8], errors: &mut Vec<String>) {
    assert_eq!(runs.len(), 2 * cases.len());
    for (case, pair) in cases.iter().zip(runs.chunks_exact(2)) {
        let mut expected = vec![];
        for run in pair {
            let mut audio = vec![];
            assert_eq!(take(&mut trace, 1), [0]);
            let mut leaves = vec![];
            if !run.probes.is_empty() {
                for (path, values) in &case.expect {
                    assert_eq!(case.frames, values.len());
                    match probes::resolve(&run.probes, path) {
                        Ok(leaf) => leaves.push((path, values, leaf)),
                        Err(e) => errors.push(format!("{} {e}", case.id)),
                    }
                }
            }
            for i in 0..case.frames {
                let at = trace;
                assert_eq!(take(&mut trace, 1), [0]);
                let word = take(&mut trace, 4);
                if run.emit {
                    let n = u32::from_le_bytes(word.try_into().unwrap());
                    assert_eq!(n, u32::from(i != 1));
                    take(&mut trace, 8 * n as usize);
                }
                audio.extend_from_slice(&at[..at.len() - trace.len()]);
                let state = take(&mut trace, run.size);
                for (path, values, p) in &leaves {
                    let here = format!("{} {path} frame {i}", case.id);
                    let value = &values[i];
                    let bit = state[p.mark as usize];
                    if bit != u8::from(value != "none") {
                        errors.push(format!("{here} mark {bit}, expected {value}"));
                        continue;
                    }
                    if bit == 0 {
                        continue;
                    }
                    let xs = value.as_array().map_or(std::slice::from_ref(value), Vec::as_slice);
                    if xs.len() != p.count as usize {
                        errors.push(format!("{here} expected {value}, got {p:?}"));
                        continue;
                    }
                    for (j, x) in xs.iter().enumerate() {
                        let pos = (p.offset + j as u32 * p.stride) as usize;
                        let want = match p.ty {
                            Scalar::Bool => vec![x.as_bool().unwrap().into()],
                            Scalar::Float(FloatKind::F32) => (x.as_f64().unwrap() as f32).to_le_bytes().to_vec(),
                            Scalar::Int(IntKind::U32) => (x.as_u64().unwrap() as u32).to_le_bytes().to_vec(),
                            t => panic!("{here} unexpected type {t:?}"),
                        };
                        let got = &state[pos..pos + want.len()];
                        if got != want {
                            errors.push(format!("{here} expected {x}, got {got:?}"));
                        }
                    }
                }
            }
            if run.probes.is_empty() {
                expected = audio;
            } else {
                assert_eq!(expected, audio, "{}", case.id);
            }
        }
        assert!(!pair[1].probes.is_empty());
    }
    assert!(trace.is_empty());
}

#[test]
fn probe_values() {
    onsa_diag::stack::run(|| {
        let Cases { mut case } = toml::from_str(include_str!("data/probe/values.toml")).unwrap();
        assert_eq!(case.len(), 35);
        // Also compare actual emitted events, including an empty frame (§11.11).
        case.push(
            toml::from_str(
                r#"
id="emit"
src="flow f(x: F32 at sample) -> F32 at event { if x > 0.0 { Some(x) } else { None } }"
flow="f"
frames=3
inputs.x=[1.0,-1.0,2.0]
expect.x=[1.0,-1.0,2.0]
"#,
            )
            .unwrap(),
        );
        // Contract §8. An inactive part still has its constant. Only the running
        // frames update its sample input. A converter input names the whole burst.
        case.push(
            toml::from_str(
                r#"
id="inactive"
src="""
flow child(x: F32 at sample) -> F32 at sample {
  let k = 3.0
  x * k
}
flow f(x: F32 at sample, g: Bool at sample) -> F32 at sample {
  let c = child~(x).when~(g)
  c
}
"""
flow="f"
frames=3
inputs.x=[1.0,2.0,3.0]
inputs.g=[false,true,false]
expect."c.x"=["none",2.0,2.0]
expect."c.k"=[3.0,3.0,3.0]
"#,
            )
            .unwrap(),
        );
        case.push(
            toml::from_str(
                r#"
id="converter_input"
src="""
flow next() -> F32 at sample {
  let y = prev~(^y) + 1.0
  y
}
flow fold(x: F32 at (sample * 2)) -> F32 at sample { x[0] + x[1] }
flow f() -> F32 at sample {
  let d = fold~(next~().up~(2))
  d
}
"""
flow="f"
frames=2
expect."d.x"=[[1.0,2.0],[3.0,4.0]]
"#,
            )
            .unwrap(),
        );
        let dir = c::scratch_dir("onsa_test", "probe");
        fs::create_dir_all(&dir).unwrap();
        let mut errors = vec![];
        for form in [AuditionForm::C, AuditionForm::Wasm] {
            let (runs, trace) = run(&case, form, &dir);
            let mut found = vec![];
            check(&case, &runs, &trace, &mut found);
            errors.extend(found.iter().map(|e| format!("{form:?} {e}")));
        }
        fs::remove_dir_all(dir).unwrap();
        assert!(errors.is_empty(), "{}", errors.join("\n"));
    })
}

#[test]
fn probe_paths() {
    onsa_diag::stack::run(|| {
        let src = r#"
struct S { ok: Bool, x: F32 }
flow unpack(x: F32 at (sample * 2)) -> F32 at sample { x[0] + x[1] }
flow gen() -> F32 at sample { 1.0 }
flow f(x: F32 at sample) -> F32 at sample {
  let o: Option[F32] = if x > 1.0 { Some(x) } else { None }
  let c: Char = if x > 0.0 { 'a' } else { 'b' }
  let s = S { ok: x > 0.0, x: x }
  let t = ([s, s], c, o)
  let d = unpack~(gen~().up~(2))
  let a = par~ i in 0 ..< 2 { gen~() }
  d + a[0] + t.0[0].x
}
"#;
        let table_for = |src: &str| {
            let mut loaded = Loaded::from_input(PackageInput::single_file("m.onsa", src)).unwrap();
            let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
            assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
            let out = audition_with_probes(&loaded, &a, "f", AuditionForm::Wasm, true).unwrap();
            let (plan, table) = with_probes(&a, &out.module, out.plan.flows[0].flow, Some(&loaded.sources)).unwrap();
            assert_eq!(table.len(), plan.bodies.len());
            table
        };
        let table = table_for(src);
        let get = |path| probes::resolve(&table, path);
        let x = get("d.x").unwrap();
        assert_eq!((x.ty, x.count, x.stride, x.stage.as_str()), (Scalar::Float(FloatKind::F32), 2, 4, "sample * 2"));
        let ok = get("t.0.0.ok").unwrap();
        let right = get("t.0.1.x").unwrap();
        assert_eq!(right.offset, ok.offset + 12);
        assert_eq!(right.mark, ok.mark);
        assert_eq!(ok.ty, Scalar::Bool);
        for path in
            ["o", "c", "t.1", "t.2", "d.x.0", "t.0.2.x", "a.2", "a.2.gen_0.x", "a.-1", "a.+1", "a.4294967296", "x.", ""]
        {
            assert!(get(path).is_err(), "{path}");
        }
        for (path, choices) in [("s", "s.ok s.x"), ("t", "t.0.0.ok t.0.0.x t.0.1.ok t.0.1.x"), ("a", "a.0 a.1")] {
            let e = get(path).unwrap_err().to_string();
            assert!(e.ends_with(choices), "{e}");
        }
        let table = table_for(
            r#"
flow gain(x: F32 at sample) -> F32 at sample { let y = x * 2.0
  y }
flow lp2(x: F32 at sample) -> F32 at sample {
  let gain_0 = gain~(x * 100.0)
  gain_0
}
flow f(x: F32 at sample) -> F32 at sample {
  let c = lp2~(gain~(x))
  c
}
"#,
        );
        let e = probes::resolve(&table, "c.gain_0.y").unwrap_err().to_string();
        assert!(e.contains("ambiguous") && e.matches("c.gain_0.y").count() >= 2, "{e}");
        assert!(e.contains("(c.gain_0 / y) `c.gain_0.y` (c / gain_0 / y)"), "{e}");
        // R-662: the field wins for y, but only the part has x.
        let table = table_for(
            r#"
struct T { y: F32 }
struct S { inner_0: T, z: F32 }
flow inner(x: F32 at sample) -> F32 at sample {
  let y = prev~(x, 0.0)
  y
}
flow f(x: F32 at sample) -> F32 at sample {
  let s = S { inner_0: T { y: inner~(x) }, z: x }
  s.inner_0.y
}
"#,
        );
        let mark = probes::resolve(&table, "s.z").unwrap().mark;
        assert_eq!(probes::resolve(&table, "s.inner_0.y").unwrap().mark, mark);
        assert_ne!(probes::resolve(&table, "s.inner_0.x").unwrap().mark, mark);
        let table = table_for(
            r#"
flow g(m: F32 at event) -> F32 at sample {
  let s = prev~(^s) + m
  s
}
rt fn use_ev(e: g.Event) -> F32 { 1.0 }
flow f(x: F32 at sample) -> F32 at sample {
  let e = g.Event.m(0, x)
  use_ev(e) + x
}
"#,
        );
        let e = probes::resolve(&table, "e").unwrap_err().to_string();
        assert!(e.contains("number or Bool"), "{e}");
        let table = table_for(
            r#"
use std.midi
flow f(m: midi.Message at event) -> Bool at sample { midi.is_cc(m) at sample }
"#,
        );
        assert!(probes::resolve(&table, "m.w").is_err());
        assert!(!probes::resolve(&table, "m").unwrap_err().to_string().contains("m.w"));
    });
}
