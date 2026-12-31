//! M7-01 U4: `onsa_driver::audition` builds one chosen flow of a package that needs no `@export` and
//! no target (spec §18.2: the names of `<flow>`; §11.6, §11.11: the API of a flow; §14.2, §14.4: the C
//! API, the `.wasm` and its table). Every value is computed by hand from the sources here. The C caller
//! (`audition/driver.c`, one `cc`) and the WASM caller (`audition/wasm.js`, one Node) print the same
//! lines, compared with one table. Fails without `cc` and `node` on the PATH (Q-07).

#[path = "audition/exports.rs"]
mod exports;

use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use onsa_diag::{Code, Diagnostic};
use onsa_driver::{
    Analyzed, Audition, AuditionForm, BuildError, BuildOptions, Loaded, ManifestForm, ManifestSource, PackageInput,
    SourceFile, analyze_loaded, audition,
};
use onsa_tests::c;
use serde_json::{Value, json};

const DRIVER: &str = include_str!("audition/driver.c");
const CALLER: &str = include_str!("audition/wasm.js");

// §14.2, §14.4: `@param`-less `param` inputs, mixed types.
const KNOB: &str = r#"pub flow knob(x: F32 at sample, gain: F32 at param, inv: Bool at param, add: U32 at param) -> F32 at sample {
  let y = x * gain + F32.from(add)
  if inv { -y } else { y }
}
"#;
// §11.11: an event output, from a sample clock.
const DET: &str = r#"flow det(x: F32 at sample, k: F32 at param) -> F32 at event {
  if x > 0.0 { Some(x * k) } else { None }
}
"#;
// An event output every 4 samples, no sample input (`frames`); the grid does not depend on the calls (§11.6).
const TICK: &str = r#"flow tick(v: U32 at param) -> U32 at event { Some(v at (sample / 4)) }
"#;
// Event inputs (a scalar and `()`), an `init` input, `prev~` and `delay~`, a struct output.
const ACC: &str = r#"pub struct Sums {
  sum: F32,
  last: F32,
}

rt fn one(_: ()) -> F32 { 1.0 }

flow acc(base: F32 at init, add: F32 at event, bump: () at event, x: F32 at sample) -> Sums at sample {
  let a = prev~(^a) + add
  let c = prev~(^c) + one(bump)
  let d = delay~(x, 2)
  let s = prev~(^s) + x
  Sums { sum: s + a + base, last: d + c * 100.0 }
}
"#;
// A name that ends with `_`, not `pub`.
const LP: &str = r#"flow lp_(x: F32 at sample) -> F32 at sample {
  let y = 0.5 * x + 0.5 * prev~(^y)
  y
}
"#;
// A flow of another module, with `par` and a generic function.
const MAIN: &str = r#"use dsp.x

pub fn helper() -> U32 { 0 }
"#;
const DSP: &str = r#"rt fn pick[T: Copy](a: T, b: T, first: Bool) -> T { if first { a } else { b } }

flow x(v: F32 at sample) -> F32 at sample {
  let ys = par i in 0 ..< 3 { prev~(v * (F32.from(i) + 1.0)) }
  pick(ys[0] + ys[2], ys[1], v > 0.0)
}
"#;
// `@export` items beside the chosen flow, and no prefix. `inner` could not be exported itself
// (a keyword, a struct at `init`), and is a part of `solo`.
const USER: &str = r#"struct Cfg {
  k: F32,
}

flow inner(c: Cfg at init, new: F32 at sample) -> F32 at sample { new * c.k }

@export
pub flow other(x: F32 at sample) -> F32 at sample { x * 2.0 }

@export
pub fn helper() -> U32 { 7 }

flow solo(x: F32 at sample) -> F32 at sample {
  other~(x) + inner~(Cfg { k: 8.0 }, x) + 1.0
}
"#;
// §9.2: a panic (division by zero, line 3).
const BOOM: &str = r#"flow boom(x: U32 at sample) -> U32 at sample {
  let n = prev~(^n) + 1
  n + 100 / x
}
"#;
// A manifest whose target asks for `strict-ftz`, `bulk` and whose prefix is `vc_`.
const TINY: &str = r#"@export
pub flow tiny(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x * 0.5, 2)
  x * 0.5 + d
}
"#;
const TINY_MANIFEST: &str = r#"[export]
prefix = "vc_"

[targets.fast]
kind = "source"
lang = "c"
platform = "host"
fp = "strict-ftz"

[targets.fast.memory]
bulk = true
"#;

fn package(name: &str, rest: &str, files: &[(&str, &str)]) -> PackageInput {
    let text = format!("[package]\nname = \"{name}\"\nedition = \"2026\"\n\n{rest}");
    PackageInput {
        manifest: Some(ManifestSource { path: "onsa.toml".into(), text, form: ManifestForm::File }),
        files: files.iter().map(|(p, t)| SourceFile { path: p.to_string(), text: t.to_string() }).collect(),
        ..PackageInput::default()
    }
}

fn single(name: &str, src: &str) -> PackageInput {
    PackageInput::single_file(format!("{name}.onsa"), src)
}

/// The value cases in the order of the callers: the id, the name passed, the C name, the input.
fn values() -> Vec<(&'static str, &'static str, &'static str, PackageInput)> {
    vec![
        ("knob", "knob", "play_knob", single("knob", KNOB)),
        ("det", "det", "play_det", single("det", DET)),
        ("tick", "tick", "play_tick", single("tick", TICK)),
        ("acc", "acc", "play_acc", single("acc", ACC)),
        ("lp_", "lp_", "play_lp_", single("lp_", LP)),
        ("x", "dsp.x", "play_x", package("pkg", "", &[("dsp.onsa", DSP), ("main.onsa", MAIN)])),
        ("solo", "solo", "play_solo", single("user", USER)),
        ("boom", "boom", "play_boom", single("boom", BOOM)),
        ("tiny", "tiny", "play_tiny", package("tiny", TINY_MANIFEST, &[("tiny.onsa", TINY)])),
    ]
}

fn analyzed(input: PackageInput) -> (Loaded, Analyzed) {
    let mut loaded = Loaded::from_input(input).unwrap();
    let a = analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    (loaded, a)
}

/// As `analyzed`, and `onsa check` has nothing to say.
fn clean(input: PackageInput) -> (Loaded, Analyzed) {
    let (loaded, a) = analyzed(input);
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    (loaded, a)
}

fn say(e: &BuildError) -> String {
    match e {
        BuildError::Usage(m) => format!("usage: {m}"),
        BuildError::Diagnostics { sources, diagnostics } | BuildError::Manifest { sources, diagnostics, .. } => {
            onsa_diag::to_text(sources, diagnostics)
        }
        BuildError::Internal { sources, error } => error.render(sources),
    }
}

fn built(loaded: &Loaded, a: &Analyzed, flow: &str, form: AuditionForm) -> Audition {
    audition(loaded, a, flow, form).unwrap_or_else(|e| panic!("{flow}: {}", say(&e)))
}

fn parse(table: &str) -> Value {
    serde_json::from_str(table).unwrap_or_else(|e| panic!("the table is not JSON: {e}\n{table}"))
}

/// The one flow of a table.
fn only_flow<'a>(table: &'a Value, c_name: &str) -> &'a Value {
    let flows = table["flows"].as_array().unwrap_or_else(|| panic!("no `flows`: {table}"));
    assert_eq!(flows.len(), 1, "{table}");
    assert_eq!(flows[0]["name"], c_name, "{table}");
    &flows[0]
}

/// The JSON of the custom section `onsa` of a `.wasm` (§14.4).
fn section(wasm: &[u8]) -> Value {
    fn leb(b: &[u8], at: &mut usize) -> usize {
        let (mut n, mut shift) = (0, 0);
        loop {
            let byte = b[*at];
            *at += 1;
            n |= usize::from(byte & 127) << shift;
            shift += 7;
            if byte < 128 {
                return n;
            }
        }
    }
    let mut at = 8;
    while at < wasm.len() {
        let id = wasm[at];
        at += 1;
        let end = leb(wasm, &mut at) + at;
        if id == 0 {
            let mut k = at;
            let len = leb(wasm, &mut k);
            if &wasm[k..k + len] == b"onsa" {
                return serde_json::from_slice(&wasm[k + len..end]).unwrap();
            }
        }
        at = end;
    }
    panic!("no custom section `onsa`");
}

// ---- the values -----------------------------------------------------------------------------------

fn f(id: &str, status: u32, values: &[f32]) -> String {
    u(id, status, &values.iter().map(|v| v.to_bits()).collect::<Vec<_>>())
}

fn u(id: &str, status: u32, words: &[u32]) -> String {
    words.iter().fold(format!("{id} {status}"), |line, w| format!("{line} {w:08x}"))
}

fn e(id: &str, events: &[(u32, u32)]) -> String {
    events.iter().fold(format!("{id} 0"), |line, (pos, w)| format!("{line} {pos}:{w:08x}"))
}

/// The first line of each flow is the status of `_init`.
fn expected() -> Vec<String> {
    let bits = f32::to_bits;
    // 2^-127, a denormal: `strict-ftz` would give 0.
    let tiny = f32::from_bits(0x0040_0000);
    vec![
        // gain 0.5, inv false, add 3; NULL keeps them; then gain 2, inv true, add 1; NULL keeps them.
        u("knob", 0, &[]),
        f("knob", 0, &[3.5, 4.0]),
        f("knob", 0, &[5.0, 2.0]),
        f("knob", 0, &[-3.0, -1.5]),
        f("knob", 0, &[-17.0]),
        u("det", 0, &[]),
        e("det", &[(1, bits(2.0)), (3, bits(6.0))]),
        e("det", &[(0, bits(10.0))]),
        // Calls of 8, 3 and 3 frames: the samples 0, 4, 8 and 12 emit.
        u("tick", 0, &[]),
        e("tick", &[(0, 7), (4, 7)]),
        e("tick", &[(0, 7)]),
        e("tick", &[(1, 9)]),
        // sum: x summed + the `add` events summed + base 10; last: x 2 samples ago + 100 per `bump`.
        u("acc", 0, &[]),
        f("acc", 0, &[11.0, 13.5, 16.5, 20.75, 0.0, 100.0, 101.0, 102.0]),
        f("acc", 0, &[25.75, 31.75, 103.0, 104.0]),
        // After `_reset`, with the same `init` input.
        f("acc", 0, &[11.0, 12.0, 100.0, 100.0]),
        u("lp_", 0, &[]),
        f("lp_", 0, &[0.5, 0.75, 0.875]),
        u("x", 0, &[]),
        f("x", 0, &[0.0, 4.0, -4.0]),
        u("solo", 0, &[]),
        f("solo", 0, &[11.0, 21.0]),
        u("boom", 0, &[]),
        u("boom", 0, &[101, 52]),
        u("boom", 1, &[0, 0, 0]),
        u("boom", 1, &[0]),
        u("boom", 0, &[101, 102]),
        u("tiny", 0, &[]),
        f("tiny", 0, &[tiny, 0.0, tiny]),
    ]
}

#[test]
fn the_c_of_a_chosen_flow_gives_the_values() {
    onsa_diag::stack::run(|| {
        c::require("cc").unwrap();
        let dir = c::scratch_dir("onsa_test", "audition_c");
        let (mut headers, mut sources) = (String::new(), vec![]);
        for (id, name, _, input) in values() {
            let (loaded, a) = clean(input);
            let out = built(&loaded, &a, name, AuditionForm::C);
            std::fs::create_dir_all(dir.join(id)).unwrap();
            for (file, bytes) in &out.files {
                std::fs::write(dir.join(id).join(file), bytes).unwrap();
                if file.ends_with(".c") {
                    sources.push(format!("{id}/{file}"));
                } else if file.ends_with(".h") && file != "onsa.h" && file != "onsa__runtime.h" {
                    headers.push_str(&format!("#include \"{id}/{file}\"\n"));
                }
            }
        }
        std::fs::write(dir.join("headers.h"), headers).unwrap();
        std::fs::write(dir.join("driver.c"), DRIVER).unwrap();
        let cc = Command::new("cc")
            .args(c::CFLAGS)
            .args(["-O0", "-ffp-contract=off", "-I.", "driver.c"])
            .args(&sources)
            .args(["-lm", "-o", "run"])
            .current_dir(&dir)
            .output()
            .unwrap();
        assert!(cc.status.success(), "cc:\n{}", c::head(&String::from_utf8_lossy(&cc.stderr)));
        let run = Command::new(dir.join("run")).output().unwrap();
        assert!(run.status.success(), "{}", run.status);
        let got = String::from_utf8(run.stdout).unwrap();
        assert_eq!(got.lines().collect::<Vec<_>>(), expected());
        let _ = std::fs::remove_dir_all(&dir);
    });
}

fn node(cases: &Value) -> String {
    let mut node = Command::new("node")
        .args(["-e", CALLER])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("install Node.js and put node on PATH");
    node.stdin.take().unwrap().write_all(&serde_json::to_vec(cases).unwrap()).unwrap();
    let output = node.wait_with_output().unwrap();
    assert!(output.status.success(), "node: {}", output.status);
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn the_wasm_of_a_chosen_flow_gives_the_values() {
    onsa_diag::stack::run(|| {
        let mut cases = vec![];
        for (id, name, c_name, input) in values() {
            let (loaded, a) = clean(input);
            let out = built(&loaded, &a, name, AuditionForm::Wasm);
            cases.push(json!({"id": id, "name": c_name, "wasm": out.files[0].1}));
        }
        let got = node(&Value::Array(cases));
        let lines: Vec<&str> =
            got.lines().filter(|l| !l.contains(" exports ") && !l.starts_with("boom panic ")).collect();
        assert_eq!(lines, expected());
        // §14.4: the record of the panic, the line of the division.
        assert!(got.lines().any(|l| l == "boom panic 3 1"), "{got}");
        // §14.4: the public names are those of the flow alone. No `_params_default` with an input
        // without `@param`; no `_new` and `_free` (no `Alloc`).
        for (id, _, c_name, _) in values() {
            let line = got.lines().find(|l| l.starts_with(&format!("{id} exports "))).unwrap();
            let names: Vec<&str> = line.split(' ').skip(2).collect();
            let mut required: Vec<String> = ["init", "reset", "process", "param_index", "latency"]
                .iter()
                .map(|s| format!("{c_name}_{s}"))
                .collect();
            required.push("memory".into());
            for r in &required {
                assert!(names.contains(&r.as_str()), "{id}: no {r}: {line}");
            }
            for n in names {
                assert!(required.iter().any(|r| r == n) || n.starts_with("onsa_panic_"), "{id}: {n}: {line}");
            }
        }
    });
}

// ---- the table ------------------------------------------------------------------------------------

/// The table without the numbers that the size of a pointer can change.
fn shape(v: &Value) -> Value {
    match v {
        Value::Object(o) => Value::Object(
            o.iter()
                .filter(|(k, _)| !["offset", "size", "align"].contains(&k.as_str()))
                .map(|(k, v)| (k.clone(), shape(v)))
                .collect(),
        ),
        Value::Array(a) => Value::Array(a.iter().map(shape).collect()),
        v => v.clone(),
    }
}

/// The `param` inputs of the flows that have one without `@param`: names and offsets (§14.2: C's
/// natural alignment, in the order of the declaration).
fn params(id: &str) -> &'static [(&'static str, u64)] {
    match id {
        "knob" => &[("gain", 0), ("inv", 4), ("add", 8)],
        "det" => &[("k", 0)],
        "tick" => &[("v", 0)],
        _ => &[],
    }
}

#[test]
fn the_table_is_the_one_of_section_14_4_in_both_forms() {
    onsa_diag::stack::run(|| {
        for (id, name, c_name, input) in values() {
            let (loaded, a) = clean(input);
            let w = built(&loaded, &a, name, AuditionForm::Wasm);
            let files: Vec<&str> = w.files.iter().map(|f| f.0.as_str()).collect();
            assert!(files.len() == 1 && files[0].ends_with(".wasm"), "{id}: {files:?}");
            let wasm = parse(&w.table);
            assert_eq!(wasm, section(&w.files[0].1), "{id}: the table and the section");

            let cb = built(&loaded, &a, name, AuditionForm::C);
            let files: Vec<&str> = cb.files.iter().map(|f| f.0.as_str()).collect();
            assert_eq!(files.iter().filter(|f| f.ends_with(".c")).count(), 1, "{id}: {files:?}");
            assert!(!files.iter().any(|f| f.ends_with(".wasm") || f.ends_with(".js")), "{id}: {files:?}");
            let in_c = parse(&cb.table);

            let (w, cf) = (only_flow(&wasm, c_name), only_flow(&in_c, c_name));
            assert_eq!(shape(w), shape(cf), "{id}: the table of C and of WASM");
            for (i, (input, offset)) in params(id).iter().enumerate() {
                for flow in [w, cf] {
                    let fields = flow["params"]["fields"].as_array().unwrap_or_else(|| panic!("{id}: {flow}"));
                    assert_eq!(fields.len(), params(id).len(), "{id}: {flow}");
                    // Without `@param`: the name, the type and the position, and nothing else.
                    let field = fields[i].as_object().unwrap();
                    assert_eq!(field.len(), 3, "{id}: {field:?}");
                    assert_eq!(field["offset"], *offset, "{id}: {field:?}");
                    assert!(field.values().any(|v| v == input), "{id}: {field:?}");
                }
            }
        }
    });
}

/// `aud` is `export` with some entries left out: no other value differs.
fn part_of(aud: &Value, export: &Value) -> bool {
    match (aud, export) {
        (Value::Object(a), Value::Object(b)) => a.iter().all(|(k, v)| b.get(k).is_some_and(|w| part_of(v, w))),
        (Value::Array(a), Value::Array(_)) if a.is_empty() => true,
        (Value::Array(a), Value::Array(b)) => a.len() == b.len() && a.iter().zip(b).all(|(v, w)| part_of(v, w)),
        (a, b) => a == b,
    }
}

/// The table of `onsa build` for the `.wasm` of the same flow with `@export` (and `@param`).
fn of_the_export(dir: &Path, id: &str, source: &str) -> Value {
    let dir = dir.join(id);
    std::fs::create_dir_all(&dir).unwrap();
    let manifest = format!(
        "[package]\nname = \"{id}\"\nedition = \"2026\"\n\n[export]\nprefix = \"play_\"\n\n\
         [targets.w]\nkind = \"wasm-worklet\"\n"
    );
    std::fs::write(dir.join("onsa.toml"), manifest).unwrap();
    std::fs::write(dir.join(format!("{id}.onsa")), source).unwrap();
    let out = dir.join("out");
    let opts = BuildOptions { target: "w".into(), out: Some(out.clone()), ..Default::default() };
    if let Err(e) = onsa_driver::build(Some(&dir), &opts) {
        panic!("{id}: {}", say(&e));
    }
    section(&std::fs::read(out.join(format!("play_{id}.wasm"))).unwrap())
}

#[test]
fn the_table_is_that_of_the_export_of_the_same_flow() {
    onsa_diag::stack::run(|| {
        let dir = c::scratch_dir("onsa_test", "audition_table");
        let param = "@param(min: -100.0, max: 100.0, default: 0.0) ";
        let export =
            |src: &str, flow: &str| src.replace(&format!("flow {flow}("), &format!("@export\npub flow {flow}("));
        // With no `param` input: the whole table is the same.
        let (loaded, a) = clean(single("acc", ACC));
        let aud = parse(&built(&loaded, &a, "acc", AuditionForm::Wasm).table);
        assert_eq!(aud, of_the_export(&dir, "acc", &export(ACC, "acc")));
        // Without `@param`: only the information of the parameter is left out.
        let knob = KNOB
            .replace("pub flow knob(", "@export\npub flow knob(")
            .replace("gain: F32", &format!("{param}gain: F32"))
            .replace("inv: Bool", "@param(default: false) inv: Bool")
            .replace("add: U32", "@param(min: 0, max: 100, default: 0) add: U32");
        let det = export(DET, "det").replace("k: F32", &format!("{param}k: F32"));
        let tick = export(TICK, "tick").replace("v: U32", "@param(min: 0, max: 100, default: 0) v: U32");
        for (id, src, source) in [("knob", KNOB, knob), ("det", DET, det), ("tick", TICK, tick)] {
            let (loaded, a) = clean(single(id, src));
            let aud = parse(&built(&loaded, &a, id, AuditionForm::Wasm).table);
            let full = of_the_export(&dir, id, &source);
            assert!(part_of(&aud, &full) && aud != full, "{id}:\n{aud}\n{full}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    });
}

#[test]
fn only_the_chosen_flow_is_in_the_output() {
    onsa_diag::stack::run(|| {
        let (loaded, a) = clean(single("user", USER));
        for form in [AuditionForm::C, AuditionForm::Wasm] {
            let solo = built(&loaded, &a, "solo", form);
            only_flow(&parse(&solo.table), "play_solo");
            for other in ["play_other", "play_helper", "play_inner"] {
                assert!(!solo.table.contains(other), "{other}: {}", solo.table);
                for (file, bytes) in &solo.files {
                    assert!(!bytes.windows(other.len()).any(|w| w == other.as_bytes()), "{other} in {file}");
                }
            }
        }
        // A flow with `@export` can be chosen too, with the same fixed prefix.
        only_flow(&parse(&built(&loaded, &a, "other", AuditionForm::C).table), "play_other");
    });
}

// ---- the stops ------------------------------------------------------------------------------------

struct Stop {
    id: &'static str,
    flow: &'static str,
    code: Code,
    /// The text before the place, and the text at it. `None`: `@export` puts it at its own mark
    /// (§11.9), which these flows do not have, and the text of the spec gives no other place.
    at: Option<(&'static str, &'static str)>,
    src: &'static str,
}

const STOPS: &[Stop] = &[
    Stop {
        id: "key_param",
        flow: "kp",
        code: Code::E0320,
        at: Some(("(@param(min: 0.0, max: 1.0, default: 0.5) ", "new")),
        src: "flow kp(@param(min: 0.0, max: 1.0, default: 0.5) new: F32 at param, x: F32 at sample) -> F32 at sample {\n  x * new\n}\n",
    },
    Stop {
        id: "key_init",
        flow: "ki",
        code: Code::E0320,
        at: Some(("ki(", "class")),
        src: "flow ki(class: F32 at init, x: F32 at sample) -> F32 at sample {\n  x * class\n}\n",
    },
    Stop {
        id: "key_output_field",
        flow: "ko",
        code: Code::E0320,
        at: Some(("-> ", "Two")),
        src: "pub struct Two {\n  ok: F32,\n  and: F32,\n}\n\nflow ko(x: F32 at sample) -> Two at sample {\n  Two { ok: x, and: x }\n}\n",
    },
    Stop {
        id: "init_array",
        flow: "ia",
        code: Code::E0200,
        at: Some(("t: ", "[F32; 2]")),
        src: "flow ia(t: [F32; 2] at init, x: F32 at sample) -> F32 at sample {\n  x * t[0]\n}\n",
    },
    Stop {
        id: "init_struct",
        flow: "ist",
        code: Code::E0200,
        at: Some(("c: ", "Cfg")),
        src: "pub struct Cfg {\n  k: F32,\n}\n\nflow ist(c: Cfg at init, x: F32 at sample) -> F32 at sample {\n  x * c.k\n}\n",
    },
    Stop {
        id: "init_tuple",
        flow: "it",
        code: Code::E0200,
        at: Some(("t: ", "(F32, F32)")),
        src: "flow it(t: (F32, F32) at init, x: F32 at sample) -> F32 at sample {\n  x * t.0\n}\n",
    },
    Stop {
        id: "init_unit",
        flow: "iu",
        code: Code::E0810,
        at: Some(("u: ", "()")),
        src: "flow iu(u: () at init, x: F32 at sample) -> F32 at sample {\n  x\n}\n",
    },
    Stop {
        id: "event_in_struct",
        flow: "es",
        code: Code::E0810,
        at: Some(("n: ", "Note")),
        src: "pub struct Note: Default {\n  v: F32,\n}\n\nflow es(n: Note at event, x: F32 at sample) -> F32 at sample {\n  x + (n at sample).v\n}\n",
    },
    Stop {
        id: "event_in_u64",
        flow: "eu",
        code: Code::E0810,
        at: Some(("n: ", "U64")),
        src: "flow eu(n: U64 at event, x: F32 at sample) -> F32 at sample {\n  x\n}\n",
    },
    Stop {
        id: "event_out_i64",
        flow: "eo",
        code: Code::E0810,
        at: Some(("-> ", "I64")),
        src: "flow eo(x: I64 at sample) -> I64 at event {\n  if x > 0 { Some(x) } else { None }\n}\n",
    },
    Stop {
        id: "slow_input",
        flow: "si",
        code: Code::E0810,
        at: None,
        src: "flow si(x: F32 at (sample / 4)) -> F32 at sample {\n  x at sample\n}\n",
    },
    Stop {
        id: "fast_output",
        flow: "fo",
        code: Code::E0810,
        at: None,
        src: "flow fo(x: F32 at sample) -> F32 at (sample * 2) {\n  [x, x]\n}\n",
    },
    Stop {
        id: "two_at_once",
        flow: "tw",
        code: Code::E0320,
        at: Some(("tw(", "new")),
        src: "pub struct Cfg {\n  k: F32,\n}\n\nflow tw(new: Cfg at init, x: F32 at sample) -> F32 at sample {\n  x * new.k\n}\n",
    },
];

fn stopped(loaded: &Loaded, a: &Analyzed, flow: &str, form: AuditionForm) -> Vec<Diagnostic> {
    match audition(loaded, a, flow, form) {
        Err(BuildError::Diagnostics { diagnostics, .. }) => diagnostics,
        Err(e) => panic!("{flow}: {}", say(&e)),
        Ok(_) => panic!("{flow}: built"),
    }
}

/// R-660 (§4.1, §12.5, §14.4, §18.1). Each array is 1 GiB and none lives in
/// the state. The one stage that declares them needs 5 GiB of stack (R-666):
/// only the WASM build runs out of address space for it.
#[test]
fn wasm_stack_exceeds_the_address_space() {
    onsa_diag::stack::run(|| {
        let src = "flow big(x: F32 at sample) -> F32 at sample {
  let a = [x; 268435456]
  let b = [x; 268435456]
  let c = [x; 268435456]
  let d = [x; 268435456]
  let e = [x; 268435456]
  a[0] + b[1] + c[2] + d[3] + e[4]
}";
        let (loaded, a) = clean(single("big_state", src));
        built(&loaded, &a, "big", AuditionForm::C);
        let ds = stopped(&loaded, &a, "big", AuditionForm::Wasm);
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert_eq!(ds[0].code, Code::E0200);
    });
}

/// §11.3, §11.6, §11.9, §11.11, §14.2: what `@export` refuses of the shape of a flow stops the build
/// too, with the same code, place and message and a note at the name of the flow. `onsa check` says
/// nothing of the flow without `@export`.
#[test]
fn what_export_refuses_of_the_shape_stops_the_build() {
    onsa_diag::stack::run(|| {
        const ADDED: &str = "@export\npub ";
        for s in STOPS {
            let head = format!("flow {}(", s.flow);
            let added_at = s.src.find(&head).unwrap();
            let name_at = added_at + "flow ".len();
            let (_, b) = analyzed(single(s.id, &s.src.replace(&head, &format!("{ADDED}{head}"))));
            assert_eq!(b.diagnostics.len(), 1, "{}: {:?}", s.id, b.diagnostics);
            let exported = &b.diagnostics[0];
            assert_eq!(exported.code, s.code, "{}: {exported:?}", s.id);
            // A place in the source with `@export`, as a place in the source without.
            let back = |at: u32| {
                let at = at as usize;
                if at >= added_at + ADDED.len() { at - ADDED.len() } else { at }
            };
            let (loaded, a) = clean(single(s.id, s.src));
            for form in [AuditionForm::C, AuditionForm::Wasm] {
                let found = stopped(&loaded, &a, s.flow, form);
                assert_eq!(found.len(), 1, "{}: {found:?}", s.id);
                let d = &found[0];
                assert_eq!((d.code, &d.message), (s.code, &exported.message), "{}: {d:?}", s.id);
                if let Some((before, text)) = s.at {
                    let start = s.src.find(&format!("{before}{text}")).unwrap() + before.len();
                    let got = (d.span.start as usize, d.span.end as usize);
                    assert_eq!(got, (start, start + text.len()), "{}: {d:?}", s.id);
                    assert_eq!(got.0, back(exported.span.start), "{}: {d:?}", s.id);
                }
                let mut notes: Vec<(Option<usize>, &str)> =
                    d.notes.iter().map(|n| (n.span.map(|p| p.start as usize), n.message.as_str())).collect();
                for n in &exported.notes {
                    let want = (n.span.map(|p| back(p.start)), n.message.as_str());
                    let i = notes.iter().position(|x| *x == want);
                    notes.remove(i.unwrap_or_else(|| panic!("{}: no note {want:?}: {d:?}", s.id)));
                }
                assert_eq!(notes.len(), 1, "{}: one added note: {d:?}", s.id);
                assert_eq!(notes[0].0, Some(name_at), "{}: {d:?}", s.id);
                let fixes = |d: &Diagnostic, at: &dyn Fn(u32) -> usize| {
                    let edit = |e: &onsa_diag::Edit| (at(e.span.start), at(e.span.end), e.replace.clone());
                    let one =
                        |f: &onsa_diag::Fix| (f.title().to_string(), f.edits().iter().map(edit).collect::<Vec<_>>());
                    d.fixes.iter().map(one).collect::<Vec<_>>()
                };
                if s.at.is_some() {
                    assert_eq!(d.found, exported.found, "{}: {d:?}", s.id);
                }
                assert_eq!(fixes(d, &|at| at as usize), fixes(exported, &back), "{}: {d:?}", s.id);
            }
        }
    });
}

/// §11.7 (S-1509): a `param` input without an attribute is of a type `@param` goes on, or the build
/// stops as it does where `@param` is on it.
#[test]
fn a_param_input_is_of_a_type_param_goes_on() {
    onsa_diag::stack::run(|| {
        const ATTR: &str = "@param(min: 0.0, max: 1.0, default: 0.0) ";
        const TYPES: &str = "pub struct Coef {\n  a: F32,\n}\n\npub enum Mode {\n  Low,\n  High,\n}\n\n";
        let src = |attr: &str, ty: &str| {
            format!("{TYPES}flow p({attr}s: {ty} at param, x: F32 at sample) -> F32 at sample {{\n  x\n}}\n")
        };
        for ty in ["(F32, F32)", "Option[F32]", "Mode", "()", "I64", "Char"] {
            let (_, b) = analyzed(single("param_type", &src(ATTR, ty)));
            assert_eq!(b.diagnostics.len(), 1, "{ty}: {:?}", b.diagnostics);
            let marked = &b.diagnostics[0];
            let plain = src("", ty);
            let start = plain.find(&format!("s: {ty}")).unwrap() + "s: ".len();
            let (loaded, a) = clean(single("param_type", &plain));
            for form in [AuditionForm::C, AuditionForm::Wasm] {
                let found = stopped(&loaded, &a, "p", form);
                assert_eq!(found.len(), 1, "{ty}: {found:?}");
                let d = &found[0];
                assert_eq!((d.code, &d.message), (Code::E0809, &marked.message), "{ty}: {d:?}");
                assert_eq!((d.span.start as usize, d.span.end as usize), (start, start + ty.len()), "{ty}: {d:?}");
            }
        }
        for ty in ["Bool", "I8", "I16", "I32", "U8", "U16", "U32", "F32", "F64"] {
            let (loaded, a) = clean(single("param_type", &src("", ty)));
            for form in [AuditionForm::C, AuditionForm::Wasm] {
                built(&loaded, &a, "p", form);
            }
        }
    });
}

/// §11.7 (S-1509 J2, S-1515): a struct or an array of knob types without `@param` is a `param` input that builds.
#[test]
fn a_group_of_knob_types_without_param_builds() {
    onsa_diag::stack::run(|| {
        for ty in ["[F32; 2]", "Coef"] {
            let src = format!(
                "pub struct Coef {{\n  a: F32,\n}}\n\nflow p(s: {ty} at param, x: F32 at sample) -> F32 at sample {{\n  x\n}}\n"
            );
            let (loaded, a) = clean(single("param_group", &src));
            for form in [AuditionForm::C, AuditionForm::Wasm] {
                built(&loaded, &a, "p", form);
            }
        }
    });
}

/// Each flow answers for itself.
#[test]
fn only_the_chosen_flow_is_judged() {
    onsa_diag::stack::run(|| {
        let src = r#"pub struct Cfg {
  k: F32,
}

flow ki(class: F32 at init, x: F32 at sample) -> F32 at sample {
  x * class
}

flow ist(c: Cfg at init, x: F32 at sample) -> F32 at sample {
  x * c.k
}

flow good(x: F32 at sample) -> F32 at sample {
  x
}
"#;
        let (loaded, a) = clean(single("two_stops", src));
        for (flow, code) in [("ki", Code::E0320), ("ist", Code::E0200)] {
            for form in [AuditionForm::C, AuditionForm::Wasm] {
                let found = stopped(&loaded, &a, flow, form);
                assert_eq!(found.iter().map(|d| d.code).collect::<Vec<_>>(), [code], "{flow}: {found:?}");
            }
        }
        for form in [AuditionForm::C, AuditionForm::Wasm] {
            built(&loaded, &a, "good", form);
        }
    });
}

/// An error of the analysis anywhere in the package stops the build, with every diagnostic.
#[test]
fn an_error_elsewhere_in_the_package_stops_the_build() {
    onsa_diag::stack::run(|| {
        let good = "flow good(x: F32 at sample) -> F32 at sample {\n  x\n}\n";
        let other = "flow bad(x: F32 at sample) -> F32 at sample {\n  1\n}\n\npub fn worse() -> U32 {\n  true\n}\n";
        let (loaded, a) = analyzed(package("bad", "", &[("a.onsa", good), ("b.onsa", other)]));
        let places = |ds: &[Diagnostic]| ds.iter().map(|d| (d.code, d.span.start)).collect::<Vec<_>>();
        assert_eq!(a.diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(), [Code::E0401, Code::E0401]);
        for form in [AuditionForm::C, AuditionForm::Wasm] {
            assert_eq!(places(&stopped(&loaded, &a, "good", form)), places(&a.diagnostics));
        }
    });
}

// ---- the names (§18.2) ------------------------------------------------------------------------------

fn usage(loaded: &Loaded, a: &Analyzed, name: &str) -> String {
    match audition(loaded, a, name, AuditionForm::C) {
        Err(BuildError::Usage(m)) => m,
        Err(e) => panic!("{name}: {}", say(&e)),
        Ok(_) => panic!("{name}: built"),
    }
}

fn chosen(loaded: &Loaded, a: &Analyzed, name: &str, c_name: &str) {
    only_flow(&parse(&built(loaded, a, name, AuditionForm::C).table), c_name);
}

const VOICE: &str = "flow voice(x: F32 at sample) -> F32 at sample {\n  x\n}\n";
const ONE: &str = "flow x(v: F32 at sample) -> F32 at sample {\n  v\n}\n";
const NAMES: &[(&str, &str)] = &[("a.onsa", VOICE), ("b.onsa", VOICE), ("dsp.onsa", ONE), ("main.onsa", MAIN)];

#[test]
fn a_name_in_the_package() {
    onsa_diag::stack::run(|| {
        let (loaded, a) = clean(package("two", "", NAMES));
        let two = usage(&loaded, &a, "voice");
        assert!(two.contains("a.voice") && two.contains("b.voice"), "{two}");
        chosen(&loaded, &a, "a.voice", "play_voice");
        chosen(&loaded, &a, "b.voice", "play_voice");
        chosen(&loaded, &a, "x", "play_x");
        chosen(&loaded, &a, "dsp.x", "play_x");
        // No such name, a function, and a name that a `use` brings in.
        for name in ["nope", "a.nope", "nope.voice", "helper", "main.helper", "main.x"] {
            usage(&loaded, &a, name);
        }
    });
}

/// With a file passed, the range is its module.
#[test]
fn a_name_with_a_file_passed() {
    onsa_diag::stack::run(|| {
        let dir = c::scratch_dir("onsa_test", "audition_names");
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("onsa.toml"), "[package]\nname = \"two\"\nedition = \"2026\"\n").unwrap();
        for (file, text) in NAMES {
            std::fs::write(dir.join(file), text).unwrap();
        }
        let load = |file: &str| {
            let mut loaded = onsa_driver::load(Some(&dir.join(file))).unwrap();
            let a = analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
            assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
            (loaded, a)
        };
        let (loaded, a) = load("main.onsa");
        // Outside the range and in another module: its path is listed. A path that is not the file's
        // module is an error of use too.
        let outside = usage(&loaded, &a, "x");
        assert!(outside.contains("dsp.x"), "{outside}");
        usage(&loaded, &a, "dsp.x");
        let (loaded, a) = load("dsp.onsa");
        chosen(&loaded, &a, "x", "play_x");
        chosen(&loaded, &a, "dsp.x", "play_x");
        usage(&loaded, &a, "a.voice");
        let _ = std::fs::remove_dir_all(&dir);
    });
}
