//! The `.wasm` of exported flows with grouped, array and enum knobs, and of flat ones (M11-05 U4a/t; spec §14.4 the custom section `onsa`, `params.fields[]` (one row a knob or a `@host` input, the order of the
//! fields of `Params`, `name`, `offset`, `ty`, `param` with `values` of an enum, `host`; no `step` where none is written), `_param_index`, the direct calls of the module; §14.2 `onsa_param_info`,
//! `_params_default`, `onsa_host_info`; §11.7 the knobs, the outermost `default`, the IDs, the display texts and groups, the types of an enum; S-1515, S-1516, S-1619, S-1620, S-1621 (3)). By hand from the text;
//! no golden. The offsets are C's natural alignment on wasm32, the number of an ID is computed here by the rule of §11.7 (FNV-1a, low 30 bits). The flows have an `F64` output, so that no wrapper takes them
//! (§14.4 "載る flow"). Not asked, because the text does not fix it: the spelling of a number (`1` or `1.0`), the order of the keys, keys beside those named, the `scale` of a `Bool` row.
//! Tests that the implementation does not pass yet carry `#[ignore = "<work>: ..."]`.

use std::io::Write as _;
use std::process::{Command, Stdio};

use serde_json::{Map, Value, json};

use crate::package_header_files::{built, manifest, package};

const WEB: &str = "\n[targets.web]\nkind = \"wasm-worklet\"\n";

/// Reads the section `onsa`; for every flow, `_params_default` on bytes of 0xA5 and `_param_index` of the numbers asked; then the runs: each `write` puts the values at the offsets of the rows (by `ty`),
/// each `process` passes `params` or 0 and gives back the `F64` samples of the output. All memory is in pages added by `memory.grow` (§14.4).
const HOST: &str = r#"
const asked = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
const module = new WebAssembly.Module(require('node:fs').readFileSync(process.argv[1]));
const sections = WebAssembly.Module.customSections(module, 'onsa');
const info = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(sections[0]));
const answer = { sections: sections.length, info, defaults: {}, index: {}, runs: [] };
const set = { F32: 'setFloat32', F64: 'setFloat64', U8: 'setUint8', Bool: 'setUint8', I16: 'setInt16', U16: 'setUint16', I32: 'setInt32', U32: 'setUint32' };
function start(name) {
  const flow = info.flows.find((f) => f.name === name);
  const w = new WebAssembly.Instance(module).exports;
  const page = w.memory.grow(2) * 65536;
  const at = { state: page, bulk: page + 32768, params: page + 40000, input: page + 60000, output: page + 90000 };
  if (flow.size > 32768 || flow.params.size > 20000) throw Error(name + ': too large for the layout of this test');
  return { flow, w, at };
}
for (const [name, numbers] of Object.entries(asked.numbers)) {
  const { flow, w, at } = start(name);
  const bytes = new Uint8Array(w.memory.buffer, at.params, flow.params.size);
  bytes.fill(0xa5);
  w[name + '_params_default'](at.params);
  answer.defaults[name] = [...bytes];
  answer.index[name] = numbers.map((n) => w[name + '_param_index'](n));
}
for (const run of asked.runs) {
  const { flow, w, at } = start(run.flow);
  const view = new DataView(w.memory.buffer);
  if (w[run.flow + '_init'](at.state, at.bulk, 48000) !== 0) throw Error(run.flow + ': init');
  const out = [];
  for (const step of run.steps) {
    if (step.defaults) {
      new Uint8Array(w.memory.buffer, at.params, flow.params.size).fill(0xa5);
      w[run.flow + '_params_default'](at.params);
    }
    for (const [name, value] of step.write ?? []) {
      const row = flow.params.fields.find((r) => r.name === name);
      view[set[row.ty]](at.params + row.offset, value, true);
    }
    step.input.forEach((v, i) => view.setFloat64(at.input + 8 * i, v, true));
    const status = w[run.flow + '_process'](at.state, step.null ? 0 : at.params, at.input, at.output, step.input.length);
    if (status !== 0) throw Error(run.flow + ': process ' + status);
    out.push(step.input.map((_, i) => view.getFloat64(at.output + 8 * i, true)));
  }
  answer.runs.push(out);
}
process.stdout.write(JSON.stringify(answer));
"#;

/// The default of a `@host` input of each kind (§11.7).
fn host_default(kind: &str) -> f64 {
    match kind {
        "tempo" => 120.0,
        "beat" | "bar_start" => 0.0,
        "sig_num" | "sig_den" => 4.0,
        _ => panic!("no kind {kind}"),
    }
}

/// §11.7: FNV-1a of the string ID, the low 30 bits.
fn number_of(id: &str) -> u32 {
    id.bytes().fold(0x811C_9DC5_u32, |h, b| (h ^ u32::from(b)).wrapping_mul(0x0100_0193)) & 0x3FFF_FFFF
}

/// A row of `params.fields[]`: of a knob (`host` is `None`) or of a `@host` input.
struct Row {
    name: String,
    id: String,
    ty: &'static str,
    offset: u64,
    host: Option<&'static str>,
    param: Map<String, Value>,
}

#[allow(clippy::too_many_arguments)]
fn knob(name: &str, id: &str, ty: &'static str, offset: u64, label: &str, group: &str, unit: &str, rest: Value) -> Row {
    let mut param = Map::new();
    param.insert("id".into(), json!(id));
    param.insert("number".into(), json!(number_of(id)));
    param.insert("unit".into(), json!(unit));
    param.insert("label".into(), json!(label));
    param.insert("group".into(), json!(group));
    param.extend(rest.as_object().expect("the values of a knob").clone());
    Row { name: name.into(), id: id.into(), ty, offset, host: None, param }
}

fn host(name: &str, ty: &'static str, offset: u64, kind: &'static str) -> Row {
    Row { name: name.into(), id: String::new(), ty, offset, host: Some(kind), param: Map::new() }
}

/// The values of a number with no `step` written.
fn range(min: f64, max: f64, def: f64) -> Value {
    json!({ "min": min, "max": max, "default": def, "scale": "linear" })
}

fn log(min: f64, max: f64, def: f64) -> Value {
    json!({ "min": min, "max": max, "default": def, "scale": "log" })
}

fn stepped(min: f64, max: f64, def: f64, step: f64) -> Value {
    json!({ "min": min, "max": max, "default": def, "step": step, "scale": "linear" })
}

/// A `Bool`: `default` only (§14.2 `v.b`). Its `scale` is not compared.
fn boolean(def: bool) -> Value {
    json!({ "default": def })
}

/// An enum (§14.4): `min`, `max`, `default` are IDs, `values` in the order of declaration; no `step` (S-1621 (3)).
fn choice(def: u64, texts: &[&str]) -> Value {
    let values: Vec<Value> = texts.iter().enumerate().map(|(i, t)| json!({ "id": i, "label": t })).collect();
    json!({ "min": 0, "max": texts.len() - 1, "default": def, "scale": "linear", "values": values })
}

/// Equal as JSON, a number by its value and not by its spelling.
fn same(got: &Value, want: &Value) -> bool {
    match (got, want) {
        (Value::Number(a), Value::Number(b)) => a.as_f64() == b.as_f64(),
        (Value::Array(a), Value::Array(b)) => a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b)),
        (Value::Object(a), Value::Object(b)) => {
            a.len() == b.len() && a.iter().all(|(k, v)| b.get(k).is_some_and(|w| same(v, w)))
        }
        (a, b) => a == b,
    }
}

/// A flow of the expected section: the C name, the size and alignment of `Params` and its rows.
struct Flow {
    name: &'static str,
    size: u64,
    align: u64,
    rows: Vec<Row>,
}

impl Flow {
    /// The numbers to ask `_param_index`: of each knob, then of what must not be found (a code path that is not the ID, the name of a `@host`, a number that no knob has); and the answers.
    fn index(&self) -> (Vec<u32>, Vec<i64>) {
        let knobs: Vec<&Row> = self.rows.iter().filter(|r| r.host.is_none()).collect();
        let mut numbers: Vec<u32> = knobs.iter().map(|r| number_of(&r.id)).collect();
        let mut want: Vec<i64> = (0..knobs.len() as i64).collect();
        for r in &self.rows {
            if r.host.is_some() || !knobs.iter().any(|k| k.id == r.name) {
                numbers.push(number_of(&r.name));
                want.push(-1);
            }
        }
        numbers.push(u32::MAX);
        want.push(-1);
        (numbers, want)
    }
}

/// Builds the package for `wasm-worklet` and runs `HOST` on the `.wasm`.
fn run_module(tag: &str, name: &str, files: &[(&str, &str)], flows: &[Flow], runs: Value) -> Value {
    let d = package(tag, &manifest(name, Some("pt_"), WEB), files);
    built(&d, "web");
    let wasm = d.path(&format!("target/web/pt_{name}.wasm"));
    let numbers: Map<String, Value> = flows.iter().map(|f| (f.name.into(), json!(f.index().0))).collect();
    let mut node = Command::new("node")
        .args(["-e", HOST, &wasm])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("node is needed");
    let asked = json!({ "numbers": numbers, "runs": runs });
    node.stdin.take().unwrap().write_all(asked.to_string().as_bytes()).unwrap();
    let out = node.wait_with_output().expect("run node");
    assert!(out.status.success(), "node: {}", out.status);
    serde_json::from_slice(&out.stdout).expect("JSON from node")
}

/// The rows of each flow in the section: the size and alignment of `params`, then one row each, in order.
fn check_rows(answer: &Value, flows: &[Flow]) {
    assert_eq!(answer["sections"], 1, "one section `onsa`");
    let all = answer["info"]["flows"].as_array().expect("flows");
    let mut wrong = String::new();
    for f in flows {
        let got = all.iter().find(|g| g["name"] == f.name).unwrap_or_else(|| panic!("no flow {}", f.name));
        let params = &got["params"];
        if params["size"] != f.size || params["align"] != f.align {
            wrong += &format!("{}: size {} align {}\n", f.name, params["size"], params["align"]);
        }
        let rows = params["fields"].as_array().unwrap_or_else(|| panic!("{}: no fields: {got}", f.name));
        let names: Vec<&str> = rows.iter().map(|r| r["name"].as_str().unwrap_or("?")).collect();
        let want_names: Vec<&str> = f.rows.iter().map(|r| r.name.as_str()).collect();
        assert_eq!(names, want_names, "{}: the rows and their order", f.name);
        for (got, want) in rows.iter().zip(&f.rows) {
            let at = format!("{}.{}", f.name, want.name);
            if got["ty"] != want.ty || got["offset"] != want.offset {
                wrong += &format!("{at}: ty {} offset {}\n", got["ty"], got["offset"]);
            }
            if let Some(kind) = want.host {
                if got["host"] != kind || got.get("param").is_some() {
                    wrong += &format!("{at}: not a row of the host kind {kind}: {got}\n");
                }
                continue;
            }
            let mut param = got["param"].clone();
            if want.ty == "Bool" {
                param.as_object_mut().map(|p| p.remove("scale"));
            }
            if got.get("host").is_some() || !same(&param, &Value::Object(want.param.clone())) {
                wrong += &format!("{at}:\n  got  {got}\n  want {}\n", Value::Object(want.param.clone()));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// `Params` after `_params_default`: each knob has its `default` (an enum the ID), each `@host` the default of its kind (§14.2).
fn check_defaults(answer: &Value, flows: &[Flow]) {
    let mut wrong = String::new();
    for f in flows {
        let bytes: Vec<u8> = serde_json::from_value(answer["defaults"][f.name].clone()).expect("bytes");
        assert_eq!(bytes.len() as u64, f.size, "{}", f.name);
        for r in &f.rows {
            let b = &bytes[r.offset as usize..];
            let got = match r.ty {
                "F32" => f64::from(f32::from_le_bytes(b[..4].try_into().unwrap())),
                "F64" => f64::from_le_bytes(b[..8].try_into().unwrap()),
                "U8" | "Bool" => f64::from(b[0]),
                "I16" => f64::from(i16::from_le_bytes(b[..2].try_into().unwrap())),
                "U16" => f64::from(u16::from_le_bytes(b[..2].try_into().unwrap())),
                "I32" => f64::from(i32::from_le_bytes(b[..4].try_into().unwrap())),
                "U32" => f64::from(u32::from_le_bytes(b[..4].try_into().unwrap())),
                ty => panic!("no type {ty}"),
            };
            let want = match r.host {
                Some(kind) => host_default(kind),
                None => {
                    let d = &r.param["default"];
                    d.as_bool().map(|b| f64::from(u8::from(b))).or_else(|| d.as_f64()).expect("a default")
                }
            };
            if got != want {
                wrong += &format!("{}.{}: {got}, not {want}\n", f.name, r.name);
            }
        }
        let want = f.index().1;
        let got: Vec<i64> = serde_json::from_value(answer["index"][f.name].clone()).expect("indices");
        if got != want {
            wrong += &format!("{}_param_index: {got:?}, not {want:?}\n", f.name);
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// The types of the module `kinds`, which `main` uses.
const KINDS: &str = r##"pub enum Mode: Ordinal {
  Low,
  @param(label: "Band pass")
  Band,
  High,
}

pub struct Voice {
  @param(min: 0.0, max: 100.0, default: 4.0)
  gain: F32,
  @param(default: Mode.High)
  mode: Mode,
}
"##;

/// The same flows as the C tables of `knob_table_c.rs` (`rack`, `strip` and `seq` with the examples of §11.7), `live` for the direct calls, and `big` (the enums of 256 and 257 variants, the other `@host` kinds).
const KNOBS: &str = r##"use kinds.{Mode, Voice}

pub enum Shape: Ordinal {
  Sine,
  @param(label: "Tri wave")
  Tri,
  @param(label: "")
  Saw,
  Square,
}

pub struct Env {
  @param(min: 0.0, max: 10.0, default: 1.0, unit: "s", label: "Attack")
  attack: F32,
  @param(min: 0.0, max: 10.0, default: 2.0, label: "")
  decay: F32,
}

pub struct Op {
  @param(default: Shape.Saw)
  shape: Shape,
  @param(default: Env { attack: 3.0, decay: 4.0 }, label: "Envelope")
  env: Env,
  @param(min: 0, max: 100, default: [10, 20], label: "Lv", unit: "%", id: "lvl")
  levels: [I16; 2],
}

pub struct Cell {
  mute: Bool,
}

pub struct Tone {
  @param(min: 20.0, max: 20000.0, default: 500.0, scale: "log")
  cutoff: F32,
}

pub struct Amp {
  @param(min: 0.0, max: 1.0, default: 0.25)
  res: F32,
}

@export
pub flow rack(
  x: F64 at sample,
  @param(label: "Op")
  ops: [Op; 2] at param,
  @param(id: "main.lead", default: Op { shape: Shape.Square, env: Env { attack: 5.0, decay: 6.0 }, levels: [30, 40] })
  lead: Op at param,
  @host(tempo)
  bpm: F64 at param,
  plain: Env at param,
  @param(default: [Shape.Tri, Shape.Sine])
  waves: [Shape; 2] at param,
  @param(id: "", label: "Tone")
  tone: Tone at param,
  @param(id: "")
  amp: Amp at param,
  @param(default: [[Cell { mute: false }, Cell { mute: true }], [Cell { mute: true }, Cell { mute: false }]], label: "Pad")
  cells: [[Cell; 2]; 2] at param,
  @param(default: true, label: "On/Off")
  on: Bool at param,
  @param(min: 0.0, max: 1.0, default: 0.5, label: "")
  gain: F32 at param,
  @host(sig_num)
  num: U16 at param,
) -> F64 at sample {
  x
}

pub struct Band {
  @param(min: 20.0, max: 20000.0, default: 1000.0, unit: "Hz", scale: "log", label: "Freq")
  freq: F32,
  @param(min: -24.0, max: 24.0, default: 0.0, unit: "dB", label: "Gain")
  gain: F32,
}

@export
pub flow strip(
  x: F64 at sample,
  @param(min: -60.0, max: 12.0, default: 0.0, unit: "dB")
  level: F32 at param,
  @param(default: Mode.Low)
  mode: Mode at param,
  @param(label: "EQ")
  eq: [Band; 4] at param,
) -> F64 at sample {
  x
}

pub struct GateKnobs {
  @param(min: -80.0, max: 0.0, default: -40.0, unit: "dB")
  threshold: F32,
}

pub struct ToneKnobs {
  @param(min: 20.0, max: 20000.0, default: 1000.0, unit: "Hz")
  cutoff: F32,
}

const GATE: GateKnobs = GateKnobs { threshold: -30.0 }

@export
pub flow seq(
  x: F64 at sample,
  @param(min: 1, max: 16, default: [4; 4])
  len: [U32; 4] at param,
  @param(default: [[false; 4]; 2])
  steps: [[Bool; 4]; 2] at param,
  @param(id: "gate", default: GATE)
  gate_k: GateKnobs at param,
  @param(id: "")
  tone: ToneKnobs at param,
) -> F64 at sample {
  x
}

pub struct Cfg {
  @param(min: 0, max: 100, default: [6, 7], step: 1)
  taps: [I16; 2],
  @param(default: true)
  on: Bool,
}

rt fn w(m: Mode) -> F64 {
  match m {
    Mode.High => 3.0,
    Mode.Low => 1.0,
    Mode.Band => 2.0,
  }
}

pub flow pick(v: Voice at param) -> F64 at sample {
  w(v.mode)
}

@export
pub flow live(
  x: F64 at sample,
  @param(default: [Voice { gain: 4.0, mode: Mode.High }, Voice { gain: 5.0, mode: Mode.Band }])
  eq: [Voice; 2] at param,
  @param(min: 0.0, max: 9.0, default: [[1.0, 2.0], [3.0, 4.0]])
  grid: [[F32; 2]; 2] at param,
  @param(default: Mode.Band)
  mode: Mode at param,
  @host(tempo)
  bpm: F64 at param,
  cfg: Cfg at param,
  @param(min: 0, max: 100, default: 8)
  k: U8 at param,
) -> F64 at sample {
  let ys = par j in 0 ..< 2 {
    grid[1][j] as F64
  }
  let second = pick~(eq[1])
  match U32.trunc_sat(x) {
    0 => eq[0].gain as F64,
    1 => w(eq[0].mode),
    2 => eq[1].gain as F64,
    3 => second,
    4 => grid[0][0] as F64,
    5 => grid[0][1] as F64,
    6 => ys[0],
    7 => ys[1],
    8 => w(mode),
    9 => bpm,
    10 => cfg.taps[0] as F64,
    11 => cfg.taps[1] as F64,
    12 => if cfg.on { 1.0 } else { 0.0 },
    13 => k as F64,
    _ => -1.0,
  }
}
"##;

/// The flow `big` and its two enums of `V0` to `V255` and to `V256`: `x` below 0.5 gives the ordinal of `a`, else of `b`.
fn big() -> String {
    let variants = |n: usize| (0..n).map(|i| format!("  V{i},\n")).collect::<String>();
    format!(
        "pub enum E256: Ordinal {{\n{}}}\n\npub enum E257: Ordinal {{\n{}}}\n
@export
pub flow big(
  x: F64 at sample,
  @param(default: E256.V255)
  a: E256 at param,
  @param(default: E257.V256)
  b: E257 at param,
  @param(default: true)
  c: Bool at param,
  @host(beat)
  beat: F64 at param,
  @host(bar_start)
  bar: F64 at param,
  @host(sig_den)
  den: U16 at param,
) -> F64 at sample {{
  if x < 0.5 {{
    a.ordinal() as F64
  }} else {{
    b.ordinal() as F64
  }}
}}
",
        variants(256),
        variants(257)
    )
}

const SHAPES: &[&str] = &["Sine", "Tri wave", "Saw", "Square"];
const MODES: &[&str] = &["Low", "Band pass", "High"];

/// `rack` (size by the C layout of its fields: two `op` of 16 bytes, `lead`, `bpm` at 48, `plain` at 56, `waves` at 64, `tone` 68, `amp` 72, `cells` 76, `on` 80, `gain` 84, `num` 88; 96 aligned to 8).
fn rack() -> Flow {
    let mut rows = Vec::new();
    // `ops.0`, `ops.1` and `lead`: (code path, string ID, offset, group, ID of the shape, attack, decay, levels).
    for (path, id, at, group, shape, attack, decay, levels) in [
        ("ops.0", "ops.0", 0, "Op 1", 2, 3.0, 4.0, [10.0, 20.0]),
        ("ops.1", "ops.1", 16, "Op 2", 2, 3.0, 4.0, [10.0, 20.0]),
        ("lead", "main.lead", 32, "lead", 3, 5.0, 6.0, [30.0, 40.0]),
    ] {
        let env = format!("{group}/Envelope");
        rows.push(knob(
            &format!("{path}.shape"),
            &format!("{id}.shape"),
            "U8",
            at,
            "shape",
            group,
            "",
            choice(shape, SHAPES),
        ));
        rows.push(knob(
            &format!("{path}.env.attack"),
            &format!("{id}.env.attack"),
            "F32",
            at + 4,
            "Attack",
            &env,
            "s",
            range(0.0, 10.0, attack),
        ));
        rows.push(knob(
            &format!("{path}.env.decay"),
            &format!("{id}.env.decay"),
            "F32",
            at + 8,
            "decay",
            &env,
            "",
            range(0.0, 10.0, decay),
        ));
        for (i, def) in levels.into_iter().enumerate() {
            let offset = at + 12 + 2 * i as u64;
            let label = format!("Lv {}", i + 1);
            rows.push(knob(
                &format!("{path}.levels.{i}"),
                &format!("{id}.lvl.{i}"),
                "I16",
                offset,
                &label,
                group,
                "%",
                range(0.0, 100.0, def),
            ));
        }
    }
    rows.push(host("bpm", "F64", 48, "tempo"));
    rows.push(knob("plain.attack", "plain.attack", "F32", 56, "Attack", "plain", "s", range(0.0, 10.0, 1.0)));
    rows.push(knob("plain.decay", "plain.decay", "F32", 60, "decay", "plain", "", range(0.0, 10.0, 2.0)));
    rows.push(knob("waves.0", "waves.0", "U8", 64, "waves 1", "", "", choice(1, SHAPES)));
    rows.push(knob("waves.1", "waves.1", "U8", 65, "waves 2", "", "", choice(0, SHAPES)));
    rows.push(knob("tone.cutoff", "cutoff", "F32", 68, "cutoff", "Tone", "", log(20.0, 20000.0, 500.0)));
    rows.push(knob("amp.res", "res", "F32", 72, "res", "", "", range(0.0, 1.0, 0.25)));
    for (i, (a, b, def)) in [(0, 0, false), (0, 1, true), (1, 0, true), (1, 1, false)].into_iter().enumerate() {
        let path = format!("cells.{a}.{b}.mute");
        let group = format!("Pad {} {}", a + 1, b + 1);
        rows.push(knob(&path, &path, "Bool", 76 + i as u64, "mute", &group, "", boolean(def)));
    }
    rows.push(knob("on", "on", "Bool", 80, "On/Off", "", "", boolean(true)));
    rows.push(knob("gain", "gain", "F32", 84, "gain", "", "", range(0.0, 1.0, 0.5)));
    rows.push(host("num", "U16", 88, "sig_num"));
    Flow { name: "pt_rack", size: 96, align: 8, rows }
}

fn strip() -> Flow {
    let mut rows = vec![
        knob("level", "level", "F32", 0, "level", "", "dB", range(-60.0, 12.0, 0.0)),
        knob("mode", "mode", "U8", 4, "mode", "", "", choice(0, MODES)),
    ];
    for i in 0..4 {
        let group = format!("EQ {}", i + 1);
        let (freq, gain) = (format!("eq.{i}.freq"), format!("eq.{i}.gain"));
        rows.push(knob(&freq, &freq, "F32", 8 + 8 * i, "Freq", &group, "Hz", log(20.0, 20000.0, 1000.0)));
        rows.push(knob(&gain, &gain, "F32", 12 + 8 * i, "Gain", &group, "dB", range(-24.0, 24.0, 0.0)));
    }
    Flow { name: "pt_strip", size: 40, align: 4, rows }
}

fn seq() -> Flow {
    let mut rows = Vec::new();
    for i in 0..4 {
        let path = format!("len.{i}");
        rows.push(knob(&path, &path, "U32", 4 * i, &format!("len {}", i + 1), "", "", range(1.0, 16.0, 4.0)));
    }
    for a in 0..2 {
        for b in 0..4 {
            let path = format!("steps.{a}.{b}");
            let label = format!("steps {} {}", a + 1, b + 1);
            rows.push(knob(&path, &path, "Bool", 16 + 4 * a + b, &label, "", "", boolean(false)));
        }
    }
    rows.push(knob(
        "gate_k.threshold",
        "gate.threshold",
        "F32",
        24,
        "threshold",
        "gate_k",
        "dB",
        range(-80.0, 0.0, -30.0),
    ));
    rows.push(knob("tone.cutoff", "cutoff", "F32", 28, "cutoff", "", "Hz", range(20.0, 20000.0, 1000.0)));
    Flow { name: "pt_seq", size: 32, align: 4, rows }
}

/// `eq` is two structs of 8 bytes, `grid` from 16, `mode` 32, `bpm` 40, `cfg` 48 (`taps` 48 and 50, `on` 52, 6 bytes), `k` 54; 56 aligned to 8.
fn live() -> Flow {
    let gain = |p: &str, at, def| {
        knob(p, p, "F32", at, "gain", if at == 0 { "eq 1" } else { "eq 2" }, "", range(0.0, 100.0, def))
    };
    let mode =
        |p: &str, at, def| knob(p, p, "U8", at, "mode", if at == 4 { "eq 1" } else { "eq 2" }, "", choice(def, MODES));
    let mut rows =
        vec![gain("eq.0.gain", 0, 4.0), mode("eq.0.mode", 4, 2), gain("eq.1.gain", 8, 5.0), mode("eq.1.mode", 12, 1)];
    for (i, def) in [1.0, 2.0, 3.0, 4.0].into_iter().enumerate() {
        let (a, b) = (i / 2, i % 2);
        let path = format!("grid.{a}.{b}");
        let label = format!("grid {} {}", a + 1, b + 1);
        rows.push(knob(&path, &path, "F32", 16 + 4 * i as u64, &label, "", "", range(0.0, 9.0, def)));
    }
    rows.push(knob("mode", "mode", "U8", 32, "mode", "", "", choice(1, MODES)));
    rows.push(host("bpm", "F64", 40, "tempo"));
    for (i, def) in [6.0, 7.0].into_iter().enumerate() {
        let path = format!("cfg.taps.{i}");
        let label = format!("taps {}", i + 1);
        rows.push(knob(&path, &path, "I16", 48 + 2 * i as u64, &label, "cfg", "", stepped(0.0, 100.0, def, 1.0)));
    }
    rows.push(knob("cfg.on", "cfg.on", "Bool", 52, "on", "cfg", "", boolean(true)));
    rows.push(knob("k", "k", "U8", 54, "k", "", "", range(0.0, 100.0, 8.0)));
    Flow { name: "pt_live", size: 56, align: 8, rows }
}

/// 256 variants are `U8` (the largest ID is 255), 257 are `U16` (§11.7).
fn big_rows() -> Flow {
    let texts: Vec<String> = (0..257).map(|i| format!("V{i}")).collect();
    let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
    let rows = vec![
        knob("a", "a", "U8", 0, "a", "", "", choice(255, &texts[..256])),
        knob("b", "b", "U16", 2, "b", "", "", choice(256, &texts)),
        knob("c", "c", "Bool", 4, "c", "", "", boolean(true)),
        host("beat", "F64", 8, "beat"),
        host("bar", "F64", 16, "bar_start"),
        host("den", "U16", 24, "sig_den"),
    ];
    Flow { name: "pt_big", size: 32, align: 8, rows }
}

fn grouped() -> Vec<Flow> {
    vec![rack(), strip(), seq(), live(), big_rows()]
}

fn grouped_answer(tag: &str, flows: &[Flow], runs: Value) -> Value {
    let main = format!("{KNOBS}\n{}", big());
    run_module(tag, "knobs", &[("main.onsa", &main), ("kinds.onsa", KINDS)], flows, runs)
}

/// §14.4 (`params.fields[]`: a row each knob or `@host` input in the order of the fields of `Params`, nested and arrays first inside; `name`, `offset`, `ty`, `param` as the row of `_param_info`, `values`,
/// `host`), §11.7 (the IDs, the outermost `default`, the texts and groups, `U8` to 255 and `U16` above), S-1619, S-1621 (3) (`group` in `param`, no `step` of an enum).
#[test]
fn the_section_has_one_row_each_knob_of_grouped_array_and_enum_knobs() {
    let flows = grouped();
    let answer = grouped_answer("wasm_knob_rows", &flows, json!([]));
    check_rows(&answer, &flows);
}

/// The flat knobs: `label` is the name when none is written or it is empty, `group` is "" (§11.7, S-1620), `step` only where written (§14.4). The `Params` is `mix` 0, `wet` 8, `taps` 16, `mute` 17, `pan` 20,
/// `hop` 24, 32 bytes (aligned to 8).
#[test]
fn the_section_names_each_flat_knob_and_has_an_empty_group() {
    let source = r##"@export
pub flow flat(
  x: F64 at sample,
  @param(min: 0.0, max: 1.0, default: 0.5, step: 0.25)
  mix: F32 at param,
  @param(min: 0.0, max: 1.0, default: 0.25, label: "")
  wet: F64 at param,
  @param(min: 0, max: 8, default: 3)
  taps: U8 at param,
  @param(default: true)
  mute: Bool at param,
  @param(min: -1.0, max: 1.0, default: 0.0, label: "Pan", id: "p")
  pan: F32 at param,
  @param(min: 0, max: 8, default: 2, step: 2)
  hop: I32 at param,
) -> F64 at sample {
  x
}
"##;
    let rows = vec![
        knob("mix", "mix", "F32", 0, "mix", "", "", stepped(0.0, 1.0, 0.5, 0.25)),
        knob("wet", "wet", "F64", 8, "wet", "", "", range(0.0, 1.0, 0.25)),
        knob("taps", "taps", "U8", 16, "taps", "", "", range(0.0, 8.0, 3.0)),
        knob("mute", "mute", "Bool", 17, "mute", "", "", boolean(true)),
        knob("pan", "p", "F32", 20, "Pan", "", "", range(-1.0, 1.0, 0.0)),
        knob("hop", "hop", "I32", 24, "hop", "", "", stepped(0.0, 8.0, 2.0, 2.0)),
    ];
    let flows = [Flow { name: "pt_flat", size: 32, align: 8, rows }];
    let answer = run_module("wasm_knob_flat", "flat", &[("main.onsa", source)], &flows, json!([]));
    check_rows(&answer, &flows);
    check_defaults(&answer, &flows);
}

/// §14.4 (the module called directly: `_params_default`, the values written at the `offset` of the rows, `_process`; `_param_index` counts the rows of knobs only), §14.2 (`_params_default` writes the
/// outermost default, an enum its ID, a `@host` the default of its kind; a NULL `params` after `_init` is the defaults). By hand: `out` of `live` at `x` = i is the i-th knob (`w(Low, Band, High)` = 1, 2, 3).
#[test]
fn the_module_takes_the_values_written_at_the_offsets_of_the_rows() {
    let flows = grouped();
    let each: Vec<f64> = (0..14).map(f64::from).collect();
    let written = json!([
        ["eq.0.gain", 41],
        ["eq.0.mode", 0],
        ["eq.1.gain", 51],
        ["eq.1.mode", 2],
        ["grid.0.0", 5],
        ["grid.0.1", 6],
        ["grid.1.0", 7],
        ["grid.1.1", 8],
        ["mode", 0],
        ["bpm", 93.5],
        ["cfg.taps.0", 21],
        ["cfg.taps.1", 22],
        ["cfg.on", 0],
        ["k", 80],
    ]);
    let runs = json!([
        { "flow": "pt_live", "steps": [
            { "null": true, "input": each },
            { "defaults": true, "input": each },
            { "write": written, "input": each },
            { "write": [["grid.1.0", 9]], "input": each },
        ] },
        { "flow": "pt_big", "steps": [
            { "null": true, "input": [0, 1] },
            { "defaults": true, "write": [["a", 128], ["b", 255]], "input": [0, 1] },
            { "write": [["a", 7], ["b", 256]], "input": [0, 1] },
        ] },
    ]);
    let answer = grouped_answer("wasm_knob_calls", &flows, runs);
    check_defaults(&answer, &flows);
    let defaults = json!([4, 3, 5, 2, 1, 2, 3, 4, 2, 120, 6, 7, 1, 8]);
    let new = json!([41, 1, 51, 3, 5, 6, 7, 8, 1, 93.5, 21, 22, 0, 80]);
    let mut one = new.clone();
    one[6] = json!(9);
    let want = json!([[defaults, defaults, new, one], [[255, 256], [128, 255], [7, 256]]]);
    assert!(same(&answer["runs"], &want), "got  {}\nwant {want}", answer["runs"]);
}
