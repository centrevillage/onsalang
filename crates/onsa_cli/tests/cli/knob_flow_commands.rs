//! The knobs of a flow in `onsa interface` and `onsa probe` (M11-05 U1c/t; spec §11.7, §18.2,
//! S-1509 J2, S-1515, S-1516, S-1618, S-1621 (5)). The cases that `onsa check` and `onsa test` see are in
//! `tests/spec/flow/knob_flow_ok.onsa` and `tests/spec/negative/knob_flow_*.onsa`.
//!
//! What the spec fixes, and so what is checked:
//! - §18.2: `onsa interface` lists the knobs of each `@export` flow in the order of the fields of `Params`: the string
//!   ID, the type, the range, `step`, `scale` and the default; an enum has the names and the IDs of its variants in
//!   place of a range. The form of the list (text or JSON) is not fixed: only that the items are there, and the IDs in
//!   that order. In the JSON, the ID is read as a string value of an object that holds the items of its knob.
//! - §11.7: the default of a knob is the outermost `default`.
//! - §18.2: `onsa play` and `onsa probe` (`play` is not in this version, so only `probe` is run) ask the types and the names of the `param` inputs of the flow that they name,
//!   not the ranges and defaults; every `param` input of that flow is a knob (the overlaps of IDs and the limit of
//!   1024 are asked). A knob whose value is not decided is given by an argument (a mistake of the use, exit 2,
//!   without it). The paths of `--set` for grouped knobs are in `knob_run_commands.rs` (M11-05 U4b-1).
//! - `spec/tools.md` §4: diagnostics go to the standard output as `<file>:<line>:<col>: error[<code>]: ...`.
//!
//! Tests that the implementation does not pass yet carry `#[ignore = "<work>: ..."]`.

use serde_json::Value;

use crate::test_support::{Dir, Out, run};

/// 12 frames at 48000 Hz.
const SHORT: &str = "0.00025";

// ---- onsa interface: a package whose types are in another module than the flows

const MANIFEST: &str = "[package]\nname = \"knobs_listed\"\nedition = \"2026\"\n";

const KNOBS: &str = "\
pub enum Mode: Ordinal {
  @param(label: \"Low pass\")
  Low,
  Band,
  High,
}

pub struct Point {
  @param(min: 23.0, max: 19000.0, default: 997.0, scale: \"log\", unit: \"Hz\")
  freq: F32,
}

pub struct Strip {
  @param(min: -83.0, max: 17.0, default: -41.0, step: 0.5)
  threshold: F32,
  mode: Mode,
  on: Bool,
  @param(min: 3, max: 77, step: 2, default: 5)
  order: I32,
}
";

const FLOWS: &str = "\
use knobs.{Mode, Point, Strip}

@export
pub flow strip(
  x: F32 at sample,
  @param(default: Strip { threshold: -29.0, mode: Mode.High, on: true, order: 11 })
  grp: Strip at param,
  eq: [Point; 2] at param,
) -> F32 at sample {
  x
}

pub flow not_exported(
  x: F32 at sample,
  @param(default: Strip { threshold: -29.0, mode: Mode.High, on: true, order: 11 })
  zzz: Strip at param,
) -> F32 at sample {
  x
}
";

/// The knobs of `strip`, in the order of `Params` (which is not the order of the names).
const IDS: [&str; 6] = ["grp.threshold", "grp.mode", "grp.on", "grp.order", "eq.0.freq", "eq.1.freq"];

fn listed(tag: &str, args: &[&str]) -> Out {
    let dir = Dir::bare(tag);
    dir.write("onsa.toml", MANIFEST);
    dir.write("knobs.onsa", KNOBS);
    dir.write("main.onsa", FLOWS);
    let mut all = vec!["interface"];
    all.extend_from_slice(args);
    let out = run(dir.root(), &all);
    assert_eq!(out.code, 0, "exit code (stdout: {}, stderr: {})", out.stdout, out.stderr);
    out
}

#[test]
fn the_text_lists_the_knobs_of_an_exported_flow_in_the_order_of_params() {
    let text = listed("knob_list_text", &[]).stdout;
    let at: Vec<usize> =
        IDS.iter().map(|id| text.find(id).unwrap_or_else(|| panic!("{id} is not listed:\n{text}"))).collect();
    assert!(at.windows(2).all(|w| w[0] < w[1]), "the order of `Params` ({IDS:?}): {at:?}\n{text}");
    // Numbers that only the list of knobs writes (the `@param` of fields are not shown at the type).
    for value in ["-83.0", "19000.0", "997.0"] {
        assert!(text.contains(value), "{value} is not shown:\n{text}");
    }
    // The outermost default replaces the one of the field.
    assert!(!text.contains("-41.0"), "the default of the field is replaced:\n{text}");
    // Knobs of a flow that is not exported are not in the list.
    assert!(!text.contains("zzz."), "not an exported flow:\n{text}");
}

/// Every object that holds `id` as a string value, in the order of the document.
fn entries<'a>(v: &'a Value, ids: &[&str], found: &mut Vec<(String, &'a Value)>) {
    match v {
        Value::Object(map) => {
            for value in map.values() {
                if let Some(s) = value.as_str()
                    && ids.contains(&s)
                    && found.last().is_none_or(|(last, _)| last != s)
                {
                    found.push((s.to_string(), v));
                }
            }
            map.values().for_each(|c| entries(c, ids, found));
        }
        Value::Array(items) => items.iter().for_each(|c| entries(c, ids, found)),
        _ => {}
    }
}

/// Whether `v` holds `want` somewhere: as a string, or as a number or a `Bool` that reads as it.
fn holds(v: &Value, want: &str) -> bool {
    match v {
        Value::Object(map) => map.values().any(|c| holds(c, want)),
        Value::Array(items) => items.iter().any(|c| holds(c, want)),
        Value::String(s) => s == want,
        Value::Number(n) => want.parse::<f64>().ok() == n.as_f64(),
        Value::Bool(b) => want.parse::<bool>().ok() == Some(*b),
        Value::Null => false,
    }
}

#[test]
fn the_json_has_the_items_of_each_knob() {
    let out = listed("knob_list_json", &["--json"]);
    let doc: Value = serde_json::from_str(&out.stdout).unwrap_or_else(|e| panic!("no JSON ({e}): {}", out.stdout));
    let mut found = Vec::new();
    entries(&doc, &IDS, &mut found);
    let order: Vec<&str> = found.iter().map(|(id, _)| id.as_str()).collect();
    assert_eq!(order, IDS, "the knobs in the order of `Params`: {}", out.stdout);
    let knob = |id: &str| found.iter().find(|(i, _)| i == id).unwrap().1;
    let has = |id: &str, wants: &[&str]| {
        for want in wants {
            assert!(holds(knob(id), want), "{id} has no {want}: {}", knob(id));
        }
    };
    has("grp.threshold", &["F32", "-83.0", "17.0", "0.5", "-29.0"]);
    has("grp.mode", &["Low", "Band", "High", "0", "1", "2"]);
    assert_eq!(knob("grp.mode")["default"], "High");
    assert_eq!(
        knob("grp.mode")["values"],
        serde_json::json!([{"name": "Low", "id": 0}, {"name": "Band", "id": 1}, {"name": "High", "id": 2}])
    );
    for key in ["min", "max", "step", "scale"] {
        assert!(knob("grp.mode").get(key).is_none());
    }
    assert_eq!(knob("grp.threshold")["default"], -29.0);
    has("grp.on", &["Bool", "true"]);
    has("grp.order", &["I32", "3", "77", "2", "11"]);
    has("eq.0.freq", &["F32", "23.0", "19000.0", "log", "997.0"]);
    has("eq.1.freq", &["F32", "23.0", "19000.0", "log", "997.0"]);
    assert!(!holds(knob("grp.threshold"), "-41.0"), "the default of the field: {}", knob("grp.threshold"));
    assert!(!out.stdout.contains("zzz."), "not an exported flow: {}", out.stdout);
}

/// §18.2: the length limit on constants does not remove a written attribute key.
#[test]
fn interface_keeps_a_long_input_default() {
    let d = single(
        "knob_long_default",
        "flow f(@param(default: [true; 17]) a: [Bool; 17] at param) -> F32 at sample { 0.0 }",
    );
    let text = run(d.root(), &["interface", "m.onsa"]);
    let json = run(d.root(), &["interface", "--json", "m.onsa"]);
    assert_eq!(text.code, 0, "{}", text.stdout);
    assert_eq!(json.code, 0, "{}", json.stdout);
    let doc: Value = serde_json::from_str(&json.stdout).unwrap();
    let input = &doc["modules"][0]["items"][0]["inputs"][0];
    assert_eq!(input["param"]["default"], "[true; 17]", "{input}");
    assert!(text.stdout.contains("@param(default: [true; 17])"), "{}", text.stdout);
}

/// §11.7: an outer field supplies the whole array, unless the input itself does.
#[test]
fn the_outermost_default_supplies_each_element() {
    let src = r#"pub struct Pair {
  @param(min: 0, max: 10, default: [1, 2])
  gain: [I32; 2],
}
pub struct Rack {
  @param(default: Pair { gain: [3, 4] })
  pair: Pair,
}
@export
pub flow f(
  a: Rack at param,
  @param(default: Rack { pair: Pair { gain: [5, 6] } })
  b: Rack at param,
) -> F32 at sample { 0.0 }
"#;
    let d = single("knob_nested_defaults", src);
    let out = run(d.root(), &["interface", "--json", "m.onsa"]);
    assert_eq!(out.code, 0, "{}", out.stdout);
    let doc: Value = serde_json::from_str(&out.stdout).unwrap();
    let ids = ["a.pair.gain.0", "a.pair.gain.1", "b.pair.gain.0", "b.pair.gain.1"];
    let mut found = Vec::new();
    entries(&doc, &ids, &mut found);
    assert_eq!(found.len(), 4);
    for ((id, row), (want, value)) in found.iter().zip(ids.into_iter().zip([3, 4, 5, 6])) {
        assert_eq!(id, want);
        assert_eq!(row["default"], value);
        assert!(row.get("step").is_none() && row.get("scale").is_none());
    }
}

/// S-1621 (5): the `@param` of fields and variants are not shown at the declarations of the types.
#[test]
fn the_types_alone_show_no_param_of_their_members() {
    let dir = Dir::bare("knob_list_types");
    dir.write("knobs.onsa", KNOBS);
    let out = run(dir.root(), &["interface", "knobs.onsa"]);
    assert_eq!(out.code, 0, "exit code (stdout: {}, stderr: {})", out.stdout, out.stderr);
    for absent in ["@param", "-83.0", "Low pass"] {
        assert!(!out.stdout.contains(absent), "{absent} is shown:\n{}", out.stdout);
    }
}

// ---- onsa probe

fn single(tag: &str, src: &str) -> Dir {
    let d = Dir::bare(tag);
    d.write("m.onsa", src);
    d
}

fn probe(d: &Dir, signal: &str, args: &[&str]) -> Out {
    let mut all = vec!["probe", signal];
    all.extend_from_slice(args);
    all.push("m.onsa");
    run(d.root(), &all)
}

/// Every knob has a default: the outermost default is taken.
const DEFAULTED: &str = "\
pub enum Mode: Ordinal {
  Off,
  Soft,
  Hard,
}

pub struct Gate {
  @param(min: -80.0, max: 0.0, default: -40.0)
  threshold: F32,
}

pub struct Amp {
  @param(min: 0.0, max: 4.0)
  amp: F32,
  mute: Bool,
  mode: Mode,
}

flow g(
  @param(default: Gate { threshold: -30.0 })
  gate: Gate at param,
  @param(default: [Amp { amp: 0.5, mute: false, mode: Mode.Hard }, Amp { amp: 2.0, mute: true, mode: Mode.Soft }])
  amps: [Amp; 2] at param,
) -> F32 at sample {
  let m = match amps[0].mode {
    Mode.Off => 1.0,
    Mode.Soft => 2.0,
    Mode.Hard => 3.0,
  }
  let extra = if amps[1].mute { amps[1].amp } else { 0.0 }
  let y = (gate.threshold + m * 100.0 + amps[0].amp + extra) at sample
  y
}
";

#[test]
fn a_probe_of_grouped_knobs_runs_with_their_defaults() {
    let d = single("knob_probe_defaults", DEFAULTED);
    let out = probe(&d, "g.y", &["--seconds", SHORT, "-o", "out.csv"]);
    assert_eq!(out.code, 0, "exit code (stdout: {}, stderr: {})", out.stdout, out.stderr);
    let text = std::fs::read_to_string(d.root().join("out.csv")).expect("out.csv was written");
    // -30.0 + 3.0 * 100.0 + 0.5 + 2.0, after the line that names the signal.
    assert_eq!(text.lines().skip(1).collect::<Vec<_>>(), vec!["272.5"; 12], "{text}");
}

/// J2 (S-1509): structs of knob types without any `@param` pass; their values have no default, so a run without
/// `--set` is a mistake of the use and not a diagnostic.
const UNDECIDED: &str = "\
pub enum Shape: Ordinal {
  Flat,
  Peak,
}

pub struct Coefficients {
  b0: F32,
  on: Bool,
  steps: [I32; 2],
}

pub struct Section {
  c: Coefficients,
  shape: Shape,
}

flow one(x: F32 at sample, c: Coefficients at param) -> F32 at sample {
  let y = if c.on { x * c.b0 } else { 0.0 }
  y
}

flow many(x: F32 at sample, s: [Section; 2] at param) -> F32 at sample {
  let y = x * s[1].c.b0
  y
}
";

#[test]
fn a_struct_of_knob_types_passes_and_asks_for_its_values() {
    let d = single("knob_probe_undecided", UNDECIDED);
    for signal in ["one.y", "many.y"] {
        let out = probe(&d, signal, &[]);
        assert_eq!(out.code, 2, "{signal} (stdout: {}, stderr: {})", out.stdout, out.stderr);
        assert!(!out.stdout.contains("error["), "{signal}: no diagnostic: {}", out.stdout);
        let ids = if signal == "one.y" { ["c.b0", "c.steps.1"] } else { ["s.0.c.on", "s.1.shape"] };
        for id in ids {
            assert!(out.stderr.contains(id), "{signal}: {}", out.stderr);
        }
    }
}

/// S-1509 J2: an array of `Bool` without `@param` is given element by element.
#[test]
fn supplied_leaf_ids_run_the_elements_of_an_array_knob() {
    let src = "flow q(a: [Bool; 2] at param) -> F32 at sample {
  let y = (if a[0] && !a[1] { 1.0 } else { 0.0 }) at sample
  y
}
";
    let d = single("knob_probe_leaf_ids", src);
    let out = probe(&d, "q.y", &["--set", "a.0=true", "--set", "a.1=false", "--seconds", SHORT, "-o", "out.csv"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let text = std::fs::read_to_string(d.root().join("out.csv")).expect("out.csv was written");
    assert_eq!(text.lines().skip(1).collect::<Vec<_>>(), vec!["1.0"; 12], "{text}");
}

#[test]
fn missing_init_precedes_the_grouped_knob_diagnostic() {
    let src = "flow r(x: F32 at sample, c: F32 at init, @param(default: [true; 2]) a: [Bool; 2] at param) -> F32 at sample { x * c }";
    let d = single("knob_probe_init", src);
    let out = probe(&d, "r.x", &[]);
    assert_eq!(out.code, 2, "{}", out.stdout);
    assert!(out.stderr.contains("missing --set for c"), "{}", out.stderr);
}

const MIXED: &str = "pub struct Flags {
  @param(default: true)
  on: Bool,
}
flow mix(flag: Flags at param, b: Bool at param) -> F32 at sample {
  let y = (if flag.on && b { 1.0 } else { 0.0 }) at sample
  y
}
";

#[test]
fn only_the_flat_value_without_a_default_is_asked() {
    let d = single("knob_probe_mixed", MIXED);
    let out = probe(&d, "mix.y", &[]);
    assert_eq!(out.code, 2, "{}", out.stdout);
    assert!(out.stderr.contains("missing --set for b"), "{}", out.stderr);
    assert!(!out.stdout.contains("error["));
}

#[test]
fn a_flat_value_and_the_default_of_a_group_run_together() {
    let d = single("knob_probe_mixed_run", MIXED);
    let out = probe(&d, "mix.y", &["--set", "b=true", "--seconds", SHORT, "-o", "out.csv"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let text = std::fs::read_to_string(d.root().join("out.csv")).expect("out.csv was written");
    assert_eq!(text.lines().skip(1).collect::<Vec<_>>(), vec!["1.0"; 12], "{text}");
}

/// A flow that `onsa check` accepts and that `probe` refuses with `code`.
fn refused(tag: &str, src: &str, flow: &str, code: &str, set: &[&str]) {
    let d = single(tag, src);
    let out = run(d.root(), &["check", "m.onsa"]);
    assert_eq!(out.code, 0, "{tag}: check accepts it (stdout: {}, stderr: {})", out.stdout, out.stderr);
    let out = probe(&d, &format!("{flow}.y"), set);
    assert_eq!(out.code, 1, "{tag} (stdout: {}, stderr: {})", out.stdout, out.stderr);
    assert!(out.stdout.contains(&format!("error[{code}]")), "{tag}: {code} is reported: {}", out.stdout);
}

#[test]
fn a_struct_with_a_type_that_is_no_knob_is_refused() {
    let wide = "\
pub struct Wide {
  b0: F32,
  n: I64,
}

flow f(x: F32 at sample, w: Wide at param) -> F32 at sample {
  let y = x * w.b0
  y
}
";
    refused("knob_probe_i64", wide, "f", "E0809", &[]);
    let hidden = "\
pub struct Hidden {
  priv b0: F32,
  b1: F32,
}

flow f(x: F32 at sample, h: Hidden at param) -> F32 at sample {
  let y = x * h.b1
  y
}
";
    refused("knob_probe_priv", hidden, "f", "E0809", &[]);
    let params = "\
flow source(x: F32 at sample, g: F32 at param) -> F32 at sample {
  x * g
}

flow f(x: F32 at sample, p: source.Params at param) -> F32 at sample {
  let y = x * p.g
  y
}
";
    refused("knob_probe_params", params, "f", "E0809", &[]);
}

/// The flow that is named counts every `param` input: what `check` accepts for a flow that is not exported is asked
/// here (S-1618, §11.7).
#[test]
fn the_named_flow_has_at_most_1024_knobs() {
    let many = "\
flow f(x: F32 at sample, big: [Bool; 1025] at param) -> F32 at sample {
  let y = if big[0] { x } else { 0.0 }
  y
}
";
    refused("knob_probe_many", many, "f", "E0809", &[]);
}

#[test]
fn the_named_flow_has_no_two_knobs_with_one_id() {
    let overlap = "\
pub struct Tone {
  @param(min: 0.0, max: 1.0, default: 0.5)
  cutoff: F32,
}

flow f(x: F32 at sample, cutoff: F32 at param, @param(id: \"\") tone: Tone at param) -> F32 at sample {
  let y = x * cutoff * tone.cutoff
  y
}
";
    refused("knob_probe_overlap", overlap, "f", "E0809", &["--set", "cutoff=0.5"]);
}

#[test]
fn a_field_with_a_name_of_c_is_refused() {
    let keyword = "\
pub struct Keyword {
  new: F32,
}

flow f(x: F32 at sample, k: Keyword at param) -> F32 at sample {
  let y = x * k.new
  y
}
";
    refused("knob_probe_keyword", keyword, "f", "E0320", &[]);
}

#[test]
fn a_keyword_precedes_an_overlap_in_the_named_flow() {
    let src = r#"pub struct Keyword {
  new: F32,
}

flow f(
  x: F32 at sample,
  k: Keyword at param,
  @param(min: 0.0, max: 1.0, default: 0.5, id: "k.new") q: F32 at param,
) -> F32 at sample {
  let y = x * k.new * q
  y
}
"#;
    let d = single("knob_probe_keyword_overlap", src);
    let out = run(d.root(), &["check", "m.onsa"]);
    assert_eq!(out.code, 0, "{}", out.stdout);
    let out = probe(&d, "f.y", &[]);
    assert_eq!(out.code, 1, "{}", out.stderr);
    assert!(out.stdout.contains("error[E0320]"), "{}", out.stdout);
    assert_eq!(out.stdout.matches("error[").count(), 1, "{}", out.stdout);
}
