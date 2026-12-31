//! The knobs in groups and the enum knobs of the commands that run a flow: `onsa probe --set`, the points of `onsa test --flows` and
//! `onsa build --html` (M11-05 U4b-1/t; spec §11.7, §14.3 the value steps, §18.2, `spec/tools.md` §5 and §6; S-1509 J2, S-1515, S-1516,
//! S-1618 and S-1621 (4)). The harness and `--against` are in `against.rs`, `interface` and the mistakes of a flow that a probe names in
//! `knob_flow_commands.rs`. Every value is worked out by hand from the text.
//!
//! Not asked, because the text does not fix it: the words of a mistake of the use, the number and the order of the points of `--flows`,
//! how the value of an enum is written in the `input` of a failed flow, and what is in the preview page. `onsa play` is not in this
//! version. Tests that the implementation does not pass yet carry `#[ignore = "<work>: ..."]`.

use serde_json::Value;

use crate::package_header_files::{built, manifest, package};
use crate::test_support::{Dir, Out, doc_of, failure_of, run, str_of};

/// 12 frames at 48000 Hz.
const SHORT: &str = "0.00025";

// ---- onsa probe --set

/// Runs `onsa probe <signal> --seconds .. -o out.csv` with each of `sets` as a `--set`, in the package at the root of `d`.
fn probe(d: &Dir, signal: &str, sets: &[&str]) -> Out {
    let _ = std::fs::remove_file(d.root().join("out.csv"));
    let mut args = vec!["probe", signal, "--seconds", SHORT, "-o", "out.csv"];
    sets.iter().for_each(|s| args.extend(["--set", s]));
    run(d.root(), &args)
}

/// The 12 values of the signal, all of them `want` (no signal here changes in time).
fn constant(d: &Dir, signal: &str, sets: &[&str], want: &str) {
    let out = probe(d, signal, sets);
    assert_eq!(out.code, 0, "{signal} {sets:?} (stdout: {}, stderr: {})", out.stdout, out.stderr);
    let text = std::fs::read_to_string(d.root().join("out.csv")).expect("out.csv was written");
    assert_eq!(text.lines().skip(1).collect::<Vec<_>>(), vec![want; 12], "{signal} {sets:?}");
}

/// A mistake of the use (§18.2): exit code 2, a sentence on the standard error and no diagnostic.
fn usage(d: &Dir, signal: &str, set: &str) {
    let out = probe(d, signal, &[set]);
    assert_eq!(out.code, 2, "--set {set:?} (stdout: {}, stderr: {})", out.stdout, out.stderr);
    assert!(!out.stderr.trim().is_empty(), "--set {set:?} says nothing");
    assert!(!out.stdout.contains("error["), "--set {set:?}: {}", out.stdout);
}

/// §6: only the knob IDs and init names can be given with --set.
#[test]
fn set_ignores_names_of_sample_event_host_and_renamed_param_inputs() {
    let d = Dir::pkg("knob_set_names");
    d.write(
        "m.onsa",
        r#"pub struct Controls { x: F32, e: F32, bpm: F32, gain: F32 }
flow f(x: F32 at sample, e: Bool at event, @host(tempo) bpm: F64 at param,
  @param(id: "g", min: 0.0, max: 9.0, default: 5.0) gain: F32 at param,
  @param(id: "") c: Controls at param,
) -> F32 at sample {
  let y = x + c.x + 10.0 * c.e + 100.0 * c.bpm + 1000.0 * c.gain + 10000.0 * gain
  y
}
"#,
    );
    constant(&d, "f.y", &["x=1", "e=2", "bpm=3", "gain=4"], "54321.0");
}

#[test]
fn set_supplies_only_the_missing_leaf_of_one_group() {
    let d = Dir::pkg("knob_set_partial");
    d.write(
        "m.onsa",
        r#"pub struct Pair { @param(default: true) on: Bool, gain: F32 }
flow f(p: Pair at param) -> F32 at sample {
  let y = (if p.on { p.gain } else { 0.0 }) at sample
  y
}
"#,
    );
    let out = probe(&d, "f.y", &[]);
    assert_eq!(out.code, 2, "{}{}", out.stdout, out.stderr);
    assert!(out.stderr.contains("p.gain") && !out.stderr.contains("p.on"), "{}", out.stderr);
    constant(&d, "f.y", &["p.gain=3"], "3.0");
}

const KNOB_TYPES: &str = r#"pub enum Mode: Ordinal {
  Low,
  @param(label: "Band pass")
  Band,
  High,
}

pub struct Peak {
  @param(min: 0.0, max: 9.0, default: 1.0)
  gain: F32,
  mode: Mode,
}

pub struct Gate {
  @param(min: 0, max: 9, step: 4, default: 0)
  hold: I32,
  on: Bool,
}

pub struct Tone {
  @param(min: 1.0, max: 9.0, step: 2.0, default: 2.0)
  cut: F32,
}

pub rt fn code(m: Mode) -> F64 {
  match m {
    Mode.Low => 1.0,
    Mode.Band => 2.0,
    Mode.High => 3.0,
  }
}
"#;

/// The output has one decimal digit a knob. From the right: `gate.hold`, `gate.on` (1 on, 2 off), `cut`, `eq.0.gain`, `eq.0.mode`
/// (1 to 3), `eq.1.gain`, `eq.1.mode`, `grid.0.0`, `grid.0.1`, `grid.1.0`, `grid.1.1`, `shape` (1 to 3).
const KNOB_FLOW: &str = r#"use knobs.{Gate, Mode, Peak, Tone, code}

flow g(
  @param(id: "gate", default: Gate { hold: 3, on: false })
  gate_k: Gate at param,
  @param(id: "")
  tone: Tone at param,
  @param(default: [Peak { gain: 4.0, mode: Mode.Low }, Peak { gain: 5.0, mode: Mode.Low }])
  eq: [Peak; 2] at param,
  @param(min: 0, max: 9, default: [[1, 2], [3, 4]])
  grid: [[I32; 2]; 2] at param,
  @param(default: Mode.High)
  shape: Mode at param,
) -> F64 at sample {
  let on = if gate_k.on { 1.0 } else { 2.0 }
  let low = (gate_k.hold as F64) + 1.0e1 * on + 1.0e2 * (tone.cut as F64)
  let first = 1.0e3 * (eq[0].gain as F64) + 1.0e4 * code(eq[0].mode) + 1.0e5 * (eq[1].gain as F64) + 1.0e6 * code(eq[1].mode)
  let rows = 1.0e7 * (grid[0][0] as F64) + 1.0e8 * (grid[0][1] as F64) + 1.0e9 * (grid[1][0] as F64) + 1.0e10 * (grid[1][1] as F64)
  let y = (low + first + rows + 1.0e11 * code(shape)) at sample
  y
}
"#;

fn knob_package(tag: &str) -> Dir {
    let d = Dir::pkg(tag);
    d.write("knobs.onsa", KNOB_TYPES);
    d.write("main.onsa", KNOB_FLOW);
    d
}

/// The outermost `default` of each knob, at its value step (§11.7, §14.3): `hold` is 3 by the input, on the steps 0, 4, 8 it
/// runs as 4; `cut` is 2.0 of the field, in the middle of the steps 1.0 and 3.0, and runs as 3.0 (the larger).
/// Then every knob is given by its string ID: the `id` of an input replaces its name, `id: ""` leaves it out, a number of an array
/// counts from 0; an enum is given by its display text (the `label`, else the name). `gate.hold=7` runs as 8 and `cut=6.0`, in the
/// middle, as 7.0. A signal is still named by the code path (`gate_k.hold`, `tone.cut`).
#[test]
fn set_gives_each_leaf_of_grouped_knobs_by_its_string_id() {
    let d = knob_package("knob_set_leaves");
    constant(&d, "main.g.y", &[], "343211514324.0");
    let all = [
        "gate.hold=7",
        "gate.on=true",
        "cut=6.0",
        "eq.0.gain=8.0",
        "eq.0.mode=Band pass",
        "eq.1.gain=9.0",
        "eq.1.mode=High",
        "grid.0.0=5",
        "grid.0.1=6",
        "grid.1.0=7",
        "grid.1.1=8",
        "shape=Low",
    ];
    constant(&d, "main.g.y", &all, "187653928718.0");
    constant(&d, "main.g.y", &["eq.1.mode=Band pass"], "343212514324.0");
    constant(&d, "main.g.gate_k.hold", &["gate.hold=5"], "4");
    // In the middle of two steps: the larger. 9 is in the range and its nearest step is 8.
    constant(&d, "main.g.gate_k.hold", &["gate.hold=6"], "8");
    constant(&d, "main.g.gate_k.hold", &["gate.hold=9"], "8");
    constant(&d, "main.g.tone.cut", &["cut=3.9"], "3.0");
    constant(&d, "main.g.tone.cut", &["cut=1.0"], "1.0");
}

/// `spec/tools.md` §5: an enum is read with spaces before and after and without the difference of ASCII case.
#[test]
fn set_reads_the_display_text_of_an_enum_without_case_and_outer_spaces() {
    let d = knob_package("knob_set_text");
    constant(&d, "main.g.y", &["shape=  lOw "], "143211514324.0");
    constant(&d, "main.g.y", &["eq.0.mode=  bAND PASS  "], "343211524324.0");
    constant(&d, "main.g.y", &["eq.1.mode=HIGH"], "343213514324.0");
}

/// `spec/tools.md` §5 and §6: an ID of a variant, the name of a variant that has a `label`, a path of the type and a text that no
/// variant shows are not the text of a variant. §18.2: outside of `min` to `max` is a mistake even where the nearest step is inside.
/// A knob is named by its string ID only: not by the code path where an `id` changes it, not the group of knobs.
#[test]
fn set_refuses_other_texts_values_out_of_range_and_names_that_are_no_id() {
    let d = knob_package("knob_set_mistakes");
    // The package and the signal run, so that what follows is of the `--set` alone.
    constant(&d, "main.g.y", &[], "343211514324.0");
    for set in ["shape=2", "eq.0.mode=1", "shape=Band", "shape=Mid", "shape=Mode.Low"] {
        usage(&d, "main.g.y", set);
    }
    for set in ["eq.1.gain=9.5", "grid.1.1=10", "gate.hold=10", "gate.hold=-1", "cut=0.5", "cut=9.5"] {
        usage(&d, "main.g.y", set);
    }
    for set in ["gate_k.hold=4", "tone.cut=5.0", "eq=1", "eq.0=1", "eq.2.gain=1.0", "grid.1=1", "grid.1.1.0=1"] {
        usage(&d, "main.g.y", set);
    }
}

/// S-1516 K3: a flow that is not exported may have a knob of an enum whose texts overlap (`Same` and the `label` of `Other`); a
/// `--set` whose text does not decide one variant is a mistake of the use, and so is the name of the labelled variant.
#[test]
fn set_of_a_text_that_two_variants_show_is_a_mistake_of_the_use() {
    let d = Dir::pkg("knob_set_overlap");
    d.write(
        "m.onsa",
        r#"pub enum Tie: Ordinal {
  Same,
  @param(label: "SAME")
  Other,
  Third,
}

pub struct Pick {
  choice: Tie,
}

rt fn code(v: Tie) -> F32 {
  match v {
    Tie.Same => 1.0,
    Tie.Other => 2.0,
    Tie.Third => 3.0,
  }
}

flow flat(@param(default: Tie.Other) d: Tie at param) -> F32 at sample {
  let y = code(d) at sample
  y
}

flow grouped(p: Pick at param) -> F32 at sample {
  let y = code(p.choice) at sample
  y
}
"#,
    );
    constant(&d, "flat.y", &[], "2.0");
    constant(&d, "flat.y", &["d=Third"], "3.0");
    constant(&d, "grouped.y", &["p.choice=third"], "3.0");
    for set in ["d=same", "d=SAME", "d=Other"] {
        usage(&d, "flat.y", set);
    }
    usage(&d, "grouped.y", "p.choice=Same");
}

/// S-1509 J2: structs of knob types without any `@param` are given leaf by leaf; with no range any value is taken.
#[test]
fn a_struct_without_param_is_given_leaf_by_leaf() {
    let d = Dir::pkg("knob_set_bare");
    d.write(
        "m.onsa",
        r#"pub enum Shape: Ordinal {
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

rt fn code(v: Shape) -> F64 {
  match v {
    Shape.Flat => 1.0,
    Shape.Peak => 2.0,
  }
}

rt fn sum(s: Section) -> F64 {
  let on = if s.c.on { 10000.0 } else { 0.0 }
  (s.c.b0 as F64) + on + (s.c.steps[0] as F64) + 3.0 * (s.c.steps[1] as F64)
}

flow many(s: [Section; 2] at param) -> F64 at sample {
  let y = (sum(s[0]) + 2.0 * sum(s[1]) + 1000000.0 * code(s[0].shape) + 10000000.0 * code(s[1].shape)) at sample
  y
}
"#,
    );
    let sets = [
        "s.0.c.b0=-1000.5",
        "s.0.c.on=true",
        "s.0.c.steps.0=-7",
        "s.0.c.steps.1=100000",
        "s.0.shape=peak",
        "s.1.c.b0=0.25",
        "s.1.c.on=false",
        "s.1.c.steps.0=3",
        "s.1.c.steps.1=4",
        "s.1.shape=FLAT",
    ];
    // -1000.5 + 10000 - 7 + 300000 = 308992.5; 2 * (0.25 + 3 + 12) = 30.5; 2000000 + 10000000.
    constant(&d, "many.y", &sets, "12309023.0");
}

// ---- onsa test --flows

const POINT_TYPES: &str = r#"pub enum Two: Ordinal {
  Off,
  On,
}

pub enum Four: Ordinal {
  P,
  @param(label: "Q two")
  Q,
  R,
  S,
}

pub struct Rack {
  four: Four,
  two: Two,
}

pub struct Slot {
  four: Four,
  @param(min: 0.0, max: 1.0, step: 0.25, default: 0.5)
  depth: F32,
}

pub struct Level {
  @param(min: -60.0, max: 12.0, step: 0.1, default: 0.25)
  gain: F32,
  @param(min: 1, max: 8, default: 4)
  voices: I32,
  mute: Bool,
}

pub struct Wide {
  @param(min: 0.0, max: 100.0, step: 10.0, default: 33.3)
  g: F32,
}

pub rt fn pos2(m: Two) -> U32 {
  match m {
    Two.Off => 0,
    Two.On => 1,
  }
}

pub rt fn pos4(m: Four) -> U32 {
  match m {
    Four.P => 0,
    Four.Q => 1,
    Four.R => 2,
    Four.S => 3,
  }
}

pub rt fn check_point(ok: Bool) -> F32 {
  if ok { 0.5 } else { panic("off the points") }
}
"#;

/// Each flow panics at the points that it does not allow. `paired`: S-1621 (4), at the point k each enum is its (k mod n)th variant,
/// so two enums of 4 agree and an enum of 2 is that of 4 mod 2 (every default is the first variant).
const POINT_FLOWS: &str = r#"use knobs.{Four, Level, Rack, Slot, Two, Wide, check_point, pos2, pos4}

flow part(x: F32 at sample, s: Slot at param) -> F32 at sample {
  let tenths = F32.from(I32.trunc_sat(s.depth * 4.0)) / 4.0
  x * check_point(s.depth >= 0.0 && s.depth <= 1.0 && tenths == s.depth)
}

@export
pub flow paired(
  x: F32 at sample,
  @param(default: Two.Off)
  a: Two at param,
  @param(default: Rack { four: Four.P, two: Two.Off })
  rack: Rack at param,
  @param(default: [Slot { four: Four.P, depth: 0.5 }; 2])
  slots: [Slot; 2] at param,
) -> F32 at sample {
  let same4 = pos4(rack.four) == pos4(slots[0].four) && pos4(rack.four) == pos4(slots[1].four)
  let same2 = pos2(rack.two) == pos2(a) && pos4(rack.four) % 2 == pos2(a)
  let y: [F32; 2] = par i in 0 ..< 2 {
    part~(x, slots[i])
  }
  y[0] + y[1] + check_point(same4 && same2)
}

@export
pub flow reach_p(x: F32 at sample, @param(default: Four.Q) m: Four at param) -> F32 at sample {
  x + check_point(pos4(m) != 0)
}

@export
pub flow reach_q(x: F32 at sample, @param(default: [Slot { four: Four.P, depth: 0.5 }; 2]) slots: [Slot; 2] at param) -> F32 at sample {
  x + check_point(pos4(slots[1].four) != 1)
}

@export
pub flow reach_r(x: F32 at sample, @param(default: [Slot { four: Four.P, depth: 0.5 }; 2]) slots: [Slot; 2] at param) -> F32 at sample {
  x + check_point(pos4(slots[0].four) != 2)
}

@export
pub flow reach_s(x: F32 at sample, @param(default: Rack { four: Four.P, two: Two.Off }) rack: Rack at param) -> F32 at sample {
  x + check_point(pos4(rack.four) != 3)
}

@export
pub flow points(x: F32 at sample, @param(default: Level { gain: 0.25, voices: 4, mute: false }) level: Level at param) -> F32 at sample {
  let g = level.gain
  let k = I32.trunc_sat(g * 10.0 + 600.5) - 600
  let on_step = g == 0.25 || F32.from(k) / 10.0 == g
  x + check_point(on_step && g >= -60.0 && g <= 12.0 && level.voices >= 1 && level.voices <= 8)
}

@export
pub flow at_min(x: F32 at sample, @param(default: Level { gain: 0.25, voices: 4, mute: false }) level: Level at param) -> F32 at sample {
  x + check_point(level.voices != 1)
}

@export
pub flow at_max(x: F32 at sample, @param(default: [Level { gain: 0.25, voices: 4, mute: false }; 2]) levels: [Level; 2] at param) -> F32 at sample {
  x + check_point(levels[1].gain != 12.0)
}

@export
pub flow both_bools(x: F32 at sample, @param(default: Level { gain: 0.25, voices: 4, mute: false }) level: Level at param) -> F32 at sample {
  x + check_point(!level.mute)
}

@export
pub flow outer_default(x: F32 at sample, @param(default: Wide { g: 55.5 }) w: Wide at param) -> F32 at sample {
  x + check_point(w.g != 55.5)
}

@export
pub flow field_default(x: F32 at sample, @param(default: Wide { g: 55.5 }) w: Wide at param) -> F32 at sample {
  x + check_point(w.g != 33.3)
}

@export
pub flow with_init(x: F32 at sample, seconds: F32 at init, @param(default: Four.P) m: Four at param) -> F32 at sample {
  x * (seconds + F32.from(pos4(m)))
}
"#;

/// §18.2, §11.7: flows with knobs in groups and enum knobs are checked (only the `init` input makes one `skipped`). Each variant of
/// an enum, both values of a `Bool` leaf, `min` and `max` of each leaf are taken, every value is in its range and on its step, and the
/// default point has the outermost `default` (55.5, off the steps) while the one of the field (33.3) is at no point. S-1621 (4) for
/// the variants that go together (`paired`).
#[test]
fn the_points_of_flows_take_the_knobs_of_groups_and_enums() {
    let d = package(
        "knob_flow_points",
        &manifest("demo", Some("demo_"), ""),
        &[("knobs.onsa", POINT_TYPES), ("m.onsa", POINT_FLOWS)],
    );
    let out = run(d.root(), &["test", "--flows", "--json"]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let doc = doc_of(&out);
    assert_eq!(doc["diagnostics"], serde_json::json!([]), "{doc}");
    let flows = doc["flows"].as_array().unwrap_or_else(|| panic!("flows is an array: {doc}"));
    let got: Vec<(&str, &str)> = flows.iter().map(|f| (str_of(f, "name"), str_of(f, "status"))).collect();
    let want = [
        ("at_max", "failed"),
        ("at_min", "failed"),
        ("both_bools", "failed"),
        ("field_default", "ok"),
        ("outer_default", "failed"),
        ("paired", "ok"),
        ("points", "ok"),
        ("reach_p", "failed"),
        ("reach_q", "failed"),
        ("reach_r", "failed"),
        ("reach_s", "failed"),
        ("with_init", "skipped"),
    ];
    assert_eq!(got, want, "{doc}");
    for f in flows.iter().filter(|f| str_of(f, "status") == "failed") {
        let failure = failure_of(f);
        assert_eq!(str_of(failure, "kind"), "panic", "{f}");
        assert!(failure.get("input").is_some_and(|v| *v != Value::Null), "the point is shown: {f}");
    }
    let skipped = flows.last().expect("with_init");
    assert!(str_of(skipped, "reason").contains("seconds"), "{skipped}");
}

// ---- onsa build --html

/// §18.2, §14.4: the preview page is built for a package whose flows have knobs in groups and enum knobs (what is in the page is not
/// promised).
#[test]
fn the_preview_page_is_built_with_knobs_in_groups_and_enum_knobs() {
    let src = r#"pub enum Mode: Ordinal {
  Low,
  @param(label: "Band pass")
  Band,
}

pub struct Peak {
  @param(min: 20.0, max: 20000.0, default: 1000.0, scale: "log", unit: "Hz")
  freq: F32,
  mode: Mode,
  on: Bool,
}

@export
pub flow strip(
  x: F32 at sample,
  @param(default: [Peak { freq: 100.0, mode: Mode.Low, on: true }; 2])
  eq: [Peak; 2] at param,
  @param(id: "", default: Peak { freq: 200.0, mode: Mode.Band, on: false })
  one: Peak at param,
) -> [F32; 2] at sample {
  let a = match eq[1].mode { Mode.Low => eq[0].freq, Mode.Band => one.freq }
  [x * a, x]
}

@export
pub flow flat(x: F32 at sample, @param(default: Mode.Band) m: Mode at param) -> F32 at sample {
  match m { Mode.Low => x, Mode.Band => x * 2.0 }
}
"#;
    let d = package(
        "knob_html",
        &manifest("voice", Some("vc_"), "\n[targets.web]\nkind = \"wasm-worklet\"\n"),
        &[("fx.onsa", src)],
    );
    built(&d, "web");
    let out = run(d.root(), &["build", "--target", "web", "--html"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let page = std::fs::metadata(d.path("target/web/vc_voice.html")).expect("vc_voice.html");
    assert!(page.len() > 0, "an empty page");
}
