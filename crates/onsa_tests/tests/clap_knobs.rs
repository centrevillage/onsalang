//! Knobs in groups and enum knobs of the CLAP wrapper at the boundary (M11-05 U3/t): the C host loads the plugin library of
//! tests/pipeline/clap_knobs and checks what the host sees (spec 11.7 "組と表示の字", the ids and the enum knobs, 14.3 "パラメータ" and
//! "状態と構成", tools.md §5; S-1515, S-1516, S-1552; S-1620 and S-1621 (2) as provisionally handled). Written from the spec before the
//! implementation: the numeric ids are FNV-1a by hand, the samples are the values that each body gives back, and no value is an output of
//! the wrapper. The flat knobs of the state (S-1552) are in clap_params/clap_state.rs.
//!
//! Not written, because the spec does not say: a `text_to_value` of an enum with a newline around it (S-1480 names spaces and tabs);
//! the text of a number knob whose value is NaN.

use onsa_tests::clap::*;

const STEPPED: u32 = 1 << 0;
const AUTOMATABLE: u32 = 1 << 5;
const MODULATABLE: u32 = 1 << 10;
/// `CLAP_PARAM_IS_ENUM`.
const IS_ENUM: u32 = 1 << 16;

fn made(flow: &str) -> Script {
    Script::new().create(&format!("ck.{flow}"))
}

fn start(flow: &str) -> Script {
    made(flow).activate(48000.0, MAX_FRAMES)
}

fn run(script: Script) -> Reply {
    let r = knobs_bundle().run(&script.destroy());
    assert!(r.all("null").is_empty() && r.all("init-false").is_empty(), "create_plugin or init failed");
    for s in r.all("activate") {
        assert_eq!(s.0[0], "activate 1", "activate gave false");
    }
    r
}

/// Every `process` command, with the status of each call checked.
fn processes(r: &Reply) -> Vec<Processed> {
    let runs: Vec<Processed> = r.all("process").iter().map(|s| s.processed()).collect();
    for (k, p) in runs.iter().enumerate() {
        assert!(p.statuses.iter().all(|&s| s == CONTINUE), "process {k}: the status of each call: {:?}", p.statuses);
    }
    runs
}

/// The first frame of every output channel, as F32.
fn first(p: &Processed) -> Vec<f32> {
    p.outs.iter().map(|o| f32::from_bits(o[0])).collect()
}

/// One frame.
fn one(s: Script) -> Script {
    s.process(Mode::Separate, &[1], &[vec![0.0]])
}

fn words(r: &Reply, tag: &str) -> Vec<Vec<String>> {
    r.all(tag).iter().map(|s| s.0[0].split(' ').map(str::to_string).collect()).collect()
}

/// The answers of `value`, in order.
fn values(r: &Reply) -> Vec<f64> {
    words(r, "value")
        .iter()
        .map(|w| {
            assert_eq!(w[1], "1", "get_value gave false");
            f64::from_bits(u64::from_str_radix(&w[2], 16).unwrap())
        })
        .collect()
}

fn near(what: &str, got: f64, want: f64) {
    assert!((got - want).abs() <= 1e-9 * want.abs().max(1.0), "{what}: got {got}, want {want}");
}

#[derive(Debug)]
struct Info {
    id: u32,
    flags: u32,
    name: String,
    module: String,
    min: f64,
    max: f64,
    default: f64,
}

/// The parameters of a `params` answer.
fn infos(s: &Section) -> Vec<Info> {
    let head: Vec<&str> = s.0[0].split(' ').collect();
    let n: usize = head[1].parse().expect("the number of parameters");
    let list: Vec<Info> = s.0[1..]
        .iter()
        .map(|line| {
            let w: Vec<&str> = line.split(' ').collect();
            let after =
                |key: &str| w[w.iter().position(|x| *x == key).unwrap_or_else(|| panic!("no {key} in {line}")) + 1];
            let text = |h: &str| -> String {
                if h == "-" {
                    return String::new();
                }
                assert!(!h.ends_with('!'), "a string with no end inside its array: {line}");
                let bytes = (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap()).collect();
                String::from_utf8(bytes).unwrap_or_else(|_| panic!("a string that is not UTF-8: {line}"))
            };
            let double = |h: &str| f64::from_bits(u64::from_str_radix(h, 16).unwrap());
            Info {
                id: after("id").parse().unwrap(),
                flags: after("flags").parse().unwrap(),
                name: text(after("name")),
                module: text(after("module")),
                min: double(after("min")),
                max: double(after("max")),
                default: double(after("def")),
            }
        })
        .collect();
    assert_eq!(list.len(), n);
    list
}

/// The shape of a knob as the host is told.
#[derive(Clone, Copy)]
enum Kind {
    Plain,
    Stepped,
    Enum,
}

/// (the string id, its FNV-1a low 30 bits, name, module, kind, min, max, default)
type Row = (&'static str, u32, &'static str, &'static str, Kind, f64, f64, f64);

fn check_list(flow: &str, rows: &[Row]) {
    let mut s = made(flow).params();
    for row in rows {
        s = s.get(row.0);
    }
    let r = run(s);
    let got = infos(r.one("params"));
    assert_eq!(got.len(), rows.len(), "the number of parameters of {flow}");
    for (g, &(path, id, name, module, kind, min, max, default)) in got.iter().zip(rows) {
        assert_eq!(g.id, id, "{path}: id");
        assert_eq!(g.name, name, "{path}: name");
        assert_eq!(g.module, module, "{path}: module");
        let extra = match kind {
            Kind::Plain => 0,
            Kind::Stepped => STEPPED,
            Kind::Enum => STEPPED | IS_ENUM,
        };
        assert_eq!(g.flags, AUTOMATABLE | MODULATABLE | extra, "{path}: flags");
        near(&format!("{path}: min"), g.min, min);
        near(&format!("{path}: max"), g.max, max);
        near(&format!("{path}: default"), g.default, default);
    }
    // get_value of a new instance, asked by the string id.
    let v = values(&r);
    assert_eq!(v.len(), rows.len());
    for (got, row) in v.iter().zip(rows) {
        near(&format!("{}: get_value of a new instance", row.0), *got, row.7);
    }
}

// ---- 1. the list of the parameters ----------------------------------------------------------------------------------

/// The knobs of fx.all in the order of `Params` (inner fields and elements first). The defaults are those of the outermost `default`:
/// `VOICES` for `v`, the one of the field `env` for `p`, the leaf's own where there is no other.
fn all_rows() -> Vec<Row> {
    use Kind::{Enum, Plain, Stepped};
    let lo = 20f64.log2();
    let hi = 20000f64.log2();
    vec![
        ("first", 142727233, "first", "", Plain, -1.0, 1.0, -0.5),
        // `id: "lv"` changes the string id and not the text.
        ("v.0.lv", 665511009, "level", "Voice 1", Stepped, 0.0, 100.0, 11.0),
        ("v.0.on", 765735438, "on", "Voice 1", Stepped, 0.0, 1.0, 1.0),
        ("v.0.env.attack", 534308308, "Attack", "Voice 1/env", Plain, 0.0, 10.0, 2.0),
        ("v.0.env.release", 467285637, "release", "Voice 1/env", Plain, 0.0, 10.0, 3.0),
        ("v.0.wave", 482852770, "Shape", "Voice 1", Enum, 0.0, 4.0, 2.0),
        ("v.0.part.0", 118153712, "Part 1", "Voice 1", Plain, 0.0, 1.0, 0.5),
        ("v.0.part.1", 134931331, "Part 2", "Voice 1", Plain, 0.0, 1.0, 0.75),
        ("v.1.lv", 657809000, "level", "Voice 2", Stepped, 0.0, 100.0, 12.0),
        ("v.1.on", 825334927, "on", "Voice 2", Stepped, 0.0, 1.0, 0.0),
        ("v.1.env.attack", 395730237, "Attack", "Voice 2/env", Plain, 0.0, 10.0, 6.0),
        ("v.1.env.release", 944038078, "release", "Voice 2/env", Plain, 0.0, 10.0, 7.0),
        ("v.1.wave", 276837791, "Shape", "Voice 2", Enum, 0.0, 4.0, 3.0),
        ("v.1.part.0", 986368057, "Part 1", "Voice 2", Plain, 0.0, 1.0, 0.125),
        ("v.1.part.1", 969590438, "Part 2", "Voice 2", Plain, 0.0, 1.0, 1.0),
        // an empty `label` is as if it were not written (S-1620).
        ("p.env.attack", 538853556, "Attack", "p/env", Plain, 0.0, 10.0, 4.0),
        ("p.env.release", 453876709, "release", "p/env", Plain, 0.0, 10.0, 5.0),
        // `id: ""` with no `label`: no level of the id, no level of the group.
        ("cutoff", 727904544, "cutoff", "", Plain, lo, hi, 1000f64.log2()),
        // `id: ""` with a `label`: a level of the group only.
        ("amp", 489134617, "Gain", "Main Out", Plain, 0.0, 2.0, 1.0),
        ("steps.0.0", 869563620, "steps 1 1", "", Stepped, 0.0, 1.0, 0.0),
        ("steps.0.1", 886341239, "steps 1 2", "", Stepped, 0.0, 1.0, 1.0),
        ("steps.1.0", 458245515, "steps 2 1", "", Stepped, 0.0, 1.0, 0.0),
        ("steps.1.1", 441467896, "steps 2 2", "", Stepped, 0.0, 1.0, 0.0),
        // `id: "g"` of the input, `id: ""` of the field `sub`; the text has the name of the input.
        ("g.0.0.amt", 707751122, "amt", "grid 1 1", Plain, 0.0, 4.0, 2.0),
        ("g.0.1.amt", 743594629, "amt", "grid 1 2", Plain, 0.0, 4.0, 2.0),
        ("g.1.0.amt", 759003905, "amt", "grid 2 1", Plain, 0.0, 4.0, 2.0),
        ("g.1.1.amt", 68069902, "amt", "grid 2 2", Plain, 0.0, 4.0, 2.0),
        ("last", 602003481, "last", "", Enum, 0.0, 4.0, 4.0),
    ]
}

#[test]
fn the_list_has_one_parameter_for_each_leaf_with_its_name_module_and_default() {
    check_list("all", &all_rows());
}

#[test]
fn an_enum_knob_is_a_stepped_enum_from_the_smallest_to_the_largest_id() {
    use Kind::Enum;
    check_list(
        "modes",
        &[
            ("s", 906773890, "s", "", Enum, 0.0, 4.0, 2.0),
            ("k.mode", 355772719, "mode", "k", Enum, 0.0, 4.0, 4.0),
            ("k.alt.0", 930079033, "Alt 1", "k", Enum, 0.0, 4.0, 1.0),
            ("k.alt.1", 913301414, "Alt 2", "k", Enum, 0.0, 4.0, 3.0),
            ("big", 332058041, "big", "", Enum, 0.0, 256.0, 200.0),
        ],
    );
}

/// S-1621 (2): `module` is cut at a UTF-8 boundary, as `name` is. The array of CLAP_PATH_SIZE holds 1023 bytes and the NUL.
#[test]
fn a_group_name_longer_than_the_array_is_cut_between_two_characters() {
    let r = run(made("long").params());
    let got = infos(r.one("params"));
    assert_eq!(got.len(), 2);
    assert_eq!(got[0].module, "あ".repeat(341), "1023 bytes fit");
    // 1024 bytes: the last character would end at byte 1024.
    assert_eq!(got[1].module, format!("a{}", "あ".repeat(340)));
    assert_eq!((got[0].name.as_str(), got[1].name.as_str()), ("Gain", "Gain"));
    assert_eq!((got[0].id, got[1].id), (628967576, 456073847));
}

// ---- 3. the value of each leaf reaches the flow -------------------------------------------------------------------------

/// A value for every knob of fx.all that is not its default, in the order of `all_rows` (the host's scale).
const ALL_OTHER: [f64; 28] = [
    0.75, 42.0, 0.0, 2.5, 3.25, 0.0, 0.375, 0.625, 43.0, 1.0, 6.5, 7.25, 1.0, 0.875, 0.0625, 4.5, 5.25, 8.0, 1.75, 1.0,
    0.0, 1.0, 1.0, 0.5, 1.5, 2.5, 3.5, 3.0,
];

/// What fx.all gives back for the values of the host: each sample is the value of the knob, `cutoff` 2 to the host's value.
fn all_outputs(host: &[f64; 28]) -> Vec<f32> {
    let rows = all_rows();
    host.iter().zip(&rows).map(|(&v, row)| if row.0 == "cutoff" { v.exp2() as f32 } else { v as f32 }).collect()
}

fn all_defaults() -> [f64; 28] {
    let d: Vec<f64> = all_rows().iter().map(|r| r.7).collect();
    d.try_into().unwrap()
}

/// The output of the defaults; `cutoff` is exactly 1000 (not 2 to its log2).
fn all_default_outputs() -> Vec<f32> {
    let mut out = all_outputs(&all_defaults());
    out[17] = 1000.0;
    out
}

fn all_events(host: &[f64; 28]) -> Vec<Ev> {
    all_rows().iter().zip(host).map(|(row, &v)| set(0, row.0, v)).collect()
}

fn get_all(mut s: Script) -> Script {
    for row in all_rows() {
        s = s.get(row.0);
    }
    s
}

#[test]
fn every_leaf_is_read_by_the_flow_at_its_own_place() {
    let mut s = one(start("all"));
    s = one(s.events(&all_events(&ALL_OTHER)));
    s = get_all(s);
    // one leaf at a time changes only that leaf.
    s = one(s.events(&[set(0, "v.1.env.release", 0.25)]));
    s = one(s.events(&[set(0, "steps.1.0", 0.0)]));
    s = one(s.events(&[set(0, "v.0.wave", 4.0)]));
    let r = run(s);
    let runs = processes(&r);
    assert_eq!(runs.len(), 5);
    assert_eq!(first(&runs[0]), all_default_outputs(), "the defaults");
    let mut want = ALL_OTHER;
    assert_eq!(first(&runs[1]), all_outputs(&want), "every leaf changed");
    for (k, (got, w)) in values(&r).iter().zip(want).enumerate() {
        near(&format!("get_value of {}", all_rows()[k].0), *got, w);
    }
    want[11] = 0.25;
    assert_eq!(first(&runs[2]), all_outputs(&want), "v.1.env.release alone");
    want[21] = 0.0;
    assert_eq!(first(&runs[3]), all_outputs(&want), "steps.1.0 alone");
    want[5] = 4.0;
    assert_eq!(first(&runs[4]), all_outputs(&want), "v.0.wave alone");
}

/// A number of a group is brought into its range; an enum of a group takes its knob's default, the outermost one.
#[test]
fn the_path_of_a_value_is_that_of_the_leaf_in_a_group() {
    let events = [
        set(0, "v.1.lv", 1000.0),
        set(0, "v.0.lv", 2.5),
        set(0, "p.env.release", -1.0),
        set(0, "g.1.0.amt", 9.0),
        set(0, "v.0.env.attack", 100.0),
        set(0, "v.0.wave", 9.0),
        set(0, "v.1.wave", -1.0),
        set(0, "last", 5.0),
    ];
    let r = run(one(one(start("all").events(&all_events(&ALL_OTHER))).events(&events)));
    let mut want = ALL_OTHER;
    want[8] = 100.0;
    want[1] = 3.0;
    want[16] = 0.0;
    want[25] = 4.0;
    want[3] = 10.0;
    // the defaults of these three knobs, from `VOICES` and from the input `last`.
    want[5] = 2.0;
    want[12] = 3.0;
    want[27] = 4.0;
    assert_eq!(first(&processes(&r)[1]), all_outputs(&want));
}

// ---- 2. the values of an enum knob ----------------------------------------------------------------------------------------

/// The channels of fx.modes: s, k.mode, k.alt[0], k.alt[1], big.
const MODES_DEFAULT: [f32; 5] = [2.0, 4.0, 1.0, 3.0, 200.0];
const MODES_IDS: [&str; 5] = ["s", "k.mode", "k.alt.0", "k.alt.1", "big"];

#[test]
fn an_enum_value_is_the_nearest_integer_and_what_is_not_an_id_is_the_default() {
    // (what the host sends, the ID that the flow reads). The default, 2, is neither end of the IDs 0 to 4, and each case that gives
    // the default follows another value.
    let cases: [(f64, f32); 31] = [
        (0.0, 0.0),
        (0.49999999999999994, 0.0),
        (0.5, 1.0),
        (3.5, 4.0),
        (-0.5, 0.0),
        (2.5, 3.0),
        (-0.5000000000000001, 2.0),
        (4.0, 4.0),
        (4.5, 2.0),
        (1.0, 1.0),
        (-1.0, 2.0),
        (4.499999999999999, 4.0),
        (5.0, 2.0),
        (3.0, 3.0),
        (100.0, 2.0),
        (1.0, 1.0),
        (f64::INFINITY, 2.0),
        (3.0, 3.0),
        (f64::NEG_INFINITY, 2.0),
        (1.0, 1.0),
        (f64::NAN, 2.0),
        (3.0, 3.0),
        // 1 in the low 32, 8 and 16 bits.
        (4294967297.0, 2.0),
        (0.0, 0.0),
        (257.0, 2.0),
        (0.0, 0.0),
        (65537.0, 2.0),
        (0.0, 0.0),
        (-4294967295.0, 2.0),
        (0.0, 0.0),
        (1.0e300, 2.0),
    ];
    let mut s = one(start("modes"));
    for &(v, _) in &cases {
        s = one(s.events(&[set(0, "s", v)])).get("s");
    }
    let r = run(s);
    let runs = processes(&r);
    assert_eq!(runs.len(), cases.len() + 1);
    assert_eq!(first(&runs[0]), MODES_DEFAULT);
    let got = values(&r);
    assert_eq!(got.len(), cases.len());
    for (k, &(v, want)) in cases.iter().enumerate() {
        let mut outs = MODES_DEFAULT;
        outs[0] = want;
        assert_eq!(first(&runs[k + 1]), outs, "case {k}: {v:e}");
        assert_eq!(got[k], want as f64, "case {k}: get_value after {v:e}");
    }
}

#[test]
fn the_enum_knobs_of_a_group_and_an_enum_of_257_variants_take_the_same_path() {
    let set_all = |v: [f64; 4]| -> Vec<Ev> { MODES_IDS[1..].iter().zip(v).map(|(id, v)| set(0, id, v)).collect() };
    // (events, the channels)
    let rounds: [(Vec<Ev>, [f32; 5]); 9] = [
        (set_all([0.0, 4.0, 0.0, 256.0]), [2.0, 0.0, 4.0, 0.0, 256.0]),
        // k.mode, k.alt.0 and k.alt.1 take their defaults (E, B, D).
        (set_all([5.0, -1.0, 4.5, 255.4999]), [2.0, 4.0, 1.0, 3.0, 255.0]),
        (vec![set(0, "big", 256.5)], [2.0, 4.0, 1.0, 3.0, 200.0]),
        (vec![set(0, "big", 256.0)], [2.0, 4.0, 1.0, 3.0, 256.0]),
        // 0 in the low 8 bits, and 256 in the low 16 bits.
        (vec![set(0, "big", 512.0)], [2.0, 4.0, 1.0, 3.0, 200.0]),
        (vec![set(0, "big", 255.5)], [2.0, 4.0, 1.0, 3.0, 256.0]),
        (vec![set(0, "big", 65792.0)], [2.0, 4.0, 1.0, 3.0, 200.0]),
        (vec![set(0, "big", -0.5)], [2.0, 4.0, 1.0, 3.0, 0.0]),
        (vec![set(0, "big", 257.0)], [2.0, 4.0, 1.0, 3.0, 200.0]),
    ];
    let mut s = start("modes");
    for (events, _) in &rounds {
        s = one(s.events(events));
    }
    let r = run(s);
    for (k, (p, (_, want))) in processes(&r).iter().zip(&rounds).enumerate() {
        assert_eq!(first(p), want, "round {k}");
    }
}

#[test]
fn a_modulated_enum_value_takes_the_path_and_get_value_has_no_amount() {
    // (events, s, k.alt.1, big as the flow reads them, get_value of s)
    type Round = (Vec<Ev>, f32, f32, f32, f64);
    let rounds: [Round; 11] = [
        // past the last ID: the default, not the last.
        (vec![set(0, "s", 4.0), amount(0, "s", 1.0)], 2.0, 3.0, 200.0, 4.0),
        (vec![amount(0, "s", -1.0)], 3.0, 3.0, 200.0, 4.0),
        (vec![set(0, "s", 0.0), amount(0, "s", -0.5)], 0.0, 3.0, 200.0, 0.0),
        // past the first ID: the default, not the first.
        (vec![amount(0, "s", -0.51)], 2.0, 3.0, 200.0, 0.0),
        (vec![amount(0, "s", 0.5)], 1.0, 3.0, 200.0, 0.0),
        (vec![amount(0, "s", f64::NAN)], 2.0, 3.0, 200.0, 0.0),
        // the amount is added to what the host was told, the default 2 here and not the 7 that it sent.
        (vec![set(0, "s", 7.0), amount(0, "s", 1.0)], 3.0, 3.0, 200.0, 2.0),
        (vec![set(0, "k.alt.1", 4.0), amount(0, "k.alt.1", 1.0)], 3.0, 3.0, 200.0, 2.0),
        (vec![amount(0, "k.alt.1", -4.0)], 3.0, 0.0, 200.0, 2.0),
        (vec![set(0, "big", 256.0), amount(0, "big", 1.0)], 3.0, 0.0, 200.0, 2.0),
        (vec![amount(0, "big", -1.0)], 3.0, 0.0, 255.0, 2.0),
    ];
    let mut s = start("modes");
    for round in &rounds {
        s = one(s.events(&round.0)).get("s");
    }
    s = s.get("k.alt.1").get("big");
    let r = run(s);
    let runs = processes(&r);
    assert_eq!(runs.len(), rounds.len());
    let got = values(&r);
    for (k, (p, (_, s, alt, big, told))) in runs.iter().zip(&rounds).enumerate() {
        assert_eq!(first(p), [*s, 4.0, 1.0, *alt, *big], "round {k}");
        assert_eq!(got[k], *told, "round {k}: get_value of s");
    }
    assert_eq!(got[rounds.len()..], [4.0, 256.0], "get_value of k.alt.1 and big under an amount");
}

// ---- 4. the texts --------------------------------------------------------------------------------------------------------

/// Each `text`: the string that `value_to_text` gave.
fn texts(r: &Reply) -> Vec<String> {
    words(r, "text")
        .iter()
        .map(|w| {
            assert_eq!(w[1], "1", "value_to_text gave false");
            assert_eq!(w[3], "ok", "value_to_text wrote past the capacity: {w:?}");
            String::from_utf8(unhex(&w[2]).unwrap()).expect("a text that is UTF-8")
        })
        .collect()
}

/// Each `parse`: whether it gave true, and the bits of `out_value`.
fn parsed(r: &Reply) -> Vec<(bool, u64)> {
    words(r, "parse").iter().map(|w| (w[1] == "1", u64::from_str_radix(&w[2], 16).unwrap())).collect()
}

/// What the host puts in `out_value` before `text_to_value`.
const UNTOUCHED: u64 = 0x3ff0_1234_5678_9abc;

#[test]
fn the_text_of_an_enum_value_is_the_label_or_the_name_of_the_variant_that_the_flow_reads() {
    let modes: [(&str, f64, &str); 19] = [
        ("s", 0.0, "A"),
        ("s", 1.0, "12 dB/oct"),
        ("s", 2.0, "C"),
        ("s", 3.0, "1"),
        ("s", 4.0, "Éclat"),
        ("s", 0.5, "12 dB/oct"),
        ("s", -0.5, "A"),
        ("s", -1.0, "C"),
        ("s", 4.5, "C"),
        ("s", 100.0, "C"),
        ("s", f64::NAN, "C"),
        // the default of each knob of the group.
        ("k.mode", 9.0, "Éclat"),
        ("k.alt.0", -1.0, "12 dB/oct"),
        ("k.alt.1", 9.0, "1"),
        ("k.alt.1", 2.0, "C"),
        ("big", 0.0, "V0"),
        ("big", 256.0, "V256"),
        ("big", 257.0, "V200"),
        ("big", 512.0, "V200"),
    ];
    let all: [(&str, f64, &str); 8] = [
        ("v.0.wave", 1.0, "Saw tooth"),
        ("v.0.wave", 0.0, "Sine"),
        ("v.0.wave", 7.0, "Square"),
        // the default is `Tri`, whose empty `label` is as if it were not written.
        ("v.1.wave", 7.0, "Tri"),
        ("last", 7.0, "Noise"),
        ("v.0.on", 0.0, "Off"),
        ("v.1.lv", 1000.0, "100"),
        ("cutoff", 8.0, "256 Hz"),
    ];
    for (flow, cases) in [("modes", &modes[..]), ("all", &all[..])] {
        let mut s = made(flow);
        for &(id, v, _) in cases {
            s = s.text(id, v);
        }
        let got = texts(&run(s));
        assert_eq!(got.len(), cases.len());
        for (g, &(id, v, want)) in got.iter().zip(cases) {
            assert_eq!(g, want, "value_to_text of {id} = {v}");
        }
    }
}

#[test]
fn a_text_of_an_enum_is_its_label_or_name_with_spaces_and_ascii_case_apart() {
    let accepted: [(&str, &str, f64); 17] = [
        ("s", "A", 0.0),
        ("s", "a", 0.0),
        ("s", "12 dB/oct", 1.0),
        ("s", " \t12 DB/OCT\t ", 1.0),
        ("s", "c", 2.0),
        // the text is the label "1" of the variant 3, not the ID 1.
        ("s", "1", 3.0),
        ("s", " 1 ", 3.0),
        ("s", "Éclat", 4.0),
        ("s", "ÉCLAT", 4.0),
        ("k.mode", "C", 2.0),
        ("k.alt.1", "12 db/oct", 1.0),
        ("big", "V256", 256.0),
        ("big", "v0", 0.0),
        ("v.0.wave", "saw TOOTH", 1.0),
        ("v.1.wave", "noise", 4.0),
        // an empty `label` is as if it were not written: the name.
        ("v.1.wave", "tri", 3.0),
        ("last", "SINE", 0.0),
    ];
    let mut s = made("modes");
    for &(id, text, _) in accepted.iter().filter(|c| !matches!(c.0, "v.0.wave" | "v.1.wave" | "last")) {
        s = s.parse(id, text);
    }
    let mut got = parsed(&run(s));
    let mut s = made("all");
    for &(id, text, _) in accepted.iter().filter(|c| matches!(c.0, "v.0.wave" | "v.1.wave" | "last")) {
        s = s.parse(id, text);
    }
    got.extend(parsed(&run(s)));
    assert_eq!(got.len(), accepted.len());
    for (&(ok, bits), &(id, text, want)) in got.iter().zip(&accepted) {
        assert!(ok, "text_to_value of {id}: {text:?} gave false");
        assert_eq!(f64::from_bits(bits), want, "text_to_value of {id}: {text:?}");
    }

    // The ID is not read, nor the name of a variant that has a label; no other text is read.
    let refused: [(&str, &str); 20] = [
        ("s", "0"),
        ("s", "3"),
        ("s", "4"),
        ("s", "2.0"),
        ("s", "B"),
        ("s", "D"),
        ("s", "E"),
        ("s", "éclat"),
        ("s", "12dB/oct"),
        ("s", "12  dB/oct"),
        ("s", "12 dB/oct x"),
        ("s", "12"),
        ("s", ""),
        ("s", " "),
        ("s", "C C"),
        ("s", "On"),
        ("s", "V0"),
        ("big", "256"),
        ("big", "V257"),
        ("k.mode", "4"),
    ];
    let mut s = made("modes").flush(&[set(0, "s", 4.0)]);
    for &(id, text) in &refused {
        s = s.parse(id, text);
    }
    let r = run(s.get("s").get("k.mode"));
    let got = parsed(&r);
    assert_eq!(got.len(), refused.len());
    for (g, &(id, text)) in got.iter().zip(&refused) {
        assert_eq!(*g, (false, UNTOUCHED), "text_to_value of {id}: {text:?}");
    }
    assert_eq!(values(&r), [4.0, 4.0], "no value changed");
    let r = run(made("all").parse("v.0.wave", "Saw").parse("v.0.wave", "1"));
    assert_eq!(parsed(&r), [(false, UNTOUCHED); 2]);
}

// ---- 5. the state ------------------------------------------------------------------------------------------------------------

/// A state of the form of 14.3: the version of every plugin here is 1.0.0.
fn state(lines: &[&str]) -> String {
    let mut s = String::from("onsa-state 1 1.0.0\n");
    for line in lines {
        s += line;
        s += "\n";
    }
    s + "end\n"
}

/// Each `save`: whether it gave true, and the bytes that the stream took.
fn saves(r: &Reply) -> Vec<(bool, String)> {
    words(r, "save")
        .iter()
        .map(|w| (w[1] == "1", String::from_utf8(unhex(&w[4]).unwrap()).expect("a state that is UTF-8")))
        .collect()
}

/// Each `load`: whether it gave true.
fn loads(r: &Reply) -> Vec<bool> {
    words(r, "load").iter().map(|w| w[1] == "1").collect()
}

/// The lines of the values of the host: F32 as its bits, an integer and an enum in decimal, `Bool` as a word.
fn all_lines(host: &[f64; 28]) -> Vec<String> {
    all_rows()
        .iter()
        .zip(all_outputs(host))
        .zip(host)
        .map(|((row, out), &v)| {
            let id = row.0;
            let is_bool = id.ends_with(".on") || id.starts_with("steps.");
            let is_int = id.ends_with(".lv") || id.ends_with(".wave") || id == "last";
            if is_bool {
                format!("{id} = {}", v != 0.0)
            } else if is_int {
                format!("{id} = {}", v as i64)
            } else {
                format!("{id} = 0x{:08x}", out.to_bits())
            }
        })
        .collect()
}

fn state_of(lines: &[String]) -> String {
    state(&lines.iter().map(String::as_str).collect::<Vec<_>>())
}

const MODES_DEFAULT_LINES: [&str; 5] = ["s = 2", "k.mode = 4", "k.alt.0 = 1", "k.alt.1 = 3", "big = 200"];
const MODES_OTHER_LINES: [&str; 5] = ["s = 0", "k.mode = 1", "k.alt.0 = 2", "k.alt.1 = 4", "big = 256"];
const MODES_OTHER: [f32; 5] = [0.0, 1.0, 2.0, 4.0, 256.0];

#[test]
fn the_state_has_the_leaves_in_their_order_with_enums_as_decimal_ids() {
    let defaults = all_lines(&all_defaults());
    let mut defaults_text = defaults.clone();
    // `cutoff` is exactly 1000.
    defaults_text[17] = format!("cutoff = 0x{:08x}", 1000f32.to_bits());
    let mode_events: Vec<Ev> = MODES_IDS.iter().zip(MODES_OTHER).map(|(id, v)| set(0, id, v as f64)).collect();
    let r = run(made("all")
        .save()
        .flush(&all_events(&ALL_OTHER))
        .save()
        .create("ck.modes")
        .save()
        .flush(&mode_events)
        .save()
        // what is not an ID is saved as the default that the flow reads.
        .flush(&[set(0, "s", 7.0), set(0, "big", 300.0)])
        .save());
    let mut after = MODES_OTHER_LINES;
    after[0] = "s = 2";
    after[4] = "big = 200";
    let want = [
        state_of(&defaults_text),
        state_of(&all_lines(&ALL_OTHER)),
        state(&MODES_DEFAULT_LINES),
        state(&MODES_OTHER_LINES),
        state(&after),
    ];
    let got = saves(&r);
    assert_eq!(got.len(), want.len());
    for (k, (g, w)) in got.iter().zip(&want).enumerate() {
        assert_eq!(*g, (true, w.clone()), "save {k}");
    }
}

#[test]
fn a_saved_state_of_groups_is_read_by_the_flow_of_another_instance() {
    let lines = all_lines(&ALL_OTHER);
    let saved = state_of(&lines);
    let mut reversed = lines.clone();
    reversed.reverse();
    let r = run(get_all(one(made("all").load(saved.as_bytes()).save().activate(48000.0, MAX_FRAMES)))
        .load(state(&[]).as_bytes())
        .load(state_of(&reversed).as_bytes())
        .save());
    assert_eq!(loads(&r), [true; 3]);
    assert_eq!(saves(&r), vec![(true, saved); 2]);
    assert_eq!(first(&processes(&r)[0]), all_outputs(&ALL_OTHER));
    for (k, (got, want)) in values(&r).iter().zip(ALL_OTHER).enumerate() {
        near(&format!("get_value of {}", all_rows()[k].0), *got, want);
    }
}

/// `MODES_OTHER_LINES` with one line replaced.
fn modes_with(k: usize, line: &str) -> String {
    let mut lines = MODES_OTHER_LINES;
    lines[k] = line;
    state(&lines)
}

#[test]
fn an_enum_value_of_a_state_that_is_not_an_id_or_not_readable_is_only_that_default() {
    // (the line of `s`, the ID that is read)
    let lines: [(&str, f32); 21] = [
        ("s = -0", 0.0),
        ("s = 0000000003", 3.0),
        // numbers that are not IDs.
        ("s = 5", 2.0),
        ("s = -1", 2.0),
        ("s = 257", 2.0),
        ("s = 4294967297", 2.0),
        ("s = 9999999999", 2.0),
        // not the form of an enum value.
        ("s = C", 2.0),
        ("s = A", 2.0),
        ("s = 1.0", 2.0),
        ("s = +1", 2.0),
        ("s = 0x1", 2.0),
        ("s = 0x3f800000", 2.0),
        ("s = true", 2.0),
        ("s =  1", 2.0),
        ("s = 1 ", 2.0),
        ("s = ", 2.0),
        ("s = 00000000001", 2.0),
        ("s = 12345678901", 2.0),
        ("s = warm = 1", 2.0),
        ("s = 1\r", 2.0),
    ];
    let other = state(&MODES_OTHER_LINES);
    let mut s = start("modes");
    for &(line, _) in &lines {
        // from another value, so that a load that did nothing would show.
        s = one(s.load(other.as_bytes()).load(modes_with(0, line).as_bytes()).save());
    }
    let r = run(s);
    assert_eq!(loads(&r), vec![true; 2 * lines.len()]);
    let (runs, got) = (processes(&r), saves(&r));
    assert_eq!((runs.len(), got.len()), (lines.len(), lines.len()));
    for (k, &(line, id)) in lines.iter().enumerate() {
        let mut outs = MODES_OTHER;
        outs[0] = id;
        assert_eq!(first(&runs[k]), outs, "{line:?}");
        let saved = format!("s = {}", id as u32);
        assert_eq!(got[k], (true, modes_with(0, &saved)), "{line:?}");
    }
}

#[test]
fn an_unreadable_value_of_one_leaf_of_a_group_leaves_the_other_leaves() {
    let good = all_lines(&ALL_OTHER);
    let mut lines = good.clone();
    let mut want = all_lines(&ALL_OTHER);
    let defaults = all_lines(&all_defaults());
    // the line of a knob, and what replaces its value.
    for (k, value) in [(1, "0x2a"), (2, "0"), (5, "Sine"), (10, "65"), (12, "Saw tooth"), (20, "1")] {
        let id = all_rows()[k].0;
        lines[k] = format!("{id} = {value}");
        want[k] = defaults[k].clone();
    }
    // lines of no knob: the names of groups, and ids that the written `id` replaced.
    for line in ["v = 1", "v.0.level = 99", "v.2.on = true", "master.amp = x", "tone.cutoff = x", "grid.0.0.amt = x"] {
        lines.insert(3, line.to_string());
    }
    let r = run(one(start("all").load(state_of(&lines).as_bytes()).save()));
    assert_eq!(loads(&r), [true]);
    assert_eq!(saves(&r), [(true, state_of(&want))]);
    let mut outs = ALL_OTHER;
    let d = all_defaults();
    for k in [1, 2, 5, 10, 12, 20] {
        outs[k] = d[k];
    }
    assert_eq!(first(&processes(&r)[0]), all_outputs(&outs));
}

#[test]
fn lines_of_unknown_ids_are_not_read_and_a_known_id_twice_still_fails() {
    let other = state(&MODES_OTHER_LINES);
    let mut unknown: Vec<&str> = vec![
        "title = \"warm\"",
        "s2 = C",
        "k = 1",
        "k.alt = 2",
        "k.alt.2 = 0",
        "big.0 = 9",
        "x = ",
        "y = end",
        "z = a = b",
        "w = 0x3F800000",
        "title = \"warm\"",
    ];
    unknown.extend(MODES_OTHER_LINES);
    let mut s = start("modes").load(state(&unknown).as_bytes());
    s = one(s.save());
    for twice in ["s = x", "s = 1", "k.alt.1 = C"] {
        let mut lines = MODES_DEFAULT_LINES.to_vec();
        lines.push(twice);
        if twice == "s = x" {
            lines.push(twice);
        }
        s = s.load(state(&lines).as_bytes()).save();
    }
    let r = run(one(s));
    assert_eq!(loads(&r), [true, false, false, false]);
    assert_eq!(saves(&r), vec![(true, other); 4]);
    for p in processes(&r) {
        assert_eq!(first(&p), MODES_OTHER);
    }
}
