//! The parameters of the CLAP wrapper at the boundary (M10-02 U1/t): the C host loads the plugin library of tests/pipeline/clap_params
//! and checks what the host sees of the parameters (spec 14.3 "パラメータ", 11.7 "値の段", 11.6, 14.2, 9.2; S-581, S-1456, S-1462, S-1463,
//! S-1472, S-1474; CLAP 1.2.10 params.h and events.h; what the host sees of the decisions of M10-02, items 4 to 12). Written from the
//! spec before the implementation: the expected values are the decimal points of 11.7 (worked out with exact fractions, nums.py), the
//! F32 operations of each flow's body, and the strings of the flows; no value is an output of the wrapper.
//!
//! The harness is `onsa_tests::clap`; the commands `params`, `value`, `events` and `flush` are added to its host (`clap_host.c`).
//!
//! The number of the case is the order of the work ticket:
//! 1. the list of the parameters: number, numeric ids, names, flags, ranges and defaults; none for a flow with no parameter.
//! 2. the values that the flow reads are the decimal points of the steps (ties go up, the last point inside the range); a value outside
//!    the range is brought inside, and a NaN gives a value inside the range.
//! 3. `scale: "log"`: the host's value is log2, the flow reads the value.
//! 4. a change takes effect at its frame; changes at one frame are one call (no call of length 0).
//! 5. the output does not depend on how the frames are split into calls.
//! 6. modulation: the flow reads the value plus the amount, brought to the steps and the range; `get_value` has no amount.
//! 7. `flush` takes effect from the start of the next `process`.
//! 8. `reset`, `deactivate` and `activate` keep the values and the amounts.
//! 9. an event of another space or with an id that no parameter has does nothing.
//! 10. a panic of the `param` stage gives zeros; after the host's `reset` and a right value the plugin is whole again.
//!
//! S-1475 (decided): the amount is added on the host's scale (for "log", an amount of 1 is one octave), and a Bool has the two points 0
//! and 1, so it is true from 0.5 up. The status `CLAP_PROCESS_CONTINUE` of a call that panics is as in tests/clap.rs (M10-01; the spec
//! does not say the status).
//!
//! Not written, because the spec does not say: the sum of an off-grid value and an amount;
//! a midpoint of two points that is not exact in binary (`step: 0.1`, 0.25); a panic of a value
//! that changes inside a block (are the frames before it zeros too?); the truncation aside, any other field of `get_info`.

#[path = "clap_params/clap_state.rs"]
mod clap_state;

use onsa_tests::clap::*;

const STEPPED: u32 = 1 << 0;
const AUTOMATABLE: u32 = 1 << 5;
const MODULATABLE: u32 = 1 << 10;

/// `create` and `activate` of the plugin of a flow of tests/pipeline/clap_params.
fn start(flow: &str) -> Script {
    Script::new().create(&format!("cp.{flow}")).activate(48000.0, MAX_FRAMES)
}

fn run(script: Script) -> Reply {
    let r = params_bundle().run(&script.destroy());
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

/// The answers of `value`, in order.
fn values(r: &Reply) -> Vec<f64> {
    r.all("value")
        .iter()
        .map(|s| {
            let w: Vec<&str> = s.0[0].split(' ').collect();
            assert_eq!(w[1], "1", "get_value gave false");
            f64::from_bits(u64::from_str_radix(w[2], 16).unwrap())
        })
        .collect()
}

#[derive(Debug)]
struct Info {
    id: u32,
    flags: u32,
    cookie: u32,
    name: Vec<u8>,
    module: Vec<u8>,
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
            let text = |h: &str| -> Vec<u8> {
                if h == "-" {
                    return Vec::new();
                }
                assert!(!h.ends_with('!'), "a string with no end inside its array: {line}");
                (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap()).collect()
            };
            let double = |h: &str| f64::from_bits(u64::from_str_radix(h, 16).unwrap());
            Info {
                id: after("id").parse().unwrap(),
                flags: after("flags").parse().unwrap(),
                cookie: after("cookie").parse().unwrap(),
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

/// The first frame of every output channel.
fn first(p: &Processed) -> Vec<u32> {
    p.outs.iter().map(|o| o[0]).collect()
}

fn near(what: &str, got: f64, want: f64, tolerance: f64) {
    assert!((got - want).abs() <= tolerance, "{what}: got {got}, want {want}");
}

// ---- 1. the list of the parameters ----------------------------------------------------------------------------------

#[test]
fn the_list_of_parameters_has_the_ids_names_flags_and_ranges() {
    let r = run(Script::new()
        .create("cp.table")
        .params()
        .get("on")
        .get("steps")
        .get("whole")
        .get("level")
        .get("cutoff")
        .get("size")
        .get("half")
        .get("cont")
        .create("cp.plain")
        .params());
    let answers = r.all("params");
    let got = infos(answers[0]);
    // 1 + 84 * 3 = 253 bytes: the next character would end after byte 255, the last one before the NUL.
    let long = format!("a{}", "あ".repeat(84));
    let f = |x: f32| x as f64;
    let log = |x: f64| x.log2();
    // (number of the string id, name, stepped, min, max, default); the numbers are FNV-1a by hand (nums.py).
    let want: [(u32, &str, bool, f64, f64, f64); 11] = [
        (1630810064, "Power", true, 0.0, 1.0, 1.0),
        (741716276, "steps", true, -4.0, 16.0, 3.0),
        // id "voices.n", name the input's: max 16 is not a point (the last is 15), and the default 4 is between 3 and 5: up.
        (672781050, "voices", true, 1.0, 15.0, 5.0),
        (1700501364, "whole", true, 0.0, 8.0, 2.0),
        (463071197, "Level", false, -60.0, 12.0, f(-0.1)),
        (1801646368, "cutoff", false, log(20.0), log(20000.0), log(1000.0)),
        // a "log" integer is not stepped.
        (597743964, "size", false, 0.0, 10.0, 6.0),
        // min is not an integer: not stepped.
        (1455343780, "half", false, 0.5, 4.5, 1.5),
        // the default 0.27 is off the steps: the host is told the nearest one.
        (725256714, "off", false, 0.0, 1.0, f(0.3)),
        // no step: not stepped.
        (1849714221, "cont", false, -1.0, 1.0, 0.25),
        (409318665, &long, false, 0.0, 1.0, 0.5),
    ];
    assert_eq!(got.len(), want.len(), "count");
    for (g, &(id, name, stepped, min, max, default)) in got.iter().zip(&want) {
        let at = String::from_utf8_lossy(&g.name).into_owned();
        assert_eq!(g.id, id, "{at}: id");
        assert_eq!(g.name, name.as_bytes(), "{at}: name");
        assert_eq!(g.module, b"", "{at}: module");
        assert_eq!(g.cookie, 0, "{at}: cookie");
        let flags = AUTOMATABLE | MODULATABLE | if stepped { STEPPED } else { 0 };
        assert_eq!(g.flags, flags, "{at}: flags");
        near(&format!("{at}: min"), g.min, min, 1e-12);
        near(&format!("{at}: max"), g.max, max, 1e-12);
        near(&format!("{at}: default"), g.default, default, 1e-12);
    }
    // get_value of a new instance, for the defaults that are points.
    let v = values(&r);
    let want = [1.0, 3.0, 2.0, f(-0.1), log(1000.0), 6.0, 1.5, 0.25];
    for (k, (g, w)) in v.iter().zip(want).enumerate() {
        near(&format!("get_value {k}"), *g, w, 1e-12);
    }
    assert_eq!(v.len(), want.len());
    assert_eq!(answers[1].0[0], "params none", "a flow with no parameter has no clap.params");
}

// ---- 2. the steps, the ties, the range ---------------------------------------------------------------------------------

/// The values of the inputs of fx.grid, and the outputs that its body makes of them.
#[derive(Clone, Copy)]
struct Grid {
    db: f32,
    shift: f32,
    fine: f64,
    third: f32,
    third64: f64,
    odd: f32,
    half: f32,
    cont: f32,
    flag: f32,
}

const GRID: Grid =
    Grid { db: 0.0, shift: 0.2, fine: 0.0, third: 0.0, third64: 0.0, odd: 1.0, half: 0.0, cont: 0.5, flag: 0.0 };
/// The F32 points of `step: 1.0 / 3.0` (F32), whose text is 0.33333334: k = 1, 2 and 5.
const THIRD: f32 = 0.33333334;
const TWO_THIRDS: f32 = 0.6666667;
const FIVE_THIRDS: f32 = 1.6666667;

impl Grid {
    fn outputs(&self) -> Vec<u32> {
        let fine_err = ((self.fine - 0.3) * 1.0e17) as f32;
        [
            self.db,
            self.shift,
            self.fine as f32,
            fine_err,
            self.third,
            self.third64 as f32,
            self.odd,
            self.half,
            self.cont,
            self.flag,
        ]
        .iter()
        .map(|x| x.to_bits())
        .collect()
    }
}

/// One call of one frame for each round, on one instance: the events of the round, then what the flow reads.
fn rounds_of_grid(rounds: &[(Vec<Ev>, Grid)]) {
    let mut s = start("grid");
    for (events, _) in rounds {
        s = s.events(events).process(Mode::Separate, &[1], &[]);
    }
    let r = run(s);
    let runs = processes(&r);
    assert_eq!(runs.len(), rounds.len());
    for (k, (p, (_, want))) in runs.iter().zip(rounds).enumerate() {
        assert_eq!(
            first(p),
            want.outputs(),
            "round {k} (bits of db, shift, fine, fine_err, third, third64, odd, half, cont, flag)"
        );
    }
}

#[test]
fn a_value_is_brought_to_the_decimal_points_of_the_step() {
    let at = |ids: &[(&str, f64)]| ids.iter().map(|&(id, v)| set(0, id, v)).collect::<Vec<_>>();
    let r0 = GRID;
    // -0.1 is the point -60.0 + 599 * 0.1 in decimal (not the F32 sum, -0.0999991); 0 of min -0.3 is +0.0.
    let r1 = Grid {
        db: -0.1,
        shift: 0.0,
        fine: 0.3,
        third: TWO_THIRDS,
        third64: 2.0 / 3.0,
        odd: 3.0,
        half: 0.5,
        cont: 0.3,
        ..r0
    };
    // 0 dB is +0.0; 0.2 of min -0.3 is the F32 of 0.2; odd: the tie 4 between 3 and 5 goes up; half: -0.25 goes up to +0.0; a Bool
    // is true at 0.5 and false just below (S-1475).
    let r2 = Grid { db: 0.0, shift: 0.2, fine: 0.3, third: 1.0, third64: 1.0, odd: 5.0, half: 0.0, flag: 1.0, ..r1 };
    // a value just below 0 gives +0.0, not -0.0.
    let r3 = Grid { db: 0.0, half: -0.5, odd: 9.0, third: THIRD, flag: 0.0, ..r2 };
    let r4 = Grid { db: -6.0, shift: -0.2, fine: 0.7, third: FIVE_THIRDS, half: 0.5, ..r3 };
    let r5 = Grid { db: -6.1, cont: 1.0, ..r4 };
    let r6 = Grid { db: -6.0, ..r5 };
    rounds_of_grid(&[
        (vec![], r0),
        (
            at(&[
                ("db", -0.0999),
                ("shift", 0.001),
                ("fine", 0.31),
                ("third", 0.7),
                ("third64", 0.7),
                ("odd", 2.0),
                ("half", 0.25),
                ("cont", 0.3),
            ]),
            r1,
        ),
        (
            at(&[
                ("db", 1.0e-7),
                ("shift", 0.21),
                ("fine", 0.29),
                ("third", 1.1),
                ("third64", 0.9),
                ("odd", 4.0),
                ("half", -0.25),
                ("flag", 0.5),
            ]),
            r2,
        ),
        (at(&[("flag", 0.49999999999999994)]), Grid { flag: 0.0, ..r2 }),
        (at(&[("db", -0.00001), ("half", -0.75), ("odd", 8.0), ("third", 0.45), ("flag", 0.49)]), r3),
        (at(&[("db", -6.04), ("shift", -0.21), ("fine", 0.7), ("third", 1.6), ("half", 0.74)]), r4),
        (at(&[("db", -6.1), ("cont", 1.0)]), r5),
        (at(&[("db", -5.96)]), r6),
    ]);
}

#[test]
fn f64_steps_stay_in_range_and_keep_the_digits_of_the_origin_and_step() {
    // §11.7: 16 fractional digits use the typed step. S-1479 (1, 3): the host sees the snapped value and last point.
    let cases = [
        ("top", 3.5465999999999998, 2.5466),
        ("offset", 0.07, 0.07),
        ("offset", 0.17, 0.17),
        ("ninth", 0.56, 5.0 * 0.1111111111111111),
        ("bottom", 100.00000000000001, 100.00000000000001),
    ];
    let mut s = Script::new().create("cp.logf").params();
    for (id, x, _) in cases {
        s = s.flush(&[set(0, id, x)]).get(id);
    }
    let r = run(s);
    let params = infos(r.one("params"));
    assert_eq!(params.iter().find(|p| p.name == b"top").unwrap().max, 2.5466);
    assert_eq!(values(&r), cases.map(|(_, _, want)| want));
}

#[test]
fn a_value_outside_the_range_is_brought_inside_and_a_nan_gives_a_value_inside() {
    let at = |ids: &[(&str, f64)]| ids.iter().map(|&(id, v)| set(0, id, v)).collect::<Vec<_>>();
    // odd: max 16 is not a point, the last one is 15; third: max 1.9, the last point is 5/3.
    let high = Grid {
        db: 12.0,
        shift: 0.7,
        fine: 1.0,
        third: FIVE_THIRDS,
        third64: 1.0,
        odd: 15.0,
        half: 1.0,
        cont: 1.0,
        flag: 1.0,
    };
    let low = Grid {
        db: -60.0,
        shift: -0.3,
        fine: 0.0,
        third: 0.0,
        third64: 0.0,
        odd: 1.0,
        half: -1.0,
        cont: 0.0,
        flag: 0.0,
    };
    rounds_of_grid(&[
        (
            at(&[
                ("db", 100.0),
                ("shift", 100.0),
                ("fine", 5.0),
                ("third", 100.0),
                ("third64", 5.0),
                ("odd", 100.0),
                ("half", 7.0),
                ("cont", 5.0),
                ("flag", 7.0),
            ]),
            high,
        ),
        (
            at(&[
                ("db", -100.0),
                ("shift", -100.0),
                ("fine", -5.0),
                ("third", -1.0),
                ("third64", -1.0),
                ("odd", -5.0),
                ("half", -7.0),
                ("cont", -3.0),
                ("flag", -7.0),
            ]),
            low,
        ),
        (at(&[("odd", 16.0)]), Grid { odd: 15.0, ..low }),
        (at(&[("cont", f64::INFINITY)]), Grid { odd: 15.0, cont: 1.0, ..low }),
        (at(&[("cont", f64::NEG_INFINITY)]), Grid { odd: 15.0, cont: 0.0, ..low }),
    ]);
    // A NaN: only that what the flow reads is inside the range.
    let ids = ["db", "shift", "fine", "third", "third64", "odd", "half", "cont", "flag"];
    let events: Vec<Ev> = ids.iter().map(|id| set(0, id, f64::NAN)).collect();
    let r = run(start("grid").events(&events).process(Mode::Separate, &[1], &[]));
    let out: Vec<f32> = first(&processes(&r)[0]).iter().map(|&b| f32::from_bits(b)).collect();
    // The ranges in the order of the outputs; fine_err (index 3) is not a parameter.
    let ranges = [
        (0, -60.0, 12.0),
        (1, -0.3, 0.7),
        (2, 0.0, 1.0),
        (4, 0.0, 1.9),
        (5, 0.0, 1.0),
        (6, 1.0, 16.0),
        (7, -1.0, 1.0),
        (8, 0.0, 1.0),
        (9, 0.0, 1.0),
    ];
    for (k, lo, hi) in ranges {
        assert!(out[k] >= lo && out[k] <= hi, "output {k} after a NaN: {} is not in [{lo}, {hi}]", out[k]);
    }
}

// ---- 3. "log" --------------------------------------------------------------------------------------------------------------

#[test]
fn a_log_parameter_takes_log2_from_the_host_and_the_flow_reads_the_value() {
    let lo = 20.0f64.log2();
    let hi = 20000.0f64.log2();
    let mid = (lo + hi) / 2.0;
    // The host's values of freq and count, and what the flow reads: F32(2^h) for freq (nums.py), the nearest integer for count.
    type Round = (Option<(f64, f64)>, f32, f32);
    let rounds: [Round; 7] = [
        (None, 1000.0, 64.0),
        (Some((lo, 100.4f64.log2())), 20.0, 100.0),
        (Some((hi, 100.6f64.log2())), 20000.0, 101.0),
        // sqrt(20 * 20000) = 632.455532..., and 2^6.5 = 90.50...
        (Some((mid, 6.5)), f32::from_bits(0x441e_1d27), 91.0),
        // 2^9.5 = 724.077343...
        (Some((9.5, 0.0)), f32::from_bits(0x4435_04f3), 1.0),
        (Some((lo - 1.0, -3.0)), 20.0, 1.0),
        (Some((20.0, 20.0)), 20000.0, 1024.0),
    ];
    let mut s = start("logf");
    for (k, (host, _, _)) in rounds.iter().enumerate() {
        if let Some((freq, count)) = *host {
            s = s.events(&[set(0, "freq", freq), set(0, "count", count)]);
        }
        s = s.process(Mode::Separate, &[1], &[]);
        if k == 3 {
            s = s.get("freq");
        }
    }
    let r = run(s);
    for (k, (p, (_, freq, count))) in processes(&r).iter().zip(&rounds).enumerate() {
        assert_eq!(first(p), vec![freq.to_bits(), count.to_bits()], "round {k}: freq {freq}, count {count}");
    }
    near("get_value of a log parameter is log2", values(&r)[0], mid, 1e-6);
}

// ---- 4. and 5. the frames of the changes ------------------------------------------------------------------------------

/// The value of a parameter at each frame: `init`, then the `value` events of `id` (the last one of a frame wins).
fn timeline(events: &[Ev], id: &str, init: f32, frames: usize) -> Vec<f32> {
    let mut v = init;
    (0..frames)
        .map(|n| {
            for e in events.iter().filter(|e| e.at == n && e.id == number(id) && e.kind == "value") {
                v = e.v as f32;
            }
            v
        })
        .collect()
}

/// fx.split over `x` (the channels x[0], x[1], sc) with the values of a and b at each frame.
fn split_model(x: &[Vec<f32>], a: &[f32], b: &[f32]) -> Vec<Vec<f32>> {
    let mut out = vec![Vec::new(); 3];
    let (mut l, mut r) = (0.0f32, 0.0f32);
    for n in 0..a.len() {
        let g = b[n] * b[n];
        l = x[0][n] * a[n] + g + 0.5 * l;
        r = x[1][n] * a[n] - g + 0.25 * r;
        out[0].push(l);
        out[1].push(r);
        out[2].push(x[2][n] * a[n] + b[n]);
    }
    out
}

fn split_inputs(frames: usize) -> Vec<Vec<f32>> {
    (0..3).map(|k| signal(300 + k, frames)).collect()
}

/// Changes at the frames 0, 37, 63 (two ids), 100 (one id twice) and 127.
fn changes() -> Vec<Ev> {
    vec![
        set(0, "a", 0.25),
        set(37, "b", 0.5),
        set(63, "a", 0.75),
        set(63, "b", -0.25),
        set(100, "a", 0.125),
        set(100, "a", 0.625),
        set(127, "a", 1.0),
    ]
}

#[test]
fn a_change_takes_effect_at_its_frame() {
    let x = split_inputs(144);
    let rows = |from: usize, to: usize| x.iter().map(|c| c[from..to].to_vec()).collect::<Vec<_>>();
    // 128 frames with the changes (the last one at the last frame), then 16 with none: the values stay.
    let r = run(start("split").events(&changes()).process(Mode::Separate, &[128], &rows(0, 128)).process(
        Mode::Separate,
        &[16],
        &rows(128, 144),
    ));
    let got = processes(&r);
    let want = split_model(&x, &timeline(&changes(), "a", 0.5, 144), &timeline(&changes(), "b", 0.0, 144));
    let part = |from: usize, to: usize| want.iter().map(|c| c[from..to].to_vec()).collect::<Vec<_>>();
    assert_outputs("the call with the changes", &got[0], &part(0, 128), COMPARE_FROM);
    assert_outputs("the call after it", &got[1], &part(128, 144), COMPARE_FROM);
}

#[test]
fn changes_at_one_frame_are_one_call_and_no_call_has_no_frame() {
    // The param stage of fx.boom indexes out of its array for k >= 4, also in a call of 0 frames (11.6). So a wrapper that calls for
    // each event, or for the frames from 0 to 0 with the value before, panics here; one that merges the changes of a frame does not.
    let x = [signal(310, 40)];
    let part = |from: usize, to: usize| vec![x[0][from..to].to_vec()];
    let r = run(start("boom")
        .flush(&[set(0, "k", 7.0)])
        .events(&[set(0, "k", 0.0), set(16, "k", 5.0), set(16, "k", 1.0), set(24, "k", 6.0), set(24, "k", 2.0)])
        .process(Mode::Separate, &[32], &part(0, 32))
        .events(&[set(0, "k", 4.0), set(0, "k", 3.0)])
        .process(Mode::Separate, &[8], &part(32, 40)));
    let mut y = 0.0f32;
    let want: Vec<f32> = (0..40)
        .map(|n| {
            let g = match n {
                0..=15 => 1.0,
                16..=23 => 2.0,
                24..=31 => 4.0,
                _ => 8.0,
            };
            y = g * x[0][n] + 0.5 * y;
            y
        })
        .collect();
    let got = processes(&r);
    assert_outputs("the first call", &got[0], &[want[..32].to_vec()], COMPARE_FROM);
    assert_outputs("the second call", &got[1], &[want[32..].to_vec()], COMPARE_FROM);
}

#[test]
fn the_output_does_not_depend_on_how_the_frames_are_split_into_calls() {
    let mut events = changes();
    events.extend([set(128, "b", 1.5), set(129, "b", -1.0), set(199, "a", -2.0)]);
    let x = split_inputs(200);
    let (a, b) = (timeline(&events, "a", 0.5, 200), timeline(&events, "b", 0.0, 200));
    let want = split_model(&x, &a, &b);
    let sevens: Vec<usize> = std::iter::repeat_n(7, 28).chain([4]).collect();
    let splits: [(Mode, &[usize]); 7] = [
        (Mode::Separate, &[200]),
        // calls that start at frames of changes, and calls that start one frame before and after them
        (Mode::Separate, &[37, 26, 137]),
        (Mode::Separate, &[36, 1, 26, 1, 136]),
        (Mode::Separate, &[1, 63, 64, 72]),
        (Mode::Separate, &sevens),
        // the pointers of the channels of one buffer move with each part of the call
        (Mode::InPlace, &[200]),
        (Mode::InPlace, &[37, 163]),
    ];
    let mut s = Script::new();
    for (mode, split) in splits {
        assert_eq!(split.iter().sum::<usize>(), 200);
        s = s.create("cp.split").activate(48000.0, MAX_FRAMES).events(&events).process(mode, split, &x);
    }
    let r = run(s);
    for (k, p) in processes(&r).iter().enumerate() {
        assert_outputs(&format!("split {:?}", splits[k].1), p, &want, COMPARE_FROM);
    }
    model_agrees_with_the_reference_evaluator(&x, &events, &a, &b, &want);
}

/// The model against the reference evaluator at the boundary (14.2), with one `process` for each part between two changes.
fn model_agrees_with_the_reference_evaluator(x: &[Vec<f32>], events: &[Ev], a: &[f32], b: &[f32], want: &[Vec<f32>]) {
    use onsa_tests::flow_ref::boundary::{Boundary, Status};
    use onsa_tests::flow_ref::sema_view::View;
    use onsa_tests::flow_ref::value::Value;
    fn flatten(v: &Value, out: &mut Vec<f32>) {
        match v {
            Value::F32(x) => out.push(*x),
            Value::Array(vs) | Value::Struct(vs) => vs.iter().for_each(|v| flatten(v, out)),
            other => panic!("an output value that is not F32: {other:?}"),
        }
    }
    onsa_diag::stack::run(|| {
        let input = onsa_driver::read_input(Some(&onsa_tests::case::repo_root().join(PARAMS_CASE))).unwrap();
        let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
        let an = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        let module = an.analysis.module_of_file(an.pkg.modules[0].file).expect("the module of fx.onsa");
        let def = an.analysis.defs_of_module(module).find(|(_, d)| d.name == "split").map(|(id, _)| id).expect("split");
        let mut boundary = Boundary::new(View::new(&an), def, 48000.0);
        assert_eq!(boundary.init(&[], None).unwrap_or_else(|e| panic!("{e:?}")), Status::Ok);
        let mut cuts: Vec<usize> = events.iter().map(|e| e.at).chain([0, a.len()]).collect();
        cuts.sort_unstable();
        cuts.dedup();
        let mut got = vec![Vec::new(); 3];
        for w in cuts.windows(2) {
            let (from, to) = (w[0], w[1]);
            let params = [("a", Value::F32(a[from])), ("b", Value::F32(b[from]))];
            let main: Vec<Value> =
                (from..to).map(|n| Value::Array(vec![Value::F32(x[0][n]), Value::F32(x[1][n])])).collect();
            let sc: Vec<Value> = (from..to).map(|n| Value::F32(x[2][n])).collect();
            let inputs: [(&str, &[Value]); 2] = [("x", &main), ("sc", &sc)];
            let (status, outs) =
                boundary.process(&params, &inputs, to - from, None).unwrap_or_else(|e| panic!("{e:?}"));
            assert_eq!(status, Status::Ok);
            for v in &outs {
                let mut f = Vec::new();
                flatten(v, &mut f);
                for (k, y) in f.into_iter().enumerate() {
                    got[k].push(y);
                }
            }
        }
        for (k, (g, w)) in got.iter().zip(want).enumerate() {
            let bits: Vec<u32> = g.iter().map(|f| f.to_bits()).collect();
            assert_same(&format!("channel {k}, evaluator against model"), &bits, w, 0);
        }
    });
}

// ---- 6. modulation -----------------------------------------------------------------------------------------------------

/// fx.ev over `x`, with (frames, a, b) for each part.
fn ev_model(x: &[f32], parts: &[(usize, f32, f32)]) -> Vec<f32> {
    let (mut y, mut n) = (0.0f32, 0);
    let mut out = Vec::new();
    for &(frames, a, b) in parts {
        for _ in 0..frames {
            y = x[n] * a + b * b + 0.5 * y;
            out.push(y);
            n += 1;
        }
    }
    assert_eq!(n, x.len());
    out
}

/// The outputs of calls of 8 frames of one instance of fx.ev, one after the other, against the model.
fn check_ev_calls(what: &str, runs: &[Processed], x: &[f32], parts: &[(usize, f32, f32)]) {
    let want = ev_model(x, parts);
    assert_eq!(runs.len() * 8, want.len(), "{what}: the number of calls");
    for (k, p) in runs.iter().enumerate() {
        assert_outputs(&format!("{what}, call {k}"), p, &[want[8 * k..8 * k + 8].to_vec()], COMPARE_FROM);
    }
}

#[test]
fn modulation_is_added_to_the_value_and_get_value_has_none() {
    let x = signal(320, 56);
    let part = |k: usize| vec![x[8 * k..8 * k + 8].to_vec()];
    let r = run(start("ev")
        // a value and an amount at one frame, then no event: the amount stays.
        .events(&[set(0, "a", 0.25), amount(0, "a", 0.5)])
        .process(Mode::Separate, &[8], &part(0))
        .get("a")
        .process(Mode::Separate, &[8], &part(1))
        // a new value with the old amount, then the amount back to 0 inside a call.
        .events(&[set(0, "a", 0.125)])
        .process(Mode::Separate, &[8], &part(2))
        .events(&[amount(3, "a", 0.0)])
        .process(Mode::Separate, &[8], &part(3))
        // the sum is brought into the range, the value under it stays.
        .events(&[set(0, "a", 1.75), amount(0, "a", 0.5), amount(4, "a", 0.0)])
        .process(Mode::Separate, &[8], &part(4))
        .events(&[amount(0, "a", -1.0), set(0, "a", -1.75), amount(4, "a", 0.25)])
        .process(Mode::Separate, &[8], &part(5))
        .get("a")
        // two parameters, each with its own amount.
        .events(&[set(0, "a", 0.5), amount(0, "a", 0.0), amount(0, "b", 0.5), set(2, "b", 0.25)])
        .process(Mode::Separate, &[8], &part(6))
        .get("a")
        .get("b"));
    let parts = [
        (8, 0.75, 0.0),
        (8, 0.75, 0.0),
        (8, 0.625, 0.0),
        (3, 0.625, 0.0),
        (5, 0.125, 0.0),
        (4, 2.0, 0.0),
        (4, 1.75, 0.0),
        (4, -2.0, 0.0),
        (4, -1.5, 0.0),
        (2, 0.5, 0.5),
        (6, 0.5, 0.75),
    ];
    check_ev_calls("modulation", &processes(&r), &x, &parts);
    assert_eq!(values(&r), vec![0.25, -1.75, 0.5, 0.25], "get_value is the value without the amount");
}

#[test]
fn modulation_of_log_step_integer_and_bool_parameters() {
    // "log" (S-1475): the amount is added to log2 of the value, so 1 is one octave.
    let h = 1000.0f64.log2();
    let mut s = start("logf")
        .events(&[set(0, "freq", h), amount(0, "freq", 1.0), set(0, "count", 6.0), amount(0, "count", 1.0)])
        .process(Mode::Separate, &[1], &[])
        .get("freq")
        .get("count")
        .events(&[amount(0, "freq", -1.0), amount(0, "count", 0.0)])
        .process(Mode::Separate, &[1], &[])
        .events(&[amount(0, "freq", 0.0)])
        .process(Mode::Separate, &[1], &[]);
    let logs = [(2000.0f32, 128.0f32), (500.0, 64.0), (1000.0, 64.0)];
    // step 0.1, integer step 2 and Bool (true from 0.5 up, S-1475), each round with what the flow reads.
    let base = |id: &str, v: f64| set(0, id, v);
    let m = |id: &str, v: f64| amount(0, id, v);
    let rounds: [(Vec<Ev>, Grid); 6] = [
        (
            vec![base("db", -6.0), m("db", 0.04), base("odd", 3.0), m("odd", 0.9), m("flag", 0.5)],
            Grid { db: -6.0, odd: 3.0, flag: 1.0, ..GRID },
        ),
        (vec![m("flag", 0.49999999999999994)], Grid { db: -6.0, odd: 3.0, flag: 0.0, ..GRID }),
        (vec![m("db", 0.06), m("odd", 1.1), m("flag", 0.4)], Grid { db: -5.9, odd: 5.0, flag: 0.0, ..GRID }),
        (vec![m("db", -0.14), m("odd", -5.0), m("flag", 0.6)], Grid { db: -6.1, odd: 1.0, flag: 1.0, ..GRID }),
        (
            vec![m("db", 100.0), m("odd", 100.0), base("flag", 1.0), m("flag", -0.5)],
            Grid { db: 12.0, odd: 15.0, flag: 1.0, ..GRID },
        ),
        (vec![m("db", -100.0), m("odd", 0.0), m("flag", -0.6)], Grid { db: -60.0, odd: 3.0, flag: 0.0, ..GRID }),
    ];
    s = s.create("cp.grid").activate(48000.0, MAX_FRAMES);
    for (events, _) in &rounds {
        s = s.events(events).process(Mode::Separate, &[1], &[]);
    }
    // the amounts back to 0: the values under them.
    s = s.get("db").get("odd").get("flag").events(&[m("db", 0.0), m("flag", 0.0)]).process(Mode::Separate, &[1], &[]);
    let r = run(s);
    let runs = processes(&r);
    assert_eq!(runs.len(), logs.len() + rounds.len() + 1);
    for (k, (p, (freq, count))) in runs.iter().zip(logs).enumerate() {
        assert_eq!(first(p), vec![freq.to_bits(), count.to_bits()], "log round {k}: freq {freq}, count {count}");
    }
    for (k, (p, (_, want))) in runs[logs.len()..].iter().zip(&rounds).enumerate() {
        assert_eq!(first(p), want.outputs(), "grid round {k}");
    }
    assert_eq!(first(runs.last().unwrap()), Grid { db: -6.0, odd: 3.0, flag: 1.0, ..GRID }.outputs(), "amounts 0");
    let v = values(&r);
    near("get_value of freq under an amount", v[0], h, 1e-6);
    near("get_value of count under an amount", v[1], 6.0, 1e-12);
    assert_eq!(v[2..], [-6.0, 3.0, 1.0], "get_value of db, odd, flag under an amount");
}

// ---- 7. flush ------------------------------------------------------------------------------------------------------------

#[test]
fn what_flush_changes_is_read_from_the_start_of_the_next_process() {
    let x = signal(330, 32);
    let part = |k: usize| vec![x[8 * k..8 * k + 8].to_vec()];
    let r = run(Script::new()
        // before activate (the main thread)
        .create("cp.ev")
        .flush(&[set(0, "a", 0.25), amount(0, "b", 0.5)])
        .get("a")
        .get("b")
        .activate(48000.0, MAX_FRAMES)
        .process(Mode::Separate, &[8], &part(0))
        // between two calls
        .flush(&[set(0, "a", 0.75)])
        // A call with no frame (outside the rules of CLAP) leaves the change for the next one.
        .process(Mode::Separate, &[0, 8], &part(1))
        .flush(&[set(0, "a", 1.0), set(0, "a", -0.5)])
        .get("a")
        .process(Mode::Separate, &[8], &part(2))
        .flush(&[amount(0, "a", 0.25)])
        .flush(&[amount(0, "b", 0.0)])
        .process(Mode::Separate, &[8], &part(3))
        // active, before the first call
        .create("cp.ev")
        .activate(48000.0, MAX_FRAMES)
        .flush(&[set(0, "a", 1.5)])
        .process(Mode::Separate, &[8], &part(0)));
    let runs = processes(&r);
    let (one, two) = runs.split_at(4);
    check_ev_calls("flush", one, &x, &[(8, 0.25, 0.5), (8, 0.75, 0.5), (8, -0.5, 0.5), (8, -0.25, 0.0)]);
    check_ev_calls("flush before the first call", two, &x[..8], &[(8, 1.5, 0.0)]);
    assert_eq!(values(&r), vec![0.25, 0.0, -0.5]);
}

// ---- 8. reset, deactivate, activate ----------------------------------------------------------------------------------

#[test]
fn reset_and_a_new_activation_keep_the_values_and_the_amounts() {
    let x = [signal(340, 8)];
    let r = run(Script::params_run(&x));
    let runs = processes(&r);
    assert_eq!(runs.len(), 4);
    // Every call starts from the state of init (the flow does not use the sample rate).
    let kept = ev_model(&x[0], &[(8, 0.25, 0.5)]);
    for (k, p) in runs[..3].iter().enumerate() {
        assert_outputs(&format!("call {k}"), p, std::slice::from_ref(&kept), COMPARE_FROM);
    }
    let changed = ev_model(&x[0], &[(8, -1.0, 0.5)]);
    assert_outputs("after a flush while deactivated", &runs[3], &[changed], COMPARE_FROM);
    assert_eq!(values(&r), vec![0.25, 0.0, -1.0]);
}

// ---- 9. events that are not for a parameter ------------------------------------------------------------------------

#[test]
fn an_event_of_another_space_or_with_an_unknown_id_does_nothing() {
    let x = signal(350, 24);
    let part = |k: usize| vec![x[8 * k..8 * k + 8].to_vec()];
    let foreign = [
        Ev { space: 1, ..set(2, "a", 1.5) },
        Ev { space: 1, ..amount(3, "a", 0.5) },
        Ev { id: u32::MAX, ..set(4, "a", 1.5) },
        Ev { id: number("a") + 1, ..amount(5, "a", 0.5) },
        Ev { space: 0x7FFF, ..set(6, "b", 1.0) },
    ];
    let flushed: Vec<Ev> = foreign.iter().map(|&e| Ev { at: 0, ..e }).collect();
    let r = run(start("ev")
        .events(&[set(0, "a", 0.25)])
        .process(Mode::Separate, &[8], &part(0))
        .events(&foreign)
        .process(Mode::Separate, &[8], &part(1))
        .flush(&flushed)
        .get("a")
        .get("b")
        .process(Mode::Separate, &[8], &part(2)));
    check_ev_calls("foreign events", &processes(&r), &x, &[(24, 0.25, 0.0)]);
    assert_eq!(values(&r), vec![0.25, 0.0]);
}

// ---- 10. a panic of the param stage --------------------------------------------------------------------------------

/// fx.boom from the state of init with the factor t[k] = `g`.
fn boom_model(x: &[f32], g: f32) -> Vec<f32> {
    let mut y = 0.0f32;
    x.iter()
        .map(|&x| {
            y = g * x + 0.5 * y;
            y
        })
        .collect()
}

#[test]
fn a_value_that_panics_gives_zeros_and_a_reset_with_a_right_value_brings_the_sound_back() {
    let x = [signal(360, 8)];
    let r = run(start("boom")
        .process(Mode::Separate, &[8], &x)
        .events(&[set(0, "k", 5.0)])
        .process(Mode::Separate, &[8], &x)
        // reset keeps the value: the same panic again.
        .reset()
        .process(Mode::Separate, &[8], &x)
        .reset()
        .events(&[set(0, "k", 1.0)])
        .process(Mode::Separate, &[8], &x));
    let runs = processes(&r);
    assert_eq!(runs.len(), 4);
    assert_outputs("before the panic", &runs[0], &[boom_model(&x[0], 1.0)], COMPARE_FROM);
    assert_eq!(runs[1].outs, vec![vec![0u32; 8]], "the call with the value that panics");
    assert_eq!(runs[2].outs, vec![vec![0u32; 8]], "after a reset the value is still there");
    assert_outputs("after a reset and a right value", &runs[3], &[boom_model(&x[0], 2.0)], COMPARE_FROM);
}

/// Only until M10-03: the wrapper then resets on its own before the next call (14.3), and this test is deleted or turned round.
#[test]
fn until_m10_03_the_calls_after_a_panic_stay_silent_without_a_reset() {
    let x = [signal(361, 8)];
    let r = run(start("boom")
        .events(&[set(0, "k", 5.0)])
        .process(Mode::Separate, &[8], &x)
        .events(&[set(0, "k", 1.0)])
        .process(Mode::Separate, &[8], &x));
    for (k, p) in processes(&r).iter().enumerate() {
        assert_eq!(p.outs, vec![vec![0u32; 8]], "call {k}");
    }
}
