//! The texts of the parameters and the state of the CLAP wrapper at the boundary (M10-02 U2/t): the C host loads the plugin library of
//! tests/pipeline/clap_params and checks `value_to_text`, `text_to_value`, `save` and `load` (spec tools.md §5 "プラグインのパラメータの
//! 字", 14.3 "パラメータ" and "状態と構成", 11.7; S-1462, S-1464, S-1474, S-1475; CLAP 1.2.10 params.h, state.h and stream.h; the
//! decisions 13 to 15 of M10-02, as far as the host sees them). Written from the spec before the implementation: the expected texts and
//! bits are worked out with exact fractions (nums.py), the expected samples are the F32 operations of each flow's body; no value is an
//! output of the wrapper.
//!
//! The harness is `onsa_tests::clap`; the commands `stateext`, `text`, `parse`, `save`, `load`, `host-params`, `rescans` and `locale`
//! are added to its host (clap_host.c).
//!
//! The number of the case is the order of the work ticket:
//! 1. value -> text (five significant digits, all the digits of the integer part, at most 9 decimals, no "-0", the unit, the types,
//!    "log", steps and range). 2. text -> value. 3. value -> text -> value -> text. 4. a locale with a decimal comma.
//! 5. the bytes of `save`. 6. `save` then `load` in another instance. 7. what `load` accepts. 8. what `load` refuses.
//! 9. the sizes of the reads and writes. 10. `rescan`. 11. a flow with no parameter has no `clap.state`.
//!
//! S-1480 supplies provisional expectations at the edges of the text and state formats.
//!
//! S-1552: the value of a line is the bytes up to the newline. A line of an id that no parameter has is not read, and a value that is
//! not of the form of the knob's type gives that knob its default. The knobs in groups and the enum knobs are in ../clap_knobs.rs.

use super::{run, values as gets};
use onsa_tests::clap::*;

/// The words of every answer with this tag.
fn words(r: &Reply, tag: &str) -> Vec<Vec<String>> {
    r.all(tag).iter().map(|s| s.0[0].split(' ').map(str::to_string).collect()).collect()
}

/// Each `text`: the string, or None when it gave false. Nothing is written past the capacity, and a text that was given ends inside it.
fn texts(r: &Reply) -> Vec<Option<String>> {
    words(r, "text")
        .iter()
        .map(|w| {
            assert_eq!(w[3], "ok", "value_to_text wrote past the capacity: {w:?}");
            if w[1] == "0" {
                return None;
            }
            assert!(!w[2].ends_with('!'), "a text with no NUL inside the capacity: {w:?}");
            Some(String::from_utf8(unhex(&w[2]).unwrap()).expect("a text that is UTF-8"))
        })
        .collect()
}

/// Each `parse`: whether it gave true, and the bits of `out_value` (`UNTOUCHED` when nothing was written).
fn parsed(r: &Reply) -> Vec<(bool, u64)> {
    words(r, "parse").iter().map(|w| (w[1] == "1", u64::from_str_radix(&w[2], 16).unwrap())).collect()
}

/// What the host puts in `out_value` before `text_to_value`.
const UNTOUCHED: u64 = 0x3ff0_1234_5678_9abc;

/// Each `save`: whether it gave true, and the bytes that the stream took.
fn saves(r: &Reply) -> Vec<(bool, String)> {
    words(r, "save")
        .iter()
        .map(|w| (w[1] == "1", String::from_utf8(unhex(&w[4]).unwrap()).expect("a state that is UTF-8")))
        .collect()
}

/// Each `load`: whether it gave true, the number of `rescan` calls during it and their flags.
fn loads(r: &Reply) -> Vec<(bool, u32, u32)> {
    words(r, "load").iter().map(|w| (w[1] == "1", w[3].parse().unwrap(), w[5].parse().unwrap())).collect()
}

/// `CLAP_PARAM_RESCAN_VALUES`.
const VALUES: u32 = 1;
const LOADED: (bool, u32, u32) = (true, 1, VALUES);
const REFUSED: (bool, u32, u32) = (false, 0, 0);

fn made(flow: &str) -> Script {
    Script::new().create(&format!("cp.{flow}"))
}

/// One command for each item on an instance of `flow`, in runs small enough that the answers of one run stay inside a pipe.
fn batched<T>(flow: &str, items: &[T], add: impl Fn(Script, &T) -> Script) -> Vec<Reply> {
    items.chunks(400).map(|part| run(part.iter().fold(made(flow), &add))).collect()
}

/// The tolerance allows either the value of the type or, for a continuous F32, the decimal before rounding.
fn near(what: &str, got: f64, want: f64) {
    assert!((got - want).abs() <= 1e-6 * want.abs().max(1.0), "{what}: got {got}, want {want}");
}

fn f(x: f32) -> f64 {
    x as f64
}

// ---- the states ------------------------------------------------------------------------------------------------------

/// A state of the form of 14.3: the version of every plugin here is 1.0.0.
fn state(lines: &[&str]) -> String {
    let mut s = String::from("onsa-state 1 1.0.0\n");
    for line in lines {
        s += line;
        s += "\n";
    }
    s + "end\n"
}

const TABLE_IDS: [&str; 11] =
    ["on", "steps", "voices.n", "whole", "level", "cutoff", "size", "half", "off", "cont", "title"];

/// The parameters of fx.table at their defaults, brought through the path of the parameters (voices 4 -> 5, off 0.27 -> 0.3).
const TABLE_DEFAULT: [&str; 11] = [
    "on = true",
    "steps = 3",
    "voices.n = 5",
    "whole = 0x40000000",
    "level = 0xbdcccccd",
    "cutoff = 0x447a0000",
    "size = 64",
    "half = 0x3fc00000",
    "off = 0x3e99999a",
    "cont = 0x3fd0000000000000",
    "title = 0x3f000000",
];

/// Other values of every parameter of fx.table, all in range and on the steps.
const TABLE_OTHER: [&str; 11] = [
    "on = false",
    "steps = -4",
    "voices.n = 15",
    "whole = 0x40e00000",
    "level = 0xc0c00000",
    "cutoff = 0x43dc0000",
    "size = 256",
    "half = 0x40200000",
    "off = 0x3f000000",
    "cont = 0xbfe0000000000000",
    "title = 0x3e800000",
];

/// The host's values (14.3: log2 for "log").
fn table_default_host() -> [f64; 11] {
    [1.0, 3.0, 5.0, 2.0, f(-0.1), 1000f64.log2(), 6.0, 1.5, f(0.3), 0.25, 0.5]
}

fn table_other_host() -> [f64; 11] {
    [0.0, -4.0, 15.0, 7.0, -6.0, 440f64.log2(), 8.0, 2.5, 0.5, -0.5, 0.25]
}

fn get_table(mut s: Script) -> Script {
    for id in TABLE_IDS {
        s = s.get(id);
    }
    s
}

const GRID_IDS: [&str; 9] = ["db", "shift", "fine", "third", "third64", "odd", "half", "cont", "flag"];

/// The values of fx.grid and what its body makes of them.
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
    flag: bool,
}

impl Grid {
    fn outputs(&self) -> Vec<u32> {
        let fine_err = ((self.fine - 0.3) * 1.0e17) as f32;
        let flag = if self.flag { 1.0 } else { 0.0 };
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
            flag,
        ]
        .iter()
        .map(|x: &f32| x.to_bits())
        .collect()
    }

    fn host(&self) -> [f64; 9] {
        let flag = if self.flag { 1.0 } else { 0.0 };
        [
            f(self.db),
            f(self.shift),
            self.fine,
            f(self.third),
            self.third64,
            f(self.odd),
            f(self.half),
            f(self.cont),
            flag,
        ]
    }
}

const G: Grid = Grid {
    db: -0.1,
    shift: 0.0,
    fine: 0.3,
    third: 0.6666667,
    third64: 2.0 / 3.0,
    odd: 3.0,
    half: 0.5,
    cont: 0.3,
    flag: true,
};
const G_LINES: [&str; 9] = [
    "db = 0xbdcccccd",
    "shift = 0x00000000",
    "fine = 0x3fd3333333333333",
    "third = 0x3f2aaaab",
    "third64 = 0x3fe5555555555555",
    "odd = 3",
    "half = 0x3f000000",
    "cont = 0x3e99999a",
    "flag = true",
];

/// Values unlike those of `G` in every line (db -6, shift 0.7, fine 1, third 5/3, third64 1, odd 15, half 1, cont 1, flag false).
const H_LINES: [&str; 9] = [
    "db = 0xc0c00000",
    "shift = 0x3f333333",
    "fine = 0x3ff0000000000000",
    "third = 0x3fd55556",
    "third64 = 0x3ff0000000000000",
    "odd = 15",
    "half = 0x3f800000",
    "cont = 0x3f800000",
    "flag = false",
];

const GRID_DEFAULT: [&str; 9] = [
    "db = 0x00000000",
    "shift = 0x3e4ccccd",
    "fine = 0x0000000000000000",
    "third = 0x00000000",
    "third64 = 0x0000000000000000",
    "odd = 1",
    "half = 0x00000000",
    "cont = 0x3f000000",
    "flag = false",
];

/// The events that give the values of `G` (every one is brought to its step, 11.7).
fn g_events() -> Vec<Ev> {
    [
        ("db", -0.0999),
        ("shift", 0.001),
        ("fine", 0.31),
        ("third", 0.7),
        ("third64", 0.7),
        ("odd", 2.0),
        ("half", 0.25),
        ("cont", 0.3),
        ("flag", 1.0),
    ]
    .iter()
    .map(|&(id, v)| set(0, id, v))
    .collect()
}

fn get_grid(mut s: Script) -> Script {
    for id in GRID_IDS {
        s = s.get(id);
    }
    s
}

fn check_grid(what: &str, got: &[f64], want: &Grid) {
    assert_eq!(got.len(), GRID_IDS.len());
    for ((id, g), w) in GRID_IDS.iter().zip(got).zip(want.host()) {
        near(&format!("{what}: get_value of {id}"), *g, w);
    }
}

// ---- 1. value -> text ------------------------------------------------------------------------------------------------

#[expect(clippy::approx_constant, reason = "Keep the decimal input used for the rounding and locale cases")]
const PI_INPUT: f64 = 3.14159265358979;

fn check_texts(cases: &[(&str, f64, &str)], flow: &str) {
    let mut s = made(flow);
    for &(id, v, _) in cases {
        s = s.text(id, v);
    }
    let got = texts(&run(s));
    assert_eq!(got.len(), cases.len());
    for (g, &(id, v, want)) in got.iter().zip(cases) {
        assert_eq!(g.as_deref(), Some(want), "value_to_text of {id} = {v:e}");
    }
}

#[test]
fn a_float_has_five_significant_digits_all_the_integer_digits_and_at_most_9_decimals() {
    check_texts(
        &[
            // the integer part is whole; the rest is cut at five digits.
            ("wide", 12345.5, "12346"),
            ("wide", -12345.5, "-12346"),
            ("wide", 12345.6, "12346"),
            ("wide", 123456.0, "123456"),
            ("wide", 1234567.8, "1234568"),
            ("wide", -987654321.0, "-987654321"),
            ("wide", 999999999.7, "1000000000"),
            ("wide", 100000.4, "100000"),
            ("wide", 99999.7, "100000"),
            ("wide", 9.999999, "10"),
            ("wide", 100.0, "100"),
            ("wide", 1.5, "1.5"),
            ("wide", 0.1, "0.1"),
            ("wide", PI_INPUT, "3.1416"),
            ("wide", 0.30000000000000004, "0.3"),
            // at most 9 decimals, no exponent.
            ("wide", 0.000123456, "0.00012346"),
            ("wide", 0.0000123456, "0.000012346"),
            ("wide", 0.00000123456, "0.000001235"),
            ("wide", -0.000012345678, "-0.000012346"),
            ("wide", 6.0e-10, "0.000000001"),
            ("wide", -6.0e-10, "-0.000000001"),
            // no "-0".
            ("wide", 4.0e-10, "0"),
            ("wide", -4.0e-10, "0"),
            ("wide", -0.0, "0"),
            ("wide", 0.0, "0"),
            // the double is not the decimal tie that it looks like: the side of the double decides (x * 10^d + 0.5 in double
            // arithmetic, or a round-half-even of that product, gives another text).
            ("wide", 1.00005, "1.0001"),
            ("wide", 2.00005, "2"),
            ("wide", 1.00105, "1.001"),
            ("wide", 1.00025, "1.0003"),
            ("wide", 100.005, "100"),
            ("wide", 100.025, "100.03"),
            ("wide", 1000.05, "1000"),
            ("wide", 1000.45, "1000.5"),
            ("wide", 12345.4999999, "12345"),
            ("wide", 0.0100015, "0.010001"),
            ("wide", 0.0100085, "0.010009"),
            ("wide", 1.0005e-6, "0.000001"),
            ("wide", 1.5e-9, "0.000000001"),
            ("wide", 2.5e-9, "0.000000003"),
            // the text is of the value that the flow reads: brought into the range.
            ("wide", 2.0e9, "1000000000"),
            ("wide", f64::NEG_INFINITY, "-1000000000"),
        ],
        "txt",
    );
}

#[test]
fn the_text_is_of_the_value_of_the_type_with_the_unit_and_stays_inside_the_buffer() {
    check_texts(
        &[
            ("time", 100.0, "100 µs"),
            ("time", 12345.6, "12346 µs"),
            ("time", 123456.0, "123456 µs"),
            // the F32 of 1.000050001 is 1.0000499..., the F64 text would be 1.0001.
            ("time", 1.000050001, "1 µs"),
            ("time", 0.1, "0.1 µs"),
            ("time", 4.0e-10, "0 µs"),
            ("time", -5.0, "0 µs"),
            ("time", -0.0, "0 µs"),
            ("time", 2.0e6, "1000000 µs"),
            ("share", 33.333333, "33.333 %"),
            ("share", 100.0, "100 %"),
            ("share", 101.0, "100 %"),
            ("share", 0.0001, "0.0001 %"),
        ],
        "txt",
    );
    // a buffer of 256 bytes, then the exact size, then smaller ones: nothing past the capacity (checked by `texts`), and a text
    // that is given ends inside it and is UTF-8.
    let caps = [11, 10, 5, 1, 0];
    let mut s = made("txt");
    for cap in caps {
        s = s.text_cap("wide", cap, -987654321.0);
    }
    for cap in [10, 9, 8, 1] {
        s = s.text_cap("time", cap, 12345.6);
    }
    let got = texts(&run(s));
    assert_eq!(got[0].as_deref(), Some("-987654321"), "a buffer of the text and its NUL");
    assert_eq!(got[1..5], [None, None, None, None]);
    assert_eq!(got[6..], [None, None, None]);
    assert_eq!(got[5].as_deref(), Some("12346 µs"), "a buffer of the text and its NUL");
}

#[test]
fn a_step_an_integer_and_a_bool_are_written_as_the_flow_reads_them() {
    let table: &[(&str, f64, &str)] = &[
        ("level", -0.0999, "-0.1 dB"),
        ("level", 1.0e-7, "0 dB"),
        ("level", -0.00001, "0 dB"),
        ("level", -5.96, "-6 dB"),
        ("level", -6.1, "-6.1 dB"),
        ("level", 100.0, "12 dB"),
        ("level", -100.0, "-60 dB"),
        ("whole", 2.5, "3"),
        ("voices.n", 4.0, "5"),
        ("voices.n", 16.0, "15"),
        ("voices.n", 0.0, "1"),
        ("half", 1.0, "1.5"),
        ("off", 0.27, "0.3"),
        ("steps", 3.0, "3"),
        ("steps", 2.5, "3"),
        ("steps", -2.5, "-2"),
        ("steps", -3.7, "-4"),
        ("steps", 100.0, "16"),
        ("steps", -100.0, "-4"),
        ("on", 1.0, "On"),
        ("on", 0.0, "Off"),
        ("on", 0.5, "On"),
        ("on", 0.49, "Off"),
        ("on", 7.0, "On"),
        ("on", -7.0, "Off"),
    ];
    check_texts(table, "table");
    check_texts(
        &[
            ("third", 0.7, "0.66667"),
            ("third", 1.6, "1.6667"),
            ("third64", 0.7, "0.66667"),
            ("shift", 0.001, "0"),
            ("shift", -0.21, "-0.2"),
            ("fine", 0.31, "0.3"),
            ("half", -0.75, "-0.5"),
            ("half", 0.25, "0.5"),
            ("odd", 2.0, "3"),
            ("flag", 1.0, "On"),
            ("flag", 0.0, "Off"),
        ],
        "grid",
    );
    check_texts(
        &[
            ("small", -128.0, "-128"),
            ("small", 127.0, "127"),
            ("small", -1000.0, "-128"),
            ("small", 1000.0, "127"),
            ("small", -2.5, "-2"),
            ("low", -2147483648.0, "-2147483648"),
            // the last step inside the range is 2147483392.
            ("low", 2147483647.0, "2147483392"),
            ("low", 127.9, "0"),
            ("low", 128.0, "256"),
            ("high", 4294967295.0, "4294967295"),
            ("high", 0.0, "4294967000"),
        ],
        "txt",
    );
    // an id that no parameter has; and the calls change no value.
    let r =
        run(get_table(made("table").text("nothing", 1.0).parse("nothing", "1").text("level", -6.0).text("on", 0.0)));
    let got = texts(&r);
    assert_eq!(got[0], None, "value_to_text of an unknown id");
    assert_eq!(parsed(&r), [(false, UNTOUCHED)], "text_to_value of an unknown id");
    for ((id, g), w) in TABLE_IDS.iter().zip(gets(&r)).zip(table_default_host()) {
        near(&format!("get_value of {id} after value_to_text"), g, w);
    }
}

#[test]
fn a_log_parameter_is_written_from_the_log2_of_the_host() {
    check_texts(
        &[
            ("cutoff", 1000f64.log2(), "1000 Hz"),
            ("cutoff", 20f64.log2(), "20 Hz"),
            ("cutoff", 20000f64.log2(), "20000 Hz"),
            ("cutoff", 9.5, "724.08 Hz"),
            ("cutoff", 12345.6f64.log2(), "12346 Hz"),
            ("cutoff", 0.0, "20 Hz"),
            ("cutoff", 100.0, "20000 Hz"),
            ("size", 6.0, "64"),
            ("size", 100.4f64.log2(), "100"),
            ("size", 20.0, "1024"),
            ("size", -3.0, "1"),
        ],
        "table",
    );
    check_texts(&[("freq", 1000f64.log2(), "1000"), ("freq", 9.5, "724.08"), ("count", 6.0, "64")], "logf");
}

// ---- 2. text -> value ------------------------------------------------------------------------------------------------

fn check_parse(cases: &[(&str, &str, f64)], flow: &str) {
    let mut s = made(flow);
    for &(id, text, _) in cases {
        s = s.parse(id, text);
    }
    let got = parsed(&run(s));
    assert_eq!(got.len(), cases.len());
    for (&(ok, bits), &(id, text, want)) in got.iter().zip(cases) {
        assert!(ok, "text_to_value of {id}: {text:?} gave false");
        near(&format!("text_to_value of {id}: {text:?}"), f64::from_bits(bits), want);
    }
}

#[test]
fn a_typed_number_is_read_with_or_without_the_unit_and_takes_the_path_of_the_parameters() {
    let level = f(-0.1);
    check_parse(
        &[
            ("level", "\t.5\tdB\t", 0.5),
            ("level", "5.", 5.0),
            ("level", "-6", -6.0),
            ("level", "-6 dB", -6.0),
            ("level", "-6dB", -6.0),
            ("level", "  -6   dB  ", -6.0),
            ("level", " -6 ", -6.0),
            ("level", "-6 DB", -6.0),
            ("level", "-6 db", -6.0),
            ("level", "-6Db", -6.0),
            ("level", "+3", 3.0),
            ("level", "+3.5 dB", 3.5),
            ("level", "0", 0.0),
            ("level", "-0", 0.0),
            ("level", "012", 12.0),
            ("level", "11.000", 11.0),
            // the typed value takes the path of every value (14.3): steps and range.
            ("level", "-0.0999", level),
            ("level", "100", 12.0),
            ("level", "-100 dB", -60.0),
            ("level", "99999999999999999999999999999999999999999", 12.0),
            ("cutoff", "1000", 1000f64.log2()),
            ("cutoff", "1000 Hz", 1000f64.log2()),
            ("cutoff", "1000hz", 1000f64.log2()),
            ("cutoff", "440 HZ", 440f64.log2()),
            ("cutoff", "99999", 20000f64.log2()),
            ("cutoff", "1", 20f64.log2()),
            ("size", "256", 8.0),
            ("steps", "3", 3.0),
            ("steps", "-4", -4.0),
            ("steps", "+7", 7.0),
            ("steps", "2.5", 3.0),
            ("steps", "99", 16.0),
            ("voices.n", "4", 5.0),
            ("cont", "0.5", 0.5),
            ("cont", "-0.25", -0.25),
            ("on", "On", 1.0),
            ("on", "Off", 0.0),
            ("on", "on", 1.0),
            ("on", "ON", 1.0),
            ("on", "oFf", 0.0),
            ("on", "1", 1.0),
            ("on", "0", 0.0),
            ("on", "  on  ", 1.0),
        ],
        "table",
    );
    check_parse(
        &[
            ("time", "100 µs", 100.0),
            ("time", "100µS", 100.0),
            ("time", " 100 µs ", 100.0),
            ("time", "100", 100.0),
            ("share", "50 %", 50.0),
            ("share", "50%", 50.0),
            ("wide", "-987654321", -987654321.0),
            ("wide", "12346", 12346.0),
            ("wide", "0.000001235", 0.000001235),
            ("small", "-1000", -128.0),
            ("low", "2147483647", 2147483392.0),
            ("low", "-2147483648", -2147483648.0),
        ],
        "txt",
    );
    // Check every digit of U32::MAX and the tie just below it without a relative tolerance.
    let r = run(made("txt").parse("high", "4294967295").parse("high", "4294967294.5"));
    assert_eq!(parsed(&r), [(true, 4294967295.0f64.to_bits()); 2]);
    // The unit of grid.flag is absent from both its display and its accepted inputs.
    check_parse(&[("flag", "On", 1.0), ("flag", "Off", 0.0), ("flag", "1", 1.0), ("flag", "0", 0.0)], "grid");
    let r = run(made("grid").parse("flag", "On switch").parse("flag", "0 switch"));
    assert_eq!(parsed(&r), [(false, UNTOUCHED); 2]);
}

#[test]
fn a_text_of_another_form_fails_and_changes_nothing() {
    let level = [
        "", " ", "   ", "dB", " dB", "abc", "12 Hz", "12 d", "12 B", "12 dBx", "12 dBA", "12 dB dB", "12 x", "12a",
        "a12", "1.2.3", "1..2", "1,5", "1,5 dB", "1e1", "1E1", "inf", "-inf", "nan", "NaN", "0x10", "--3", "+-3", "-",
        "+", ".", "- dB", "12 dB .", "dB 12", "12 3", "12 dB 3", "12;", "12 %",
    ];
    let bool_ =
        ["", " ", "true", "false", "yes", "No", "2", "Onn", "O n", "0.0", "1.0", "01", "00", "+1", "-0", "On Off"];
    let mut table: Vec<(&str, &str)> = level.iter().map(|&t| ("level", t)).collect();
    table.extend(bool_.iter().map(|&t| ("on", t)));
    table.extend([
        ("level", "- 5"),
        ("level", "+\t5"),
        ("level", "5\n"),
        ("cont", "0.5 dB"),
        ("cont", "0.5 x"),
        ("steps", "abc"),
        ("steps", "3 dB"),
        ("steps", ""),
        ("steps", "1e3"),
    ]);
    table.extend([("cutoff", "1000 kHz"), ("cutoff", "1 000"), ("cutoff", "1000 H")]);
    let other = [
        ("time", "100 us"),
        ("time", "100 ΜS"),
        ("time", "100 s"),
        ("time", "100 µ"),
        ("share", "50 percent"),
        ("share", "50 %%"),
    ];
    for (flow, cases) in [("table", &table[..]), ("txt", &other[..])] {
        let mut s = made(flow);
        if flow == "table" {
            // values that are not the defaults, so that a change would show.
            s = s.load(state(&TABLE_OTHER).as_bytes());
        }
        for &(id, text) in cases {
            s = s.parse(id, text);
        }
        if flow == "table" {
            s = get_table(s).save();
        }
        let r = run(s);
        let got = parsed(&r);
        assert_eq!(got.len(), cases.len());
        for (g, &(id, text)) in got.iter().zip(cases) {
            assert_eq!(*g, (false, UNTOUCHED), "text_to_value of {id}: {text:?}");
        }
        if flow == "table" {
            for ((id, g), w) in TABLE_IDS.iter().zip(gets(&r)).zip(table_other_host()) {
                near(&format!("get_value of {id} after the failures"), g, w);
            }
            assert_eq!(saves(&r), [(true, state(&TABLE_OTHER))]);
        }
    }
}

// ---- 3. value -> text -> value -> text -------------------------------------------------------------------------------

/// Values of every parameter of a flow: all the points of the steps where there are few, else points spread over the range.
fn round_cases(flow: &str) -> Vec<(&'static str, f64)> {
    let mut out: Vec<(&'static str, f64)> = Vec::new();
    let spread = |out: &mut Vec<(&'static str, f64)>, id: &'static str, lo: f64, hi: f64, n: u32| {
        out.extend((0..=n).map(|k| (id, lo + (hi - lo) * k as f64 / n as f64)));
    };
    match flow {
        "table" => {
            out.extend((0..=720).map(|k| ("level", (k as f64 - 600.0) / 10.0)));
            spread(&mut out, "cutoff", 20f64.log2(), 20000f64.log2(), 97);
            spread(&mut out, "size", 0.0, 10.0, 97);
            spread(&mut out, "cont", -1.0, 1.0, 201);
            spread(&mut out, "title", 0.0, 1.0, 97);
            out.extend((-4..=16).map(|k| ("steps", k as f64)));
            out.extend((0..8).map(|k| ("voices.n", (2 * k + 1) as f64)));
            out.extend((0..=8).map(|k| ("whole", k as f64)));
            out.extend((0..5).map(|k| ("half", k as f64 + 0.5)));
            out.extend((0..=10).map(|k| ("off", k as f64 / 10.0)));
            out.extend([("on", 0.0), ("on", 1.0)]);
        }
        "grid" => {
            out.extend((0..=5).map(|k| ("third", k as f64 / 3.0)));
            out.extend((0..=3).map(|k| ("third64", k as f64 / 3.0)));
            out.extend((0..=10).map(|k| ("fine", k as f64 / 10.0)));
            out.extend((0..=10).map(|k| ("shift", (k as f64 - 3.0) / 10.0)));
            out.extend((-2..=2).map(|k| ("half", k as f64 / 2.0)));
            spread(&mut out, "cont", 0.0, 1.0, 101);
        }
        _ => {
            spread(&mut out, "wide", -1.0e9, 1.0e9, 31);
            out.extend((0..40).map(|k| ("wide", 1.7e-10 * 3.3f64.powi(k % 30) * if k % 2 == 0 { 1.0 } else { -1.0 })));
            spread(&mut out, "time", 0.0, 1.0e6, 37);
            out.extend((0..20).map(|k| ("time", 1.3e-9 * 5.7f64.powi(k))));
            spread(&mut out, "share", 0.0, 100.0, 57);
            out.extend([("small", -128.0), ("small", 0.0), ("small", 127.0)]);
            out.extend([("low", -2147483648.0), ("low", 1024.0), ("low", 2147483392.0)]);
            out.extend([("high", 4294967000.0), ("high", 4294967295.0)]);
        }
    }
    out
}

#[test]
fn the_text_of_a_value_that_was_read_from_a_text_is_the_same_text() {
    for flow in ["table", "grid", "txt"] {
        let cases = round_cases(flow);
        let all = |replies: Vec<Reply>| -> Vec<String> {
            replies.iter().flat_map(texts).map(|t| t.expect("value_to_text gave false")).collect()
        };
        let first = all(batched(flow, &cases, |s, &(id, v)| s.text(id, v)));
        assert_eq!(first.len(), cases.len());
        if flow == "table" {
            // the text of the point k of level is the decimal of (k - 600) / 10.
            for (k, t) in first[..=720].iter().enumerate() {
                let tenths = k as i64 - 600;
                let sign = if tenths < 0 { "-" } else { "" };
                let (whole, part) = (tenths.abs() / 10, tenths.abs() % 10);
                let want = if part == 0 { format!("{sign}{whole} dB") } else { format!("{sign}{whole}.{part} dB") };
                assert_eq!(*t, want, "point {k} of level");
            }
        }
        let typed: Vec<(&str, &String)> = cases.iter().map(|c| c.0).zip(&first).collect();
        let values: Vec<(bool, u64)> =
            batched(flow, &typed, |s, &(id, t)| s.parse(id, t)).iter().flat_map(parsed).collect();
        assert_eq!(values.len(), cases.len());
        let again: Vec<(&str, f64)> = typed
            .iter()
            .zip(&values)
            .map(|(&(id, t), &(ok, bits))| {
                assert!(ok, "text_to_value of {id} does not read its own text {t:?}");
                (id, f64::from_bits(bits))
            })
            .collect();
        let second = all(batched(flow, &again, |s, &(id, v)| s.text(id, v)));
        assert_eq!(second.len(), cases.len());
        for (((id, v), a), b) in cases.iter().zip(&first).zip(&second) {
            assert_eq!(b, a, "{id} = {v}: the second text");
        }
    }
}

// ---- 4. the locale ---------------------------------------------------------------------------------------------------

#[test]
fn a_locale_with_a_decimal_comma_changes_no_text_and_no_state() {
    let commands = |mut s: Script| {
        s = s
            .create("cp.table")
            .text("cont", 0.5)
            .text("level", -0.0999)
            .text("cutoff", 9.5)
            .parse("cont", "0.5")
            .parse("level", "-0.1 dB")
            .parse("cont", "0,5")
            .parse("level", "1,5 dB")
            .load(state(&TABLE_OTHER).as_bytes())
            .save();
        s = get_table(s);
        s.create("cp.txt").text("time", 12345.6).text("wide", PI_INPUT)
    };
    let with = run(commands(Script::new().locale()));
    let name = words(&with, "locale")[0][1].clone();
    if name == "none" {
        eprintln!("SKIPPED: no locale with a decimal comma on this machine");
        return;
    }
    let without = run(commands(Script::new()));
    let want = ["0.5", "-0.1 dB", "724.08 Hz", "12346 µs", "3.1416"];
    for (what, r) in [(name.as_str(), &with), ("C", &without)] {
        let got: Vec<String> = texts(r).into_iter().map(|t| t.expect("value_to_text gave false")).collect();
        assert_eq!(got, want, "{what}: value_to_text");
        let p = parsed(r);
        assert!(p[0].0 && p[1].0, "{what}: text_to_value of a text with a point");
        near(what, f64::from_bits(p[0].1), 0.5);
        near(what, f64::from_bits(p[1].1), f(-0.1));
        assert_eq!(p[2..], [(false, UNTOUCHED), (false, UNTOUCHED)], "{what}: a decimal comma");
        assert_eq!(loads(r), [LOADED], "{what}");
        assert_eq!(saves(r), [(true, state(&TABLE_OTHER))], "{what}");
        for ((id, g), w) in TABLE_IDS.iter().zip(gets(r)).zip(table_other_host()) {
            near(&format!("{what}: get_value of {id}"), g, w);
        }
    }
}

// ---- 5. the bytes of save --------------------------------------------------------------------------------------------

#[test]
fn the_state_is_the_values_of_the_parameters_in_their_order_byte_for_byte() {
    let txt = state(&[
        "wide = 0x40c81ccccccccccd",
        "time = 0x4640e666",
        "small = -128",
        "low = -2147483648",
        "high = 4294967295",
        "share = 0x42055555",
    ]);
    let r = run(made("table")
        .save()
        // the amounts of modulation are not in the state (14.3).
        .flush(&[amount(0, "level", 1.0), amount(0, "on", -1.0), amount(0, "cutoff", 2.0), amount(0, "cont", 0.5)])
        .save()
        .create("cp.grid")
        .save()
        .flush(&g_events())
        .save()
        .create("cp.txt")
        .flush(&[
            set(0, "wide", 12345.6),
            set(0, "time", 12345.6),
            set(0, "small", -128.0),
            set(0, "low", -3.0e9),
            set(0, "high", 4294967295.0),
            set(0, "share", 33.333333),
        ])
        .save());
    let table = state(&TABLE_DEFAULT);
    let want = [table.clone(), table, state(&GRID_DEFAULT), state(&G_LINES), txt];
    let got = saves(&r);
    assert_eq!(got.len(), want.len());
    for (k, (g, w)) in got.iter().zip(&want).enumerate() {
        assert_eq!(*g, (true, w.clone()), "save {k}");
    }
}

// ---- 6. save, then load in another instance --------------------------------------------------------------------------

/// fx.ev over `x`, with (frames, a, b) for each part: y[n] = x[n] a + b b + 0.5 y[n-1].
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

#[test]
fn a_saved_state_loaded_in_another_instance_gives_the_same_values_and_output() {
    let saved = state(&G_LINES);
    let one = |s: Script| s.process(Mode::Separate, &[1], &[]);
    // loaded before activate
    let mut s = made("grid").load(saved.as_bytes()).save();
    s = one(get_grid(s).activate(48000.0, MAX_FRAMES));
    // loaded when active, before the first call
    s = s.create("cp.grid").activate(48000.0, MAX_FRAMES).load(saved.as_bytes()).save();
    s = one(get_grid(s));
    // loaded between two calls of a running instance
    s = one(s.create("cp.grid").activate(48000.0, MAX_FRAMES));
    s = one(one(get_grid(s.load(saved.as_bytes()).save())));
    // loaded while deactivated again
    s = one(s.create("cp.grid").activate(48000.0, MAX_FRAMES));
    s = s.deactivate().load(saved.as_bytes()).save();
    s = one(get_grid(s).activate(48000.0, MAX_FRAMES));
    let r = run(s);
    assert_eq!(loads(&r), [LOADED; 4]);
    assert_eq!(saves(&r), vec![(true, saved.clone()); 4]);
    let values = gets(&r);
    assert_eq!(values.len(), 4 * GRID_IDS.len());
    for (k, got) in values.chunks(GRID_IDS.len()).enumerate() {
        check_grid(&format!("instance {k}"), got, &G);
    }
    let default =
        Grid { db: 0.0, shift: 0.2, fine: 0.0, third: 0.0, third64: 0.0, odd: 1.0, half: 0.0, cont: 0.5, flag: false };
    let want = [G, G, default, G, G, default, G];
    let runs: Vec<Processed> = r.all("process").iter().map(|s| s.processed()).collect();
    assert_eq!(runs.len(), want.len());
    for (k, (p, w)) in runs.iter().zip(&want).enumerate() {
        assert_eq!(p.statuses, [CONTINUE], "process {k}");
        let first: Vec<u32> = p.outs.iter().map(|o| o[0]).collect();
        assert_eq!(
            first,
            w.outputs(),
            "process {k} (db, shift, fine, fine_err, third, third64, odd, half, cont, flag)"
        );
    }
}

#[test]
fn a_load_keeps_the_state_of_the_flow_and_the_amounts_of_modulation() {
    let x = signal(410, 24);
    let part = |k: usize| vec![x[8 * k..8 * k + 8].to_vec()];
    let loaded = state(&["a = 0x3f400000", "b = 0x3f000000"]);
    let r = run(made("ev")
        .activate(48000.0, MAX_FRAMES)
        .events(&[set(0, "a", 0.25), amount(0, "a", 0.25)])
        .process(Mode::Separate, &[8], &part(0))
        .load(loaded.as_bytes())
        .get("a")
        .get("b")
        .save()
        .process(Mode::Separate, &[8], &part(1))
        .process(Mode::Separate, &[8], &part(2)));
    assert_eq!(loads(&r), [LOADED]);
    assert_eq!(gets(&r), [0.75, 0.5], "get_value is the loaded value, without the amount");
    assert_eq!(saves(&r), [(true, loaded)]);
    // no reset: y goes on; the amount 0.25 of `a` stays.
    let want = ev_model(&fade(48000.0, &x), &[(8, 0.5, 0.0), (16, 1.0, 0.5)]);
    for (k, s) in r.all("process").iter().enumerate() {
        assert_outputs(&format!("call {k}"), &s.processed(), &[want[8 * k..8 * k + 8].to_vec()], COMPARE_FROM);
    }
}

// ---- 7. what load accepts --------------------------------------------------------------------------------------------

#[test]
fn a_state_of_the_form_is_read_whatever_the_order_the_ids_and_the_values() {
    let other = TABLE_OTHER;
    let default = TABLE_DEFAULT;
    let mut reversed = other;
    reversed.reverse();
    // lines of ids that no parameter has: thrown away, however long, also twice.
    let long = format!("{} = 1", "x".repeat(6000));
    let near_known = format!("level{} = 0x41400000", "x".repeat(6000));
    let mut unknown: Vec<&str> = vec!["zzz = 5", "Level = 0x41400000", "level2 = 0x41400000", "leve = 1", &long];
    unknown.extend(&other[..6]);
    unknown.extend([near_known.as_str(), "x.y_9 = true", "zzz = 5", "__ = -0", ". = 0x3f8000003f800000"]);
    unknown.extend(&other[6..]);
    let many: Vec<String> = (0..1000).map(|k| format!("gone{k} = {k}")).collect();
    let mut thousand: Vec<&str> = many.iter().map(String::as_str).collect();
    thousand.extend(other);
    // a value of another form than the type of the input: the default.
    let wrong = [
        "on = 0",
        "steps = 0x3f800000",
        "voices.n = true",
        "whole = 7",
        "level = 0x4000000000000000",
        "cutoff = false",
        "size = 0x43800000",
        "half = -1",
        "off = true",
        "cont = 0x3f000000",
        "title = 0000000000",
    ];
    // NaN and the infinities: the default.
    let odd_floats = [
        "on = false",
        "steps = -4",
        "voices.n = 15",
        "whole = 0x7fc00000",
        "level = 0x7f800000",
        "cutoff = 0xff800000",
        "size = 256",
        "half = 0x7f800001",
        "off = 0xffc00000",
        "cont = 0x7ff8000000000000",
        "title = 0xff800000",
    ];
    let odd_floats_saved = [
        "on = false",
        "steps = -4",
        "voices.n = 15",
        default[3],
        default[4],
        default[5],
        "size = 256",
        default[7],
        default[8],
        default[9],
        default[10],
    ];
    // outside the range and off the steps: the path of the parameters.
    let outside = [
        "on = true",
        "steps = 9999999999",
        "voices.n = 4",
        "whole = 0x40200000",
        "level = 0x42c80000",
        "cutoff = 0x3f800000",
        "size = 4294967295",
        "half = 0x41100000",
        "off = 0x3e8a3d71",
        "cont = 0x4014000000000000",
        "title = 0xbf800000",
    ];
    let outside_saved = [
        "on = true",
        "steps = 16",
        "voices.n = 5",
        "whole = 0x40400000",
        "level = 0x41400000",
        "cutoff = 0x41a00000",
        "size = 1024",
        "half = 0x40900000",
        "off = 0x3e99999a",
        "cont = 0x3ff0000000000000",
        "title = 0x00000000",
    ];
    let below = ["steps = -9999999999", "voices.n = 0000000016", "size = -1", "cont = 0xfff0000000000000"];
    let below_saved: [&str; 11] = {
        let mut d = default;
        d[1] = "steps = -4";
        d[2] = "voices.n = 15";
        d[6] = "size = 1";
        d
    };
    // after the line "end" nothing is read.
    let mut tail = state(&other).into_bytes();
    tail.extend(b"garbage \x00\xff\nlevel = 0x41400000\nend\n");
    tail.extend([b'z'; 10000]);
    // the version of the plugin is written but not used.
    let body = &state(&other)["onsa-state 1 1.0.0".len()..];
    let older = format!("onsa-state 1 0.0.1{body}");
    let newer = format!("onsa-state 1 123.456.7890{body}");
    let two_lines: [&str; 11] = {
        let mut d = default;
        d[0] = other[0];
        d[1] = other[1];
        d
    };
    let cases: Vec<(&str, Vec<u8>, &[&str; 11])> = vec![
        ("the order of save", state(&other).into_bytes(), &other),
        ("no line: every id takes its default", state(&[]).into_bytes(), &default),
        ("the reverse order", state(&reversed).into_bytes(), &other),
        ("two lines only", state(&["steps = -4", "on = false"]).into_bytes(), &two_lines),
        ("unknown ids", state(&unknown).into_bytes(), &other),
        ("wrong types", state(&wrong).into_bytes(), &default),
        ("NaN and infinity", state(&odd_floats).into_bytes(), &odd_floats_saved),
        ("outside", state(&outside).into_bytes(), &outside_saved),
        ("below", state(&below).into_bytes(), &below_saved),
        ("bytes after end", tail, &other),
        ("an older version", older.into_bytes(), &other),
        ("no line again", state(&[]).into_bytes(), &default),
        ("a one-character version", format!("onsa-state 1 x{body}").into_bytes(), &other),
        ("a newer version", newer.into_bytes(), &other),
        ("a valid F64 prefix followed by more bytes", state(&["cont = 0x4018000000000000zz"]).into_bytes(), &default),
        ("a thousand unknown lines", state(&thousand).into_bytes(), &other),
    ];
    let mut s = made("table");
    for (_, input, _) in &cases {
        s = get_table(s.load(input).save());
    }
    let r = run(s);
    let (got_loads, got_saves, got_values) = (loads(&r), saves(&r), gets(&r));
    assert_eq!(got_saves.len(), cases.len());
    for (k, (what, _, want)) in cases.iter().enumerate() {
        assert_eq!(got_loads[k], LOADED, "{what}: load");
        assert_eq!(got_saves[k], (true, state(*want)), "{what}: the state after the load");
    }
    // get_value of three of them on the host's scale.
    let values = |k: usize| &got_values[k * TABLE_IDS.len()..(k + 1) * TABLE_IDS.len()];
    for (k, want) in [(0, table_other_host()), (1, table_default_host())] {
        for ((id, g), w) in TABLE_IDS.iter().zip(values(k)).zip(want) {
            near(&format!("{}: get_value of {id}", cases[k].0), *g, w);
        }
    }
    let outside_host = [1.0, 16.0, 5.0, 3.0, 12.0, 20f64.log2(), 10.0, 4.5, f(0.3), 1.0, 0.0];
    for ((id, g), w) in TABLE_IDS.iter().zip(values(7)).zip(outside_host) {
        near(&format!("outside: get_value of {id}"), *g, w);
    }
}

// ---- 8. what load refuses --------------------------------------------------------------------------------------------

/// Inputs that are not of the form of 14.3, or name an id of the flow twice. Each one would give other values than `G` if it were
/// read.
fn refused_inputs() -> Vec<(String, Vec<u8>)> {
    let good = state(&H_LINES);
    let mut out: Vec<(String, Vec<u8>)> = Vec::new();
    let mut add = |what: &str, input: String| out.push((what.to_string(), input.into_bytes()));
    // every input that stops before the last byte.
    for n in 0..good.len() {
        add(&format!("the first {n} bytes"), good[..n].to_string());
    }
    let body = &good["onsa-state 1 1.0.0\n".len()..];
    for head in [
        "onsa-state 2 1.0.0",
        "onsa-state 10 1.0.0",
        "onsa-state 0 1.0.0",
        "onsa-state 1",
        "onsa-state 1 ",
        "onsa_state 1 1.0.0",
        "ONSA-STATE 1 1.0.0",
        " onsa-state 1 1.0.0",
        "\u{feff}onsa-state 1 1.0.0",
        "onsa-state  1 1.0.0",
        "\nonsa-state 1 1.0.0",
    ] {
        add(&format!("head {head:?}"), format!("{head}\n{body}"));
    }
    add("no head", body.to_string());
    let cut = &good[..good.len() - "end\n".len()];
    for end in ["End\n", "END\n", "end \n", " end\n", "end\r\n", "ends\n", "en\n", "end;\n"] {
        add(&format!("end {end:?}"), format!("{cut}{end}"));
    }
    add("CR LF", good.replace('\n', "\r\n"));
    add("CR alone", good.replace('\n', "\r"));
    // another first line of the body: not of the form "id = value" (the id has another character, or " = " is not there).
    for line in [
        "db=0xc0c00000",
        "db =0xc0c00000",
        "db= 0xc0c00000",
        "db  = 0xc0c00000",
        " db = 0xc0c00000",
        "db\t= 0xc0c00000",
        "db : 0xc0c00000",
        "db",
        "db\0 = 0xc0c00000",
        "d-b = 0xc0c00000",
        "d b = 0xc0c00000",
        " = 1",
        "é = 1",
        "title=\"warm\"",
    ] {
        add(&format!("line {line:?}"), good.replacen("db = 0xc0c00000", line, 1));
    }
    add("an empty line before end", format!("{cut}\nend\n"));
    // an id of the flow twice.
    for again in ["db = 0xc0c00000", "db = 0x41400000", "db = true", "flag = false", "cont = 0x3f800000"] {
        add(&format!("twice: {again}"), format!("{cut}{again}\nend\n"));
    }
    add("twice, the other form first", good.replacen("db = ", "db = 1\ndb = ", 1));
    add("twice, no form", good.replacen("db = ", "db = warm\ndb = warm\ndb = ", 1));
    out
}

#[test]
fn a_state_of_another_form_fails_and_changes_nothing() {
    let cases = refused_inputs();
    let saved = state(&G_LINES);
    let good = state(&H_LINES).into_bytes();
    // a read error at the start, inside the head, inside a line, before the line "end" and before its last byte.
    let fails = [0, 1, 18, 19, good.len() / 2, good.len() - 4, good.len() - 1];
    let reads = fails.iter().map(|&at| (format!("read error at {at}"), good.clone(), Some(at)));
    let all: Vec<(String, Vec<u8>, Option<usize>)> =
        cases.into_iter().map(|(what, input)| (what, input, None)).chain(reads).collect();
    // 30 loads in a run, so that the answers of one run stay inside a pipe.
    for part in all.chunks(30) {
        let mut s = made("grid").flush(&g_events());
        for (_, input, fail) in part {
            s = s.load_by(STREAM_MAX, *fail, input).save();
        }
        s = get_grid(s.rescans()).activate(48000.0, MAX_FRAMES).process(Mode::Separate, &[1], &[]);
        let r = run(s);
        let (got_loads, got_saves) = (loads(&r), saves(&r));
        assert_eq!(got_loads.len(), part.len());
        for (k, (what, _, _)) in part.iter().enumerate() {
            assert_eq!(got_loads[k], REFUSED, "{what}: load");
            assert_eq!(got_saves[k], (true, saved.clone()), "{what}: the state after the load");
        }
        assert_eq!(words(&r, "rescans")[0], ["rescans", "0", "flags", "0"]);
        check_grid("after the failures", &gets(&r), &G);
        let p = r.one("process").processed();
        assert_eq!(p.outs.iter().map(|o| o[0]).collect::<Vec<u32>>(), G.outputs());
    }
}

// ---- 8b. a value of no form, and a line of an unknown id (S-1552) ----------------------------------------------------

/// What is in place of the line of `db` in the state of `H_LINES`, and whether `db` is still read as there.
fn lines_of_s_1552() -> Vec<(Vec<u8>, bool)> {
    let long = "1".repeat(20000);
    // not of the form of an F32: `db` takes its default.
    let mut out: Vec<(Vec<u8>, bool)> = [
        "db =  0xc0c00000",
        "db = 0xc0c00000 ",
        "db = 0xC0C00000",
        "db = 0Xc0c00000",
        "db = c0c00000",
        "db = 0xc0c0000",
        "db = 0xc0c000000",
        "db = 0xc0c000000000000",
        "db = 0xc0c00000000000000",
        "db = 0x",
        "db = 0xc0c0000g",
        "db = ",
        "db = -0xc0c00000",
        "db = +1",
        "db = 1.5",
        "db = -",
        "db = --1",
        "db = True",
        "db = FALSE",
        "db = nan",
        "db = 12345678901",
        "db = -12345678901",
        "db = 0xc0c00000\r",
        "db = 0xc0c00000\0",
        "db = 1 = 2",
        "db = \"warm\"",
        "db = end",
        "db = 0xc0c00000 = 0xc0c00000",
    ]
    .iter()
    .map(|l| (l.as_bytes().to_vec(), false))
    .collect();
    out.push((format!("db = {long}").into_bytes(), false));
    out.push((format!("db = 0x{long}").into_bytes(), false));
    out.push((b"db = \xff\xfe".to_vec(), false));
    // the line of `db` gone for one of an unknown id.
    out.push((format!("{} = zzz", "x".repeat(6000)).into_bytes(), false));
    // lines of unknown ids beside it: thrown away whatever the value.
    let unknown: [&[u8]; 9] = [
        b"zzz = abc",
        b"zzz = 0x3F800000",
        b"title = \"warm\"",
        b"later = Saw tooth",
        b"empty = ",
        b"e = end",
        b"t = a = b",
        b"bytes = \xff\x00\r",
        b"onsa = onsa-state 2",
    ];
    for line in unknown {
        out.push(([b"db = 0xc0c00000\n".as_slice(), line].concat(), true));
    }
    out.push((format!("db = 0xc0c00000\nhuge = {long}{long}").into_bytes(), true));
    out
}

#[test]
fn a_value_of_no_form_is_only_that_default_and_an_unknown_id_is_not_read() {
    let good = state(&H_LINES);
    let at = good.find("db = 0xc0c00000").unwrap();
    let after = at + "db = 0xc0c00000".len();
    let mut default = H_LINES;
    default[0] = GRID_DEFAULT[0];
    let default = state(&default);
    let h = Grid {
        db: -6.0,
        shift: 0.7,
        fine: 1.0,
        third: 1.6666667,
        third64: 1.0,
        odd: 15.0,
        half: 1.0,
        cont: 1.0,
        flag: false,
    };
    let h_default = Grid { db: 0.0, ..h };
    let cases = lines_of_s_1552();
    for max in [1, 7, STREAM_MAX] {
        for part in cases.chunks(8) {
            let mut s = made("grid").activate(48000.0, MAX_FRAMES);
            for (line, _) in part {
                let input = [&good.as_bytes()[..at], line.as_slice(), &good.as_bytes()[after..]].concat();
                // from `G`, so that a load that did nothing would show.
                s = s.load(state(&G_LINES).as_bytes()).load_by(max, None, &input).save();
                s = s.process(Mode::Separate, &[1], &[]);
            }
            let r = run(s);
            assert_eq!(loads(&r), vec![LOADED; 2 * part.len()], "reads of at most {max}");
            let got = saves(&r);
            let runs = r.all("process");
            assert_eq!((got.len(), runs.len()), (part.len(), part.len()));
            for (k, (line, read)) in part.iter().enumerate() {
                let shown = String::from_utf8_lossy(&line[..line.len().min(60)]).into_owned();
                let (text, grid) = if *read { (&good, &h) } else { (&default, &h_default) };
                assert_eq!(got[k], (true, text.clone()), "{shown:?}, reads of at most {max}");
                let first: Vec<u32> = runs[k].processed().outs.iter().map(|o| o[0]).collect();
                assert_eq!(first, grid.outputs(), "{shown:?}, reads of at most {max}");
            }
        }
    }
}

// ---- 9. the sizes of the reads and writes ----------------------------------------------------------------------------

#[test]
fn the_sizes_of_the_reads_and_writes_change_nothing() {
    let good = state(&H_LINES);
    let mut reversed = H_LINES;
    reversed.reverse();
    let long = format!("{} = 1", "y".repeat(3000));
    let mut unknown: Vec<&str> = vec![&long];
    unknown.extend(H_LINES);
    let mut tail = good.clone().into_bytes();
    tail.extend(b"\xff\x00 more");
    let accepted: [Vec<u8>; 4] =
        [good.clone().into_bytes(), state(&reversed).into_bytes(), state(&unknown).into_bytes(), tail];
    let refused: [Vec<u8>; 4] = [
        good.as_bytes()[..good.len() - 1].to_vec(),
        good.replace('\n', "\r\n").into_bytes(),
        good.replacen("db = ", "db= ", 1).into_bytes(),
        good.replacen("end\n", "db = 0xc0c00000\nend\n", 1).into_bytes(),
    ];
    let sizes = [1, 2, 7, STREAM_MAX];
    for max in sizes {
        let mut s = made("grid");
        for input in &refused {
            s = s.load_by(max, None, input).save();
        }
        for at in [1, good.len() - 1] {
            s = s.load_by(max, Some(at), good.as_bytes()).save();
        }
        for input in &accepted {
            // back to the defaults, then the input.
            s = s.load(state(&[]).as_bytes()).load_by(max, None, input).save();
        }
        let r = run(s);
        let mut want_loads = vec![REFUSED; refused.len() + 2];
        let mut want_saves = vec![(true, state(&GRID_DEFAULT)); refused.len() + 2];
        for _ in &accepted {
            want_loads.extend([LOADED, LOADED]);
            want_saves.push((true, good.clone()));
        }
        assert_eq!(loads(&r), want_loads, "reads of at most {max}");
        assert_eq!(saves(&r), want_saves, "reads of at most {max}");
    }

    // short writes give the same bytes; a write that fails makes save give false.
    let n = good.len();
    let limits = [0, 1, 19, n / 2, n - 1];
    let mut s = made("grid").load(good.as_bytes());
    for max in sizes {
        s = s.save_by(max, None).save_by(max, Some(n));
        for limit in limits {
            s = s.save_by(max, Some(limit));
        }
    }
    let got = saves(&run(s));
    assert_eq!(got.len(), sizes.len() * (2 + limits.len()));
    for (k, one) in got.chunks(2 + limits.len()).enumerate() {
        let max = sizes[k];
        assert_eq!(one[0], (true, good.clone()), "writes of at most {max}");
        assert_eq!(one[1], (true, good.clone()), "writes of at most {max}, with room for all");
        for (limit, g) in limits.iter().zip(&one[2..]) {
            assert!(!g.0, "writes of at most {max}, an error after {limit} bytes: save gave true");
        }
    }
}

// ---- 10. rescan ------------------------------------------------------------------------------------------------------

#[test]
fn a_load_that_succeeds_calls_rescan_once_and_nothing_else_does() {
    let other = state(&TABLE_OTHER);
    let r = run(made("table")
        .rescans()
        .load(other.as_bytes())
        // the same values again.
        .load(other.as_bytes())
        .load(b"onsa-state 2 1.0.0\nend\n")
        .save()
        .activate(48000.0, MAX_FRAMES)
        .process(Mode::Separate, &[1], &[vec![0.0]])
        .flush(&[set(0, "level", 0.0)])
        .reset()
        .load(other.as_bytes())
        .process(Mode::Separate, &[1], &[vec![0.0]])
        .rescans()
        // a host that has no clap.params: the load is done all the same.
        .host_params(false)
        .create("cp.table")
        .load(other.as_bytes())
        .save()
        .rescans());
    assert_eq!(loads(&r), [LOADED, LOADED, REFUSED, LOADED, (true, 0, 0)]);
    let counts = words(&r, "rescans");
    assert_eq!(counts[0], ["rescans", "0", "flags", "0"], "a new instance");
    assert_eq!(counts[1], ["rescans", "3", "flags", "1"], "one for each load that succeeded");
    assert_eq!(counts[2], ["rescans", "0", "flags", "0"], "no clap.params of the host");
    assert_eq!(saves(&r), [(true, other.clone()), (true, other)]);
}

// ---- 11. a flow with no parameter ------------------------------------------------------------------------------------

#[test]
fn a_flow_with_no_parameter_has_no_state() {
    let r = run(made("plain").state_ext().create("cp.grid").state_ext().create("cp.txt").state_ext());
    let got: Vec<String> = words(&r, "stateext").into_iter().map(|w| w[1].clone()).collect();
    assert_eq!(got, ["0", "1", "1"]);
}
