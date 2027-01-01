//! `onsa probe` (M7-07 U2/t; contract `contract_u2.md`, spec §18.2 and `spec/tools.md` §6; S-1503, S-1524, S-1533, S-1534): the
//! CSV and WAV a run writes, and the exit codes and names of the mistakes. Every value is worked out by hand from the spec: a
//! probe runs at 48000 Hz (with a WAV source, at the rate of the file), so `--seconds 0.00025` is 12 frames, and a number is
//! written as `Show` writes it (§6.3, every value here is exact in `F32`). The words of the messages, of the summary, of the
//! waveform and of the spectrum are not promised, so only the codes, the names and the files are read.

use std::process::Command;

use crate::test_support::{Dir, ONSA, Out, run};

/// 12 frames at 48000 Hz.
const SHORT: &str = "0.00025";

/// A scratch directory with the one file `m.onsa` (no manifest): the module of its flows is `m`.
fn single(tag: &str, src: &str) -> Dir {
    let d = Dir::bare(tag);
    d.write("m.onsa", src);
    d
}

/// `onsa probe <signal> <args> m.onsa` in the directory.
fn probe(d: &Dir, signal: &str, args: &[&str]) -> Out {
    let mut all = vec!["probe", signal];
    all.extend_from_slice(args);
    all.push("m.onsa");
    run(d.root(), &all)
}

fn ok(out: &Out) {
    assert_eq!(out.code, 0, "exit code (stdout: {}, stderr: {})", out.stdout, out.stderr);
}

/// The values of a CSV that `onsa probe <args> -o out.csv` wrote: the first line names the path (its end is read, for the
/// flow may or may not be written before it), then one line a value, a tick with no value being an empty line.
fn values_of(d: &Dir, path: &str) -> Vec<String> {
    let text = std::fs::read_to_string(d.root().join("out.csv")).expect("out.csv was written");
    let body = text.strip_suffix('\n').unwrap_or_else(|| panic!("the CSV does not end its last line: {text:?}"));
    let mut lines = body.split('\n').map(str::to_string);
    let head = lines.next().unwrap_or_default();
    assert!(head == path || head.ends_with(&format!(".{path}")), "the first line names {path:?}: {head:?}");
    lines.collect()
}

/// Run a probe into `out.csv` and give its values; `path` is the signal path (without the flow).
fn csv(d: &Dir, signal: &str, path: &str, args: &[&str]) -> Vec<String> {
    let mut all = args.to_vec();
    all.extend_from_slice(&["-o", "out.csv"]);
    ok(&probe(d, signal, &all));
    values_of(d, path)
}

fn strs(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| s.to_string()).collect()
}

fn repeat(v: &str, n: usize) -> Vec<String> {
    vec![v.to_string(); n]
}

/// The rate and the samples of a WAV of 32-bit floats of one channel (format 3, or the extensible form of it).
fn read_wav(d: &Dir, rel: &str) -> (u32, Vec<f32>) {
    let b = std::fs::read(d.root().join(rel)).unwrap_or_else(|e| panic!("{rel} was written: {e}"));
    let le16 = |i: usize| u16::from_le_bytes([b[i], b[i + 1]]);
    let le32 = |i: usize| u32::from_le_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]]);
    assert!(b.len() > 12 && &b[0..4] == b"RIFF" && &b[8..12] == b"WAVE", "not a WAV");
    let (mut fmt, mut data) = (None, None);
    let mut i = 12;
    while i + 8 <= b.len() {
        let size = le32(i + 4) as usize;
        match &b[i..i + 4] {
            b"fmt " => {
                let tag = le16(i + 8);
                let tag = if tag == 0xFFFE { le16(i + 8 + 24) } else { tag };
                fmt = Some((tag, le16(i + 10), le32(i + 12), le16(i + 22)));
            }
            b"data" => data = Some((i + 8, size)),
            _ => {}
        }
        i += 8 + size + (size & 1);
    }
    let (tag, channels, rate, bits) = fmt.expect("a fmt chunk");
    assert_eq!((tag, channels, bits), (3, 1, 32), "32-bit floats of one channel");
    let (start, size) = data.expect("a data chunk");
    let samples = b[start..start + size].chunks_exact(4).map(|c| f32::from_le_bytes(c.try_into().unwrap())).collect();
    (rate, samples)
}

/// Write a WAV of 32-bit floats: `frames` are the samples interleaved.
fn write_wav(d: &Dir, rel: &str, channels: u16, rate: u32, samples: &[f32]) {
    let size = (samples.len() * 4) as u32;
    let align = channels * 4;
    let mut b = Vec::new();
    b.extend_from_slice(b"RIFF");
    b.extend_from_slice(&(36 + size).to_le_bytes());
    b.extend_from_slice(b"WAVEfmt ");
    b.extend_from_slice(&16u32.to_le_bytes());
    b.extend_from_slice(&3u16.to_le_bytes());
    b.extend_from_slice(&channels.to_le_bytes());
    b.extend_from_slice(&rate.to_le_bytes());
    b.extend_from_slice(&(rate * u32::from(align)).to_le_bytes());
    b.extend_from_slice(&align.to_le_bytes());
    b.extend_from_slice(&32u16.to_le_bytes());
    b.extend_from_slice(b"data");
    b.extend_from_slice(&size.to_le_bytes());
    for s in samples {
        b.extend_from_slice(&s.to_le_bytes());
    }
    std::fs::write(d.root().join(rel), b).unwrap();
}

const DECAY: &str = "\
flow decay(x: F32 at sample, k: F32 at param) -> F32 at sample {
  let y = x * k + prev~(^y) * 0.5
  y
}
";

const DECAY_Y: [&str; 12] = [
    "4.0",
    "2.0",
    "1.0",
    "0.5",
    "0.25",
    "0.125",
    "0.0625",
    "0.03125",
    "0.015625",
    "0.0078125",
    "0.00390625",
    "0.001953125",
];

/// `impulse` is 1.0 and then zeros, `--set` gives a `param` without `@param`, and the CSV is the path and one value a line.
/// The same numbers in a WAV: 32-bit floats of one channel at 48000 Hz.
#[test]
fn an_impulse_through_a_feedback_gives_the_values_in_csv_and_wav() {
    let d = single("probe_decay", DECAY);
    let args = ["--in", "x=impulse", "--set", "k=4.0", "--seconds", SHORT];
    assert_eq!(csv(&d, "decay.y", "y", &args), strs(&DECAY_Y));
    ok(&probe(&d, "decay.y", &[&args[..], &["-o", "out.wav"]].concat()));
    let want: Vec<f32> = DECAY_Y.iter().map(|v| v.parse().unwrap()).collect();
    assert_eq!(read_wav(&d, "out.wav"), (48000, want));
}

const RAMP: &str = "\
flow ramp(
  x: F32 at sample,
  @param(min: 0.0, max: 10.0, default: 2.0, step: 2.5)
  gain_q: F32 at param,
) -> F32 at sample {
  let n = prev~(^n) + x
  let y = n * gain_q
  y
}
";

/// A constant source. The value of a `param` with a `step` goes to the nearest step (§14.3, the middle to the larger),
/// the default too: 2.0 runs as 2.5 and `gain_q=6.25` (between 5.0 and 7.5) as 7.5.
#[test]
fn a_constant_source_and_the_default_and_set_values_go_to_the_steps() {
    let d = single("probe_ramp", RAMP);
    let want = ["1.25", "2.5", "3.75", "5.0", "6.25", "7.5", "8.75", "10.0", "11.25", "12.5", "13.75", "15.0"];
    assert_eq!(csv(&d, "ramp.y", "y", &["--in", "x=0.5", "--seconds", SHORT]), strs(&want));
    let g = csv(&d, "ramp.gain_q", "gain_q", &["--in", "x=0.5", "--set", "gain_q=6.25", "--seconds", SHORT]);
    assert_eq!(g, repeat("7.5", 12));
}

/// A `--set` outside of `min` to `max` is a mistake of the use (it is not brought into the range), on both sides.
#[test]
fn a_set_outside_of_the_range_is_a_mistake_of_the_use() {
    let d = single("probe_range", RAMP);
    let top = csv(&d, "ramp.gain_q", "gain_q", &["--set", "gain_q=10.0", "--seconds", SHORT]);
    assert_eq!(top, repeat("10.0", 12), "the ends of the range are inside");
    for value in ["gain_q=11.0", "gain_q=-1.0"] {
        let out = probe(&d, "ramp.y", &["--set", value, "--seconds", SHORT]);
        assert_eq!(out.code, 2, "{value}: {}", out.stderr);
        assert!(out.stderr.contains("gain_q"), "{value}: the name is shown: {}", out.stderr);
    }
}

const INTS: &str = "\
flow count(s0: F32 at init, step_q: I32 at param, open_q: Bool at param) -> F32 at sample {
  let n = prev~(^n, s0) + 0.5
  let c = prev~(^c) + step_q
  let out = if open_q { c } else { 0 - c }
  if out > 0 { n } else { 0.0 - n }
}
";

/// An `init` input, an integer and a `Bool` `param` given by `--set`: `n` starts at the `init` value (`prev~`'s second argument), and a
/// `Bool` is 0 or 1 in the CSV.
#[test]
fn init_integer_and_bool_inputs_are_set_and_a_bool_is_0_or_1() {
    let d = single("probe_ints", INTS);
    let args = ["--set", "s0=10.0", "--set", "step_q=3", "--set", "open_q=false", "--seconds", SHORT];
    let out: Vec<String> = (1..=12).map(|i| format!("-{}", 3 * i)).collect();
    assert_eq!(csv(&d, "count.out", "out", &args), out);
    let n: Vec<String> =
        (21..=32).map(|i| if i % 2 == 0 { format!("{}.0", i / 2) } else { format!("{}.5", i / 2) }).collect();
    assert_eq!(csv(&d, "count.n", "n", &args), n);
    assert_eq!(csv(&d, "count.open_q", "open_q", &args), repeat("0", 12));
}

const HOST: &str = "\
flow host(mic_in: F32 at sample, gate_in: Bool at sample, @host(tempo) bpm: F64 at param) -> F32 at sample {
  let hit = mic_in > 0.0
  let y = if gate_in || bpm < 1.0 { 0.0 } else { mic_in + 1.0 }
  if hit { y } else { y * 1.0 }
}
";

/// `@host` has its default (tempo 120.0) and no `--set` is asked for it. An input with no `--in` is silent (a `Bool` one is
/// `false`) and the run tells it in a line: the inputs are named in the output.
#[test]
fn an_input_without_a_source_is_silent_and_named_and_host_has_its_default() {
    let d = single("probe_silent", HOST);
    let out = probe(&d, "host.y", &["--seconds", SHORT, "-o", "out.csv"]);
    ok(&out);
    let told = format!("{}{}", out.stdout, out.stderr);
    assert!(told.contains("mic_in") && told.contains("gate_in"), "the inputs with no source are told: {told}");
    assert_eq!(values_of(&d, "y"), repeat("1.0", 12));
    assert_eq!(csv(&d, "host.bpm", "bpm", &["--seconds", SHORT]), repeat("120.0", 12));
}

/// An `impulse` into a signal of `Bool`: 1 at the first frame only.
#[test]
fn a_bool_signal_is_1_and_0_in_the_csv() {
    let d = single("probe_bool", HOST);
    let mut want = repeat("0", 12);
    want[0] = "1".to_string();
    assert_eq!(csv(&d, "host.hit", "hit", &["--in", "mic_in=impulse", "--seconds", SHORT]), want);
}

const CLOCK: &str = "\
flow ticks() -> F32 at sample {
  let sr = sample_rate()
  let n = prev~(^n) + 1.0
  n + sr
}
";

/// Without `--seconds` the run is 1 second at 48000 Hz; the flow is written with its module path.
#[test]
fn the_default_is_one_second_at_48000_hertz() {
    let d = single("probe_clock", CLOCK);
    let rows = csv(&d, "m.ticks.n", "n", &[]);
    assert_eq!(rows.len(), 48000);
    assert_eq!((rows[0].as_str(), rows[47999].as_str()), ("1.0", "48000.0"));
}

/// `sample_rate()` reads 48000; with no `-o` the run prints its summary and ends with 0.
#[test]
fn without_an_output_file_the_run_prints_and_ends_with_0() {
    let d = single("probe_print", CLOCK);
    let out = probe(&d, "ticks.n", &["--seconds", SHORT]);
    ok(&out);
    assert!(!out.stdout.trim().is_empty(), "a summary on the standard output: {}", out.stderr);
}

const GATE: &str = "\
flow child(x: F32 at sample) -> F32 at sample {
  let k = 3.0
  x * k
}
flow gate() -> F32 at sample {
  let n = prev~(^n) + 1.0
  let c = child~(n).when~(n > 2.0 && n < 5.0)
  c
}
";

/// A part that is stopped: its input has no value before the first run (an empty line), keeps the value of the last run while
/// it is stopped, and a constant `let` has its value from the start. In a WAV a tick with no value is 0.
#[test]
fn a_stopped_part_gives_empty_lines_before_its_first_run_and_keeps_the_last_value() {
    let d = single("probe_gate", GATE);
    let mut want = strs(&["", "", "3.0"]);
    want.extend(repeat("4.0", 9));
    assert_eq!(csv(&d, "gate.c.x", "c.x", &["--seconds", SHORT]), want);
    assert_eq!(csv(&d, "gate.c.k", "c.k", &["--seconds", SHORT]), repeat("3.0", 12));
    ok(&probe(&d, "gate.c.x", &["--seconds", SHORT, "-o", "out.wav"]));
    let mut samples = vec![0.0, 0.0, 3.0];
    samples.extend([4.0; 9]);
    assert_eq!(read_wav(&d, "out.wav"), (48000, samples));
}

const EVENTS: &str = "\
flow ev(e: F32 at event) -> F32 at sample {
  let s = prev~(^s) + e
  s
}
flow evf(notes_in: F32 at event) -> F32 at sample {
  let c = ev~(notes_in)
  c
}
";

/// No event comes (`--in` is not written, and the input is told): the input of the part has no value at any frame.
#[test]
fn a_signal_of_events_that_never_come_is_all_empty_lines() {
    let d = single("probe_events", EVENTS);
    let out = probe(&d, "evf.c.e", &["--seconds", SHORT, "-o", "out.csv"]);
    ok(&out);
    assert!(format!("{}{}", out.stdout, out.stderr).contains("notes_in"), "the input is told: {}", out.stderr);
    assert_eq!(values_of(&d, "c.e"), repeat("", 12));
}

const PARTS: &str = "\
pub struct Duo[T] {
  a: T,
  b: T,
}

pub flow acc(x: F32 at sample) -> F32 at sample {
  let n = prev~(^n) + x
  n
}
";

const TOP: &str = "\
use parts.{Duo, acc}

flow top(x: F32 at sample) -> F32 at sample {
  let saws = par i in 0 ..< 3 {
    acc~(x * F32.from(i))
  }
  let d = Duo { a: x * 2.0, b: x * 8.0 }
  let t = (x * 3.0, x > 0.0)
  let z = acc~(x) * 1.0
  let y = saws[2] + d.b + t.0 + z
  if t.1 { y } else { 0.0 }
}
";

/// A package of two modules, the path left out (§18.2): a replica of `par` (the number before the node of §11.6), an element
/// of the array, a field of a generic struct, an element of a tuple, a node in an expression.
#[test]
fn signals_of_replicas_fields_elements_and_parts_in_a_package() {
    let d = Dir::pkg("probe_paths");
    d.write("parts.onsa", PARTS);
    d.write("main.onsa", TOP);
    let probed = |signal: &str, path: &str| {
        let all = ["probe", signal, "--in", "x=0.5", "--seconds", SHORT, "-o", "out.csv"];
        ok(&run(d.root(), &all));
        values_of(&d, path)
    };
    // The replica 2 of `acc~(x * 2)` adds 1.0 a frame.
    let adds_1: Vec<String> = (1..=12).map(|i| format!("{i}.0")).collect();
    assert_eq!(probed("top.saws.2.acc_0.n", "saws.2.acc_0.n"), adds_1);
    let halves: Vec<String> =
        (1..=12).map(|i| if i % 2 == 0 { format!("{}.0", i / 2) } else { format!("{}.5", i / 2) }).collect();
    assert_eq!(probed("top.saws.1", "saws.1"), halves);
    assert_eq!(probed("top.d.b", "d.b"), repeat("4.0", 12));
    assert_eq!(probed("top.t.1", "t.1"), repeat("1", 12));
    assert_eq!(probed("main.top.z.acc_0.n", "z.acc_0.n"), halves);
}

const MULTI: &str = "\
flow next() -> F32 at sample {
  let y = prev~(^y) + 1.0
  y
}
flow fold(x: F32 at (sample * 2)) -> F32 at sample {
  x[0] * 100.0 + x[1]
}
flow multi() -> F32 at sample {
  let u = next~().up~(2)
  let d = fold~(u)
  let s = next~().down~(4)
  d + (s at sample)
}
";

/// A `sample * 2` value has 2 values a frame, in order, in CSV and in a WAV at twice the rate; an input of the converting
/// flow is named as it is; a `sample / 4` value has one line a frame, the value of its last tick.
#[test]
fn multirate_values_have_one_line_a_tick_of_the_frame() {
    let d = single("probe_multi", MULTI);
    let want: Vec<String> = (1..=24).map(|i| format!("{i}.0")).collect();
    assert_eq!(csv(&d, "multi.u", "u", &["--seconds", SHORT]), want);
    ok(&probe(&d, "multi.d.x", &["--seconds", SHORT, "-o", "out.wav"]));
    let samples: Vec<f32> = (1..=24).map(|i| i as f32).collect();
    assert_eq!(read_wav(&d, "out.wav"), (96000, samples));
    let mut slow = repeat("1.0", 4);
    slow.extend(repeat("2.0", 4));
    slow.extend(repeat("3.0", 4));
    assert_eq!(csv(&d, "multi.s", "s", &["--seconds", SHORT]), slow);
}

const WAVES: &str = "\
flow pass(x: F32 at sample) -> F32 at sample {
  let y = x * 2.0
  y
}
flow pair(x: [F32; 2] at sample) -> F32 at sample {
  x[0] + x[1]
}
flow rate(x: F32 at sample) -> F32 at sample {
  let y = x + sample_rate()
  y
}
";

/// A WAV source is the samples of the file in order, and starts again when it ends.
#[test]
fn a_wav_source_gives_its_samples() {
    let d = single("probe_wav_in", WAVES);
    write_wav(&d, "in.wav", 1, 48000, &[1.0, 0.5, -0.5, 0.25]);
    let rows = csv(&d, "pass.y", "y", &["--in", "x=in.wav", "--seconds", SHORT]);
    assert_eq!(rows.len(), 12);
    assert_eq!(rows[..4], strs(&["2.0", "1.0", "-1.0", "0.5"])[..]);
    assert_eq!(rows[4..], [&rows[..4], &rows[..4]].concat()[..], "the file starts again");
}

/// A WAV of 2 channels goes into an input of `[F32; 2]`, channel i to the element i.
#[test]
fn a_stereo_wav_goes_into_an_array_input() {
    let d = single("probe_stereo", WAVES);
    write_wav(&d, "in.wav", 2, 48000, &[1.0, 10.0, 2.0, 20.0, 3.0, 30.0, 4.0, 40.0]);
    let rows = csv(&d, "pair.x.1", "x.1", &["--in", "x=in.wav", "--seconds", SHORT]);
    assert_eq!(rows[..4], strs(&["10.0", "20.0", "30.0", "40.0"])[..]);
}

/// The channels of a WAV source that do not match the input are a mistake of the use, in both directions.
#[test]
fn a_wav_of_another_count_of_channels_is_a_mistake_of_the_use() {
    let d = single("probe_channels", WAVES);
    write_wav(&d, "one.wav", 1, 48000, &[1.0; 4]);
    write_wav(&d, "two.wav", 2, 48000, &[1.0; 8]);
    ok(&probe(&d, "pass.y", &["--in", "x=one.wav", "--seconds", SHORT]));
    for (signal, source) in [("pass.y", "x=two.wav"), ("pair.x.0", "x=one.wav")] {
        let out = probe(&d, signal, &["--in", source, "--seconds", SHORT]);
        assert_eq!(out.code, 2, "{signal} {source}: {}", out.stderr);
        assert!(!out.stderr.trim().is_empty());
    }
}

/// With a WAV source the run is at the rate of the file: `sample_rate()` is 8000, `0.0015` seconds are 12 frames and the WAV
/// written has that rate.
#[test]
fn a_wav_source_sets_the_rate_of_the_run() {
    let d = single("probe_rate", WAVES);
    write_wav(&d, "in.wav", 1, 8000, &[0.0; 12]);
    ok(&probe(&d, "rate.y", &["--in", "x=in.wav", "--seconds", "0.0015", "-o", "out.wav"]));
    assert_eq!(read_wav(&d, "out.wav"), (8000, vec![8000.0; 12]));
}

const ECHO: &str = "\
flow echo(zz_in: F32 at sample) -> F32 at sample {
  let zz_mid = zz_in * 0.5
  let zz_top = zz_mid + 1.0
  zz_top
}
";

/// A name that is no signal, and a flow with no path: a mistake of the use that lists the signals of the flow.
#[test]
fn a_name_that_is_no_signal_lists_the_signals_of_the_flow() {
    let d = single("probe_nosignal", ECHO);
    for signal in ["echo.nothing", "echo"] {
        let out = probe(&d, signal, &["--seconds", SHORT]);
        assert_eq!(out.code, 2, "{signal}: {}", out.stderr);
        for name in ["zz_in", "zz_mid", "zz_top"] {
            assert!(out.stderr.contains(name), "{signal}: {name} is listed: {}", out.stderr);
        }
    }
}

/// Unknown flow, unknown input of `--set`, unknown source, a WAV that is not there.
#[test]
fn an_unknown_flow_input_source_or_file_is_a_mistake_of_the_use() {
    let d = single("probe_unknown", ECHO);
    for (signal, args, named) in [
        ("nothing.zz_in", vec![], "nothing"),
        ("echo.zz_top", vec!["--set", "zz_no=1.0"], "zz_no"),
        ("echo.zz_top", vec!["--in", "zz_in=squarewave"], "squarewave"),
        ("echo.zz_top", vec!["--in", "zz_in=no_such.wav"], "no_such.wav"),
    ] {
        let out = probe(&d, signal, &[&args[..], &["--seconds", SHORT]].concat());
        assert_eq!(out.code, 2, "{signal} {args:?}: {}", out.stderr);
        assert!(out.stderr.contains(named), "{signal} {args:?}: {named} is shown: {}", out.stderr);
    }
}

const NEED: &str = "\
flow need(x: F32 at sample, alpha_q: F32 at param, beta_q: F32 at init) -> F32 at sample {
  let y = x + alpha_q + beta_q
  y
}
";

/// A `param` with no `@param` and an `init` with no `--set` are asked for by name.
#[test]
fn values_that_nothing_gives_are_asked_for_by_name() {
    let d = single("probe_need", NEED);
    let out = probe(&d, "need.y", &["--seconds", SHORT]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    assert!(out.stderr.contains("alpha_q") && out.stderr.contains("beta_q"), "{}", out.stderr);
}

#[test]
fn a_char_init_input_cannot_be_set_even_when_omitted() {
    let d = single("probe_char_init", "flow f(c: Char at init, x: F32 at sample) -> F32 at sample { x }");
    for args in [&["--set", "c=a"][..], &[]] {
        let out = probe(&d, "f.x", args);
        assert_eq!(out.code, 2, "{}", out.stderr);
        for word in ["--set", "cannot", "Char", "`c`", "this version"] {
            assert!(out.stderr.contains(word), "{}", out.stderr);
        }
    }
}

#[test]
fn a_set_name_shared_by_an_init_input_and_a_knob_names_both() {
    let d = single(
        "probe_shared_id",
        r#"
flow f(g: F32 at init, @param(min: 0.0, max: 1.0, default: 0.5, id: "g") a: F32 at param) -> F32 at sample {
  let y = g + a
  y
}
"#,
    );
    let out = probe(&d, "f.y", &["--set", "g=0.25"]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    for word in ["ambiguous --set", "input `g`", "id", "input `a`"] {
        assert!(out.stderr.contains(word), "{}", out.stderr);
    }
}

const TWICE: &str = "\
flow twice(
  @param(min: 0.0, max: 1.0, default: 0.5, id: \"knob_q\")
  alpha_q: F32 at param,
  knob_q: F32 at param,
) -> F32 at sample {
  let y = alpha_q + knob_q
  y
}
flow plain() -> F32 at sample {
  let y = 1.0
  y
}
";

/// A `--set` name that is the `id` of one knob and the name of another input is a mistake of the use.
#[test]
fn a_set_name_that_is_two_inputs_is_a_mistake_of_the_use() {
    let d = single("probe_twice_init", &TWICE.replace("knob_q: F32 at param", "knob_q: F32 at init"));
    ok(&probe(&d, "plain.y", &["--seconds", SHORT]));
    let out = probe(&d, "twice.y", &["--set", "knob_q=0.25", "--seconds", SHORT]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    assert!(out.stderr.contains("knob_q"), "{}", out.stderr);
}

/// Both param inputs count as knobs in the named flow, even before resolving `--set`.
#[test]
fn a_duplicate_id_in_the_named_flow_precedes_set() {
    let d = single("probe_twice", TWICE);
    ok(&probe(&d, "plain.y", &["--seconds", SHORT]));
    let out = probe(&d, "twice.y", &["--set", "knob_q=0.25", "--seconds", SHORT]);
    assert_eq!(out.code, 1, "{}", out.stderr);
    assert!(out.stdout.contains("error[E0809]") && out.stdout.contains("knob_q"), "{}", out.stdout);
}

const AGG: &str = "\
pub struct Stereo {
  l: F32,
  r: F32,
}

pub enum Mode {
  On,
  Off,
}

flow agg(x: F32 at sample) -> F32 at sample {
  let st = Stereo { l: x, r: x }
  let arr = [x, x]
  let hit = x > 0.0
  let num: I32 = if hit { 1 } else { 2 }
  let letter: Char = if hit { 'a' } else { 'b' }
  let mode = if hit { Mode.On } else { Mode.Off }
  let w = match mode {
    Mode.On => 1.0,
    Mode.Off => 0.0,
  }
  if letter == 'a' && num == 1 { st.l + st.r + arr[1] } else { w }
}
";

/// A struct or an array named as a whole lists its leaves; an enum and a `Char` cannot be named in this version.
#[test]
fn an_aggregate_an_enum_and_a_char_are_mistakes_of_the_use() {
    let d = single("probe_agg", AGG);
    for (signal, leaves) in [
        ("agg.st", &["st.l", "st.r"][..]),
        ("agg.arr", &["arr.0", "arr.1"][..]),
        ("agg.mode", &[][..]),
        ("agg.letter", &[][..]),
    ] {
        let out = probe(&d, signal, &["--seconds", SHORT]);
        assert_eq!(out.code, 2, "{signal}: {}", out.stderr);
        assert!(!out.stderr.trim().is_empty(), "{signal}");
        for leaf in leaves {
            assert!(out.stderr.contains(leaf), "{signal}: {leaf} is listed: {}", out.stderr);
        }
    }
}

/// A WAV holds floats only: a `Bool` and an integer are a mistake of the use.
#[test]
fn a_bool_or_an_integer_into_a_wav_is_a_mistake_of_the_use() {
    let d = single("probe_wav_type", AGG);
    ok(&probe(&d, "agg.x", &["--seconds", SHORT, "-o", "out.wav"]));
    for signal in ["agg.hit", "agg.num"] {
        let out = probe(&d, signal, &["--seconds", SHORT, "-o", "out.wav"]);
        assert_eq!(out.code, 2, "{signal}: {}", out.stderr);
        assert!(!out.stderr.trim().is_empty(), "{signal}");
    }
}

/// Two flows of one name: the paths of both are listed; a path to the file of one module picks it, and a path of a flow that
/// is not of the file passed is a mistake of the use (§18.2).
#[test]
fn a_flow_name_of_two_modules_lists_both() {
    let d = Dir::pkg("probe_dup");
    let flow = "flow dup() -> F32 at sample {\n  let y = 1.0\n  y\n}\n";
    d.write("a.onsa", flow);
    d.write("b.onsa", flow);
    let out = run(d.root(), &["probe", "dup.y", "--seconds", SHORT]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    assert!(out.stderr.contains("a.dup") && out.stderr.contains("b.dup"), "{}", out.stderr);
    let out = run(d.root(), &["probe", "b.dup.y", "--seconds", SHORT, "a.onsa"]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    ok(&run(d.root(), &["probe", "dup.y", "--seconds", SHORT, "a.onsa"]));
}

/// `voice.f1.gain_sig` reads as the signal `gain_sig` of the flow `voice.f1` and as the signal `f1.gain_sig` of the flow `voice`:
/// a mistake of the use that lists them. With the module of the flow written it reads one way.
#[test]
fn a_dotted_name_with_two_readings_is_a_mistake_of_the_use() {
    let d = Dir::pkg("probe_two");
    d.write("voice.onsa", "flow f1() -> F32 at sample {\n  let gain_sig = 1.0\n  gain_sig\n}\n");
    d.write(
        "main.onsa",
        "flow part() -> F32 at sample {\n  let gain_sig = 2.0\n  gain_sig\n}\nflow voice() -> F32 at sample {\n  let f1 = part~()\n  f1\n}\n",
    );
    let out = run(d.root(), &["probe", "voice.f1.gain_sig", "--seconds", SHORT]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    assert!(out.stderr.contains("f1.gain_sig") && out.stderr.contains("voice.f1"), "{}", out.stderr);
    ok(&run(d.root(), &["probe", "main.voice.f1.gain_sig", "--seconds", SHORT, "-o", "out.csv"]));
    assert_eq!(values_of(&d, "f1.gain_sig"), repeat("2.0", 12));
}

/// A diagnostic of the source stops the run with 1, one in another flow too; it is on the standard output.
#[test]
fn a_diagnostic_of_the_source_ends_with_1() {
    let src =
        "flow good() -> F32 at sample {\n  let y = 1.0\n  y\n}\nflow bad() -> F32 at sample {\n  zz_undefined\n}\n";
    let d = single("probe_diag", src);
    let out = probe(&d, "good.y", &["--seconds", SHORT]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("error[E0302]"), "{}{}", out.stdout, out.stderr);
}

const BOUNDARY: &str = "\
pub struct Coefs {
  g: F32,
}

flow shaped(@param(default: Coefs { g: 0.5 }) c: Coefs at param) -> F32 at sample {
  let y = c.g
  y
}

flow fold(x: F32 at (sample * 2)) -> F32 at sample {
  x[0] + x[1]
}
";

/// The check of the boundary that `check` does not give without `@export`: a converting flow as the outermost one (E0810).
/// Exit code 1. A struct of knobs at `param` runs with its default (M11-05 U4b-1; §11.7, §18.2, S-1509, S-1515).
#[test]
fn a_boundary_that_cannot_be_run_ends_with_1() {
    let d = single("probe_boundary", BOUNDARY);
    let out = probe(&d, "fold.x", &["--seconds", SHORT]);
    assert_eq!(out.code, 1, "fold.x: {}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("error[E0810]"), "fold.x: {}{}", out.stdout, out.stderr);
    assert!(!out.stdout.contains("svf~("), "{}", out.stdout);
    let out = probe(&d, "shaped.y", &["--seconds", SHORT]);
    assert_eq!(out.code, 0, "shaped.y: {}{}", out.stdout, out.stderr);
}

const BOOM: &str = "\
flow boom() -> F32 at sample {
  let n = prev~(^n) + 1.0
  let y = if n > 3.0 { panic(\"zz_boom_probe\") } else { n }
  y
}
flow early(q: I32 at init) -> F32 at sample {
  let k = 10 / q
  let y = if k > 0 { 1.0 } else { 0.0 }
  y
}
";

/// A panic in the run shows its message and place and ends with 1; a panic in the `init` too.
#[test]
fn a_panic_ends_with_1_and_shows_its_place() {
    let d = single("probe_panic", BOOM);
    let out = probe(&d, "boom.n", &["--seconds", SHORT]);
    let text = format!("{}{}", out.stdout, out.stderr);
    assert_eq!(out.code, 1, "{text}");
    assert!(text.contains("zz_boom_probe") && text.contains("m.onsa"), "{text}");
    let out = probe(&d, "early.y", &["--set", "q=0", "--seconds", SHORT]);
    let text = format!("{}{}", out.stdout, out.stderr);
    assert_eq!(out.code, 1, "{text}");
    assert!(text.contains("m.onsa"), "{text}");
}

/// No C compiler on `PATH`: the command cannot work (2), as `onsa build`.
#[test]
#[cfg(unix)]
fn without_a_c_compiler_the_command_cannot_work() {
    let d = single("probe_nocc", ECHO);
    let empty = Dir::bare("probe_nocc_path");
    ok(&probe(&d, "echo.zz_top", &["--seconds", SHORT]));
    let out = Command::new(ONSA)
        .args(["probe", "echo.zz_top", "--seconds", SHORT, "m.onsa"])
        .current_dir(d.root())
        .env("PATH", empty.root())
        .env_remove("CC")
        .output()
        .expect("run onsa");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stderr}");
    assert!(!stderr.trim().is_empty());
}

#[test]
fn system_macros_leave_the_input_names_alone() {
    let d = single(
        "probe_macros",
        "flow f(sa_handler: F32 at param, sa_sigaction: F32 at sample, sv_onstack: F32 at sample,
                w_termsig: F32 at sample, w_retcode: F32 at sample) -> F32 at sample {
  let y = sa_handler + sa_sigaction + sv_onstack + w_termsig + w_retcode
  y
}
",
    );
    let args = ["--seconds", SHORT, "--set", "sa_handler=1", "--in", "sv_onstack=2"];
    assert_eq!(csv(&d, "f.y", "y", &args), repeat("3.0", 12));
}

#[test]
fn extensible_wav_uses_the_whole_subformat_guid() {
    let d = single("probe_ext", WAVES);
    let args = ["--in", "x=in.wav", "--seconds", SHORT];
    for (tag, bits, data) in [
        (1u16, 16u16, vec![0, 128, 0, 64]),
        (1, 24, vec![0, 0, 128, 0, 0, 64]),
        (3, 32, vec![0, 0, 128, 191, 0, 0, 0, 63]),
    ] {
        let size = data.len() as u32;
        let mut b = b"RIFF".to_vec();
        b.extend((60 + size).to_le_bytes());
        b.extend(b"WAVEfmt \x28\0\0\0\xfe\xff\x01\0");
        b.extend(48000u32.to_le_bytes());
        b.extend((48000 * u32::from(bits / 8)).to_le_bytes());
        b.extend((bits / 8).to_le_bytes());
        b.extend(bits.to_le_bytes());
        b.extend(22u16.to_le_bytes());
        b.extend(bits.to_le_bytes());
        b.extend(4u32.to_le_bytes());
        b.extend(tag.to_le_bytes());
        b.extend([0, 0, 0, 0, 16, 0, 128, 0, 0, 170, 0, 56, 155, 113]);
        b.extend(b"data");
        b.extend(size.to_le_bytes());
        b.extend(data);
        let path = d.root().join("in.wav");
        std::fs::write(&path, &b).unwrap();
        assert_eq!(csv(&d, "pass.x", "x", &args), ["-1.0", "0.5"].repeat(6));
        b[59] ^= 1;
        std::fs::write(&path, b).unwrap();
        assert_eq!(probe(&d, "pass.x", &args).code, 2);
    }
}

#[test]
fn integers_have_a_spectrum_but_bools_do_not() {
    let d = single("probe_spectrum", INTS);
    let args = ["--set", "s0=0", "--set", "step_q=3", "--set", "open_q=true", "--seconds", SHORT];
    for (signal, expected) in [("count.out", true), ("count.open_q", false)] {
        let out = probe(&d, signal, &args);
        ok(&out);
        assert_eq!(out.stdout.contains("spectrum"), expected, "{}", out.stdout);
    }
}

#[test]
fn decimal_seconds_are_floored_after_multiplication_by_the_rate() {
    let d = single("probe_decimal", CLOCK);
    for (seconds, frames) in [("0.009", 432), ("0.00899999999999999999", 431), ("9e-3", 432)] {
        assert_eq!(csv(&d, "ticks.n", "n", &["--seconds", seconds]).len(), frames, "{seconds}");
    }
    assert_eq!(probe(&d, "ticks.n", &["--seconds", "0.00002"]).code, 2);
}

#[test]
fn a_missing_signal_lists_both_readings_of_the_flow() {
    let d = Dir::pkg("probe_misses");
    d.write("a.onsa", "flow b(x: F32 at sample) -> F32 at sample {\n  let second = x * 2.0\n  second\n}\n");
    d.write("z.onsa", "flow a(x: F32 at sample) -> F32 at sample {\n  let first = x\n  first\n}\n");
    let out = run(d.root(), &["probe", "a.b.zz"]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    assert!(out.stderr.contains("first") && out.stderr.contains("second"), "{}", out.stderr);
    ok(&run(d.root(), &["probe", "a.b.second", "--seconds", SHORT]));
}

/// Large aggregate signals (`[F32; 48000]`, a struct that holds one, the same in a part) beside small ones.
const LARGE: &str = "\
pub struct Zline {
  buf: [F32; 48000],
  w: U32,
}

flow zchild(v: F32 at sample) -> F32 at sample {
  let zz_inner: [F32; 48000] = [v; 48000]
  let zz_held = prev~(zz_inner)
  zz_held[3]
}

flow big(x: F32 at sample) -> F32 at sample {
  let zz_fill: [F32; 48000] = [x; 48000]
  let zz_buf = prev~(zz_fill)
  let zz_line = Zline { buf: zz_fill, w: 7 }
  let zz_small = [x, x * 2.0, x * 3.0, x * 4.0]
  let c = zchild~(x)
  let y = zz_buf[5] + x + c + zz_line.buf[1] + zz_small[3]
  y
}
";

/// S-1540, tools §6: a large aggregate signal, its fields and its elements too, is a mistake of the use that names it and
/// does not list its values. The words are not promised, so only the code, the name and that nothing is listed are read.
#[test]
fn a_large_aggregate_signal_and_its_insides_are_mistakes_of_the_use() {
    let d = single("probe_large", LARGE);
    for (signal, name) in [
        ("big.zz_buf", "zz_buf"),
        ("big.zz_buf.5", "zz_buf"),
        ("big.zz_fill", "zz_fill"),
        ("big.zz_line", "zz_line"),
        ("big.zz_line.w", "zz_line"),
        ("big.zz_line.buf.5", "zz_line"),
        ("big.c.zz_held", "zz_held"),
        ("big.c.zz_held.5", "zz_held"),
    ] {
        let out = probe(&d, signal, &["--seconds", SHORT]);
        let head: String = out.stderr.chars().take(400).collect();
        assert_eq!(out.code, 2, "{signal}: {head}");
        assert!(out.stderr.contains(name), "{signal}: the name is shown: {head}");
        assert!(out.stderr.len() < 4096, "{signal}: the values are not listed ({} bytes): {head}", out.stderr.len());
    }
}

/// S-1540: the small signals beside large ones are read as before. `zz_buf` and `c` are 0.0 at the first frame and then
/// 0.5, so `y` is 0.0 + 0.5 + 0.0 + 0.5 + 2.0 and then 0.5 + 0.5 + 0.5 + 0.5 + 2.0.
#[test]
fn small_signals_beside_large_ones_keep_their_values() {
    let d = single("probe_large_small", LARGE);
    let args = ["--in", "x=0.5", "--seconds", SHORT];
    let mut y = strs(&["3.0"]);
    y.extend(repeat("4.0", 11));
    assert_eq!(csv(&d, "big.y", "y", &args), y);
    assert_eq!(csv(&d, "big.zz_small.2", "zz_small.2", &args), repeat("1.5", 12));
}

/// S-1540: a path through a large signal is that signal's, even when a part has the same path (its `w` here); a name with
/// two readings, one in a large signal, is ambiguous; a misspelt name inside a part lists the signals.
#[test]
fn a_large_signal_wins_its_paths_and_a_misspelt_name_lists_the_signals() {
    let big = "struct Big {\n  buf: [F32; 48000],\n  w: F32,\n}\n";
    let d = single(
        "probe_large_part",
        &format!(
            "{big}flow child(x: F32 at sample) -> Big at sample {{\n  let w = x * 10.0\n  let gain = x\n  Big {{ buf: [w; 48000], w: gain }}\n}}\nflow f(x: F32 at sample) -> F32 at sample {{\n  let c = child~(x)\n  c.w\n}}\n"
        ),
    );
    let out = probe(&d, "f.c.w", &["--seconds", SHORT]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    assert!(out.stderr.contains("large"), "{}", out.stderr);
    let out = probe(&d, "f.c.gian", &["--seconds", SHORT]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    assert!(out.stderr.contains("c.gain") && !out.stderr.contains("large"), "{}", out.stderr);
    let d = Dir::pkg("probe_large_two");
    d.write("a.onsa", &format!("{big}flow b(x: F32 at sample) -> F32 at sample {{\n  let second = Big {{ buf: [x; 48000], w: x }}\n  second.w\n}}\n"));
    d.write("z.onsa", "struct T { w: F32 }\nflow k(x: F32 at sample) -> F32 at sample {\n  let second = T { w: x }\n  second.w\n}\nflow a(x: F32 at sample) -> F32 at sample {\n  let b = k~(x)\n  b\n}\n");
    let out = run(d.root(), &["probe", "a.b.second.w", "--seconds", SHORT]);
    assert_eq!(out.code, 2, "{}", out.stderr);
    assert!(out.stderr.contains("ambiguous") && out.stderr.contains("a.b /"), "{}", out.stderr);
}

/// §11.6. The three paths of flow_inner_let_names, with just their Ba
/// dependencies (no independent hoists or block in a delay argument).
#[test]
fn inner_let_part_signals() {
    let d = single(
        "probe_inner_parts",
        "pub flow lp(x: F32 at sample) -> F32 at sample {
  let y: F32 = 0.5 * x + 0.5 * prev~(^y)
  y
}
pub flow depth(x: F32 at sample) -> F32 at sample {
  let z = {
    let a = {
      let b = prev~(x)
      b
    }
    a
  }
  z
}
pub flow same_names(x: F32 at sample) -> F32 at sample {
  let v = ({
    let d = x * 2.0
    d
  }) + ({
    let d = lp~(x)
    d
  })
  v
}
pub flow replicas(x: F32 at sample) -> F32 at sample {
  let saws = par i in 0 ..< 2 {
    let p = lp~(x * F32.from(i + 1))
    p
  }
  saws[0] + saws[1]
}",
    );
    for (signal, want) in [
        ("m.depth.z.a.b", &["0.0", "1.0", "0.0", "0.0"][..]),
        ("m.same_names.v.d#2", &["0.5", "0.25", "0.125"]),
        ("m.replicas.saws.1.p", &["1.0", "0.5", "0.25"]),
    ] {
        let got = csv(&d, signal, signal, &["--in", "x=impulse", "--seconds", SHORT]);
        assert_eq!(&got[..want.len()], want, "{signal}");
    }
}

#[test]
fn inner_let_constant_probe_selects_the_replica() {
    let d = single(
        "probe_inner_const",
        "pub flow f(x: F32 at sample) -> F32 at sample {
  let ys = par i in 0 ..< 2 {
    let c = F32.from(i)
    x * c
  }
  ys[0] + ys[1]
}",
    );
    let args = ["--in", "x=impulse", "--seconds", SHORT];
    let mut impulse = repeat("0.0", 12);
    impulse[0] = "1.0".into();
    assert_eq!(csv(&d, "m.f.x", "x", &args), impulse);
    assert_eq!(csv(&d, "m.f.ys.par_0.0.c", "ys.par_0.0.c", &args), repeat("0.0", 12));
    assert_eq!(csv(&d, "m.f.ys.par_0.1.c", "ys.par_0.1.c", &args), repeat("1.0", 12));
}

/// A shared hoist runs once (§11.3), but its inner binding has a path in every replica (§11.6, R-714).
#[test]
fn inner_let_probes_in_shared_and_indexed_hoists() {
    let src = "pub flow f(x: I32 at sample, k: I32 at init, p: I32 at param) -> I32 at sample {
  let ys = par i in 0 ..< 2 {
    SAMPLE + (({ let a = k + 1
            a }) * 3) +
        (({ let b = p + 1
            b }) * 3) +
        (({ let c = k + (if i == 0 { 1 } else { 2 })
            c }) * 3) +
        (({ let d = p + (if i == 0 { 1 } else { 2 })
            d }) * 3)
  }
  ys[0] + ys[1]
}";
    let args = ["--set", "k=2", "--set", "p=5", "--in", "x=1", "--seconds", SHORT];
    for (sample, prefix) in [("x", "f.ys.par_0"), ("prev~(x)", "f.ys")] {
        let d = single("probe_inner_hoists", &src.replace("SAMPLE", sample));
        for (name, values) in [("a", ["3", "3"]), ("b", ["6", "6"]), ("c", ["3", "4"]), ("d", ["6", "7"])] {
            for (i, want) in values.into_iter().enumerate() {
                let path = format!("{prefix}.{i}.{name}");
                assert_eq!(csv(&d, &path, &path, &args), repeat(want, 12), "{path}");
            }
        }
    }
}
