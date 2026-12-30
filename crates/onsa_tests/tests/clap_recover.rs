//! CLAP recovery, fade-in, logging, failed activation and `@host` (M10-03 U2/t and U3/t, spec 14.3, 14.2, 11.7, 9.2).
//! The host runs tests/pipeline/clap_recover. Expected samples come from the reference
//! flows in the interpreter and the F32 operations of fx.onsa.

use onsa_interp::{Interp, Value, new_slot};
use onsa_tests::clap::{events::In, *};

// ---------------------------------------------------------------------------------------------
// Commands, events and answers
// ---------------------------------------------------------------------------------------------

const RATE: f64 = 48000.0;

/// The flags of `clap_event_transport`.
const HAS_TEMPO: u32 = 1 << 0;
const HAS_BEATS: u32 = 1 << 1;
const HAS_TIME_SIG: u32 = 1 << 3;
const PLAYING: u32 = 1 << 4;
const ALL_INFO: u32 = HAS_TEMPO | HAS_BEATS | HAS_TIME_SIG;

/// A `clap_event_transport`: the beats are CLAP's fixed point with 31 bits of fraction.
#[derive(Clone, Copy)]
struct Tr {
    flags: u32,
    beats: i64,
    tempo: f64,
    bar: i64,
    num: u16,
    den: u16,
}

fn fixed(beat: f64) -> i64 {
    (beat * (1u64 << 31) as f64) as i64
}

impl Tr {
    fn new(flags: u32, beat: f64, tempo: f64, bar: f64, num: u16, den: u16) -> Tr {
        Tr { flags, beats: fixed(beat), tempo, bar: fixed(bar), num, den }
    }
    fn words(&self) -> String {
        format!("{} {} {:016x} {} {} {}", self.flags, self.beats, self.tempo.to_bits(), self.bar, self.num, self.den)
    }
}

fn on(at: usize, key: i32) -> In {
    events::on(at, 0, key, 100.0 / 127.0)
}

fn off(at: usize, key: i32) -> In {
    events::off(at, 0, key, 0.0)
}

fn choke_all(at: usize) -> In {
    events::choke(at, -1, -1, 0.0)
}

trait RecoverCommands {
    fn xtransports(self, calls: &[Option<Tr>]) -> Script;
    fn logs(self) -> Script;
    fn onmain(self) -> Script;
}

impl RecoverCommands for Script {
    fn xtransports(self, calls: &[Option<Tr>]) -> Script {
        let mut line = format!("xtransports {}", calls.len());
        for c in calls {
            line += &match c {
                Some(t) => format!(" {}", t.words()),
                None => " -".to_string(),
            };
        }
        self.cmd(&line)
    }
    fn logs(self) -> Script {
        self.cmd("logs")
    }
    fn onmain(self) -> Script {
        self.cmd("onmain")
    }
}

/// `create` of a plugin of tests/pipeline/clap_recover.
fn made(flow: &str) -> Script {
    Script::new().create(&format!("cr.{flow}"))
}

fn run(script: Script) -> Reply {
    let r = recover_bundle().run(&script.destroy());
    assert!(r.all("null").is_empty() && r.all("init-false").is_empty(), "create_plugin or init failed");
    r
}

/// `run`, and every `activate` gave true.
fn run_active(script: Script) -> Reply {
    let r = run(script);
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

/// The output channels of several `process` commands one after the other.
fn joined(runs: &[Processed]) -> Processed {
    let mut outs = runs[0].outs.clone();
    for r in &runs[1..] {
        for (o, more) in outs.iter_mut().zip(&r.outs) {
            o.extend_from_slice(more);
        }
    }
    Processed { statuses: Vec::new(), aliased: Vec::new(), outs }
}

/// `process` with calls of `chunks` frames; the host takes at most 64 of them in one command.
fn process_in(mut s: Script, chunks: &[usize], channels: &[Vec<f32>]) -> Script {
    let mut at = 0;
    for part in chunks.chunks(64) {
        let n: usize = part.iter().sum();
        let rows: Vec<Vec<f32>> = channels.iter().map(|c| c[at..at + n].to_vec()).collect();
        s = s.process(Mode::Separate, part, &rows);
        at += n;
    }
    s
}

/// An output event: its frame (from the first call since the last `outevents`) and its three bytes.
type Out = (usize, [u8; 3]);

/// The answer of `outevents` for calls of `chunks` frames.
fn outs(s: &Section, chunks: &[usize]) -> Vec<Out> {
    let head: Vec<&str> = s.0[0].split(' ').collect();
    let n: usize = head[1].parse().unwrap();
    let mut starts = vec![0usize];
    for c in chunks {
        starts.push(starts.last().unwrap() + c);
    }
    let list: Vec<Out> = s.0[1..]
        .iter()
        .map(|line| {
            let w: Vec<&str> = line.split(' ').collect();
            let num = |k: usize| -> usize { w[k].parse().unwrap() };
            let (call, time) = (num(1), num(2));
            assert_eq!((num(3), num(4), num(6)), (0, 10, 0), "{line}: the core space, CLAP_EVENT_MIDI, port 0");
            assert!(time < chunks[call], "{line}: the time is inside the call");
            let byte = |k: usize| u8::from_str_radix(&w[7][2 * k..2 * k + 2], 16).unwrap();
            (starts[call] + time, [byte(0), byte(1), byte(2)])
        })
        .collect();
    assert_eq!(list.len(), n);
    list
}

/// The answer of `logs`: the messages and the number of `request_callback` since the last `logs`.
fn logged(s: &Section) -> (Vec<String>, u32) {
    let head: Vec<&str> = s.0[0].split(' ').collect();
    let messages: Vec<String> = s.0[1..]
        .iter()
        .map(|line| {
            let hex = line.split(' ').nth(2).unwrap();
            let bytes: Vec<u8> = if hex == "-" {
                Vec::new()
            } else {
                (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect()
            };
            String::from_utf8(bytes).expect("a message in UTF-8")
        })
        .collect();
    assert_eq!(messages.len(), head[1].parse::<usize>().unwrap());
    (messages, head[3].parse().unwrap())
}

// ---------------------------------------------------------------------------------------------
// The reference: flows in the interpreter
// ---------------------------------------------------------------------------------------------

/// The flows of fx.onsa with their sample inputs multiplied by `line~(1.0, 0.002)` (spec 14.3, std.dsp): what the wrapper feeds
/// them after an initialization. A flow of one output channel each; `fade_gain` is the factor itself.
const REFS: &str = r#"
pub flow fade_gain() -> F32 at sample { line~(1.0, 0.002) }
pub flow ref_mono(x: F32 at sample) -> F32 at sample { mono~(x * line~(1.0, 0.002)) }
pub flow ref_reverb(x: F32 at sample) -> F32 at sample { reverb~(x * line~(1.0, 0.002)) }
pub flow ref_stereo_l(l: F32 at sample, r: F32 at sample) -> F32 at sample {
  let g = line~(1.0, 0.002)
  let o = stereo~([l * g, r * g])
  o[0]
}
pub flow ref_stereo_r(l: F32 at sample, r: F32 at sample) -> F32 at sample {
  let g = line~(1.0, 0.002)
  let o = stereo~([l * g, r * g])
  o[1]
}
pub flow ref_two_a(a: F32 at sample, b: F32 at sample) -> F32 at sample {
  let g = line~(1.0, 0.002)
  let o = two~(a * g, b * g)
  o.a
}
pub flow ref_two_b(a: F32 at sample, b: F32 at sample) -> F32 at sample {
  let g = line~(1.0, 0.002)
  let o = two~(a * g, b * g)
  o.b
}
"#;

/// A flow of the reference to run from its first tick: its name, the sample rate, the rows of its sample inputs and the ticks.
struct Ref<'a> {
    flow: &'static str,
    rate: f32,
    inputs: Vec<&'a [f32]>,
    frames: usize,
}

/// The output of each of `wanted`, one sample for each tick, from a new state.
fn reference(wanted: &[Ref]) -> Vec<Vec<f32>> {
    let fx =
        std::fs::read_to_string(onsa_tests::case::repo_root().join("tests/pipeline/clap_recover/fx.onsa")).unwrap();
    let source = format!("use std.dsp.line\n{fx}{REFS}");
    onsa_diag::stack::run(|| {
        let input = onsa_driver::PackageInput::single_file("t.onsa", &source);
        let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
        let analyzed =
            onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
        let module = onsa_driver::lower_evaluated(&analyzed, onsa_driver::Purpose::Test)
            .unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        let it = Interp::new(&module);
        wanted
            .iter()
            .map(|w| {
                let init = it.fn_by_name(&format!("t.{}.init", w.flow)).unwrap();
                let tick = it.fn_by_name(&format!("t.{}.__tick", w.flow)).unwrap();
                let state = new_slot(it.call(init, vec![Value::F32(w.rate)]).unwrap());
                (0..w.frames)
                    .map(|n| {
                        let args = w.inputs.iter().map(|row| Value::F32(row[n])).collect();
                        it.call_inout(tick, &state, args).unwrap().as_f32().unwrap()
                    })
                    .collect()
            })
            .collect()
    })
}

/// The factor of the first `n` frames after an initialization at `rate`, and 1 from there on: `n` is 2 ms rounded to whole samples.
fn gains(rate: f32) -> Vec<f32> {
    let n = fade_frames(rate);
    let g = reference(&[Ref { flow: "fade_gain", rate, inputs: Vec::new(), frames: n + 8 }]).remove(0);
    // A fade that does something: it starts near 0, rises, and is 1 from its n-th sample (std.dsp `line`).
    assert!(g[0] > 0.0 && g[0] < 0.02 && g[n - 2] < 1.0, "{g:?}");
    assert!(g[..n].windows(2).all(|w| w[0] < w[1]), "{g:?}");
    assert!(g[n - 1..].iter().all(|&v| v == 1.0), "{g:?}");
    g[..n].to_vec()
}

fn fade_frames(rate: f32) -> usize {
    // 2 ms: 88.2, 96 and 192 samples, rounded (std.dsp `line`).
    match rate as u32 {
        44100 => 88,
        48000 => 96,
        96000 => 192,
        r => panic!("no rate {r}"),
    }
}

/// `x` as the flow gets it when it starts at its first frame.
fn faded(x: &[f32], g: &[f32]) -> Vec<f32> {
    x.iter().enumerate().map(|(n, &x)| x * g.get(n).copied().unwrap_or(1.0)).collect()
}

// ---------------------------------------------------------------------------------------------
// U2: the fade-in, the recovery, the log, a failed init
// ---------------------------------------------------------------------------------------------

mod u2 {
    use super::*;

    /// (flow, input channels, output channels, the reference flow of each output channel). The input channels are in the order of
    /// the ports.
    const FADED: [(&str, usize, &[&str]); 4] = [
        ("mono", 1, &["ref_mono"]),
        ("reverb", 1, &["ref_reverb"]),
        ("stereo", 2, &["ref_stereo_l", "ref_stereo_r"]),
        ("two", 2, &["ref_two_a", "ref_two_b"]),
    ];

    #[test]
    fn the_first_2_ms_after_an_activation_and_a_reset_are_faded_in() {
        const RATES: [f32; 3] = [44100.0, 48000.0, 96000.0];
        const FRAMES: usize = 600;
        let inputs: Vec<Vec<Vec<f32>>> = (0..FADED.len())
            .map(|k| (0..FADED[k].1).map(|c| signal(500 + 8 * k as u32 + c as u32, FRAMES)).collect())
            .collect();
        let mut wanted = Vec::new();
        for (k, (_, _, refs)) in FADED.iter().enumerate() {
            for &rate in &RATES {
                for &flow in *refs {
                    let rows = inputs[k].iter().map(|r| r.as_slice()).collect();
                    wanted.push(Ref { flow, rate, inputs: rows, frames: FRAMES });
                }
            }
        }
        let mut want = reference(&wanted).into_iter();
        // The factor is 2 ms of line~ at each rate.
        for &rate in &RATES {
            gains(rate);
        }
        // Each flow: at each rate an activation, a call, a reset, the same call; then at 48000 one buffer for input and output.
        let mut s = Script::new();
        let in_place = ["mono", "stereo", "two"];
        for (k, (flow, ..)) in FADED.iter().enumerate() {
            s = s.create(&format!("cr.{flow}"));
            for &rate in &RATES {
                s = s.activate(f64::from(rate), MAX_FRAMES).process(Mode::Separate, &[FRAMES], &inputs[k]).reset();
                s = s.process(Mode::Separate, &[FRAMES], &inputs[k]).deactivate();
            }
            if in_place.contains(flow) {
                s = s.activate(RATE, MAX_FRAMES).process(Mode::InPlace, &[FRAMES], &inputs[k]).deactivate();
            }
        }
        let r = run_active(s);
        let mut runs = processes(&r).into_iter();
        for (flow, _, refs) in FADED {
            let mut want_of_48000 = Vec::new();
            for &rate in &RATES {
                let w: Vec<Vec<f32>> = refs.iter().map(|_| want.next().unwrap()).collect();
                for what in ["activate", "reset"] {
                    assert_outputs(&format!("{flow} {rate} after {what}"), &runs.next().unwrap(), &w, 0);
                }
                if rate == 48000.0 {
                    want_of_48000 = w;
                }
            }
            if in_place.contains(&flow) {
                let p = runs.next().unwrap();
                assert_eq!(p.aliased, [(0, 0)], "{flow}: the first input and output got one buffer (S-1469)");
                assert_outputs(&format!("{flow} in place"), &p, &want_of_48000, 0);
            }
        }
        assert!(runs.next().is_none());
    }

    #[test]
    fn the_fade_goes_on_over_calls_and_cuts_and_starts_again_at_a_reset() {
        const FRAMES: usize = 300;
        let g = gains(48000.0);
        let x = signal(520, FRAMES);
        let want_mono = reference(&[Ref { flow: "ref_mono", rate: 48000.0, inputs: vec![&x[..]], frames: FRAMES }]);
        // 1, 7 and 64 frames in a call: the fade ends inside a call of 7 and of 64.
        let calls: [Vec<usize>; 3] =
            [vec![1; FRAMES], std::iter::repeat_n(7, 42).chain([6]).collect(), vec![64, 64, 64, 64, 44]];
        let mut s = made("mono");
        for c in &calls {
            assert_eq!(c.iter().sum::<usize>(), FRAMES);
            s = process_in(s.activate(RATE, MAX_FRAMES), c, std::slice::from_ref(&x)).deactivate();
        }
        // A reset in the middle of the fade: the fade and the state start again.
        s = s.activate(RATE, MAX_FRAMES).process(Mode::Separate, &[40], &[x[..40].to_vec()]).reset();
        s = s.process(Mode::Separate, &[FRAMES], std::slice::from_ref(&x));
        let r = run_active(s);
        let runs = processes(&r);
        let mut at = 0;
        for c in &calls {
            let commands = c.len().div_ceil(64);
            assert_outputs(&format!("mono in calls of {}", c[0]), &joined(&runs[at..at + commands]), &want_mono, 0);
            at += commands;
        }
        assert_outputs("the first 40 frames", &runs[at], &[want_mono[0][..40].to_vec()], 0);
        assert_outputs("after a reset in the fade", &runs[at + 1], &want_mono, 0);
        assert_eq!(runs.len(), at + 2);

        // Changes of a value cut the call inside the fade and at its end: y = g x + 0.5 y[n-1].
        let changes = [set(10, "g", 2.0), set(50, "g", 0.5), set(95, "g", 3.0), set(96, "g", 1.5), set(150, "g", 2.5)];
        let fx = faded(&x, &g);
        let mut y = 0.0f32;
        let want_gain: Vec<f32> = (0..FRAMES)
            .map(|n| {
                let k = match n {
                    0..10 => 1.0f32,
                    10..50 => 2.0,
                    50..95 => 0.5,
                    95 => 3.0,
                    96..150 => 1.5,
                    _ => 2.5,
                };
                y = k * fx[n] + 0.5 * y;
                y
            })
            .collect();
        // Events cut it too: at most 64 frames in a call give a list of 256 events, so the note off that does not fit at frame 20
        // moves to frame 21 (S-1477). y = (1 + on) x + 0.5 y[n-1].
        let mut events = vec![on(10, 60), off(15, 60)];
        events.extend(std::iter::repeat_n(on(20, 60), 256));
        events.extend([off(20, 60), on(96, 60)]);
        let mut y = 0.0f32;
        let want_notes: Vec<f32> = (0..FRAMES)
            .map(|n| {
                let held = matches!(n, 10..15 | 20 | 96..);
                let k = if held { 2.0f32 } else { 1.0 };
                y = k * fx[n] + 0.5 * y;
                y
            })
            .collect();
        let r = run_active(made("gain").activate(RATE, MAX_FRAMES).events(&changes).process(
            Mode::Separate,
            &[FRAMES],
            std::slice::from_ref(&x),
        ));
        assert_outputs("values that change in the fade", &processes(&r)[0], &[want_gain], 0);
        let r = run_active(process_in(
            made("notes").activate(RATE, 64).input(&events),
            &[64, 64, 64, 64, 44],
            std::slice::from_ref(&x),
        ));
        assert_outputs("a full list in the fade", &processes(&r)[0], &[want_notes], 0);
    }

    #[test]
    fn a_flow_with_no_audio_input_is_not_faded_and_its_events_keep_their_frames() {
        // count: 1, 2, 3, ... from the first frame, after the reset too. count_ev: a control change with the count at every frame.
        let count: Vec<f32> = (1..=100).map(|n| n as f32).collect();
        let r = run_active(
            made("count")
                .activate(RATE, MAX_FRAMES)
                .process(Mode::Separate, &[100], &[])
                .reset()
                .process(Mode::Separate, &[100], &[])
                .create("cr.count_ev")
                .activate(RATE, 64)
                // (the calls of the list of events are counted from here)
                .outevents()
                .process(Mode::Separate, &[64, 64, 64, 8], &[])
                .outevents(),
        );
        let runs = processes(&r);
        for (k, p) in runs[..2].iter().enumerate() {
            assert_outputs(&format!("count, run {k}"), p, std::slice::from_ref(&count), 0);
        }
        let want: Vec<Out> = (0..200).map(|n| (n, [0xB0, 7, ((n + 1) % 128) as u8])).collect();
        assert_eq!(outs(r.all("outevents")[1], &[64, 64, 64, 8]), want);

        // A = 1: cuts every 4096 frames. Every interval sees the same negative beat.
        let r = run_active(
            made("count_ev")
                .activate(RATE, 9000)
                .transports(&[Some(events::playing(-0.125))])
                .cmd("process separate 1 9000")
                .outevents(),
        );
        processes(&r);
        assert!(outs(r.one("outevents"), &[9000]).is_empty());

        // Notes of a flow with no audio input are not moved by any fade.
        let notes = [on(0, 5), on(1, 5), on(50, 6), on(95, 7), off(96, 7), on(299, 8)];
        let r = run_active(
            made("keys").activate(RATE, MAX_FRAMES).input(&notes).process(Mode::Separate, &[300], &[]).outevents(),
        );
        processes(&r);
        let want: Vec<Out> = vec![
            (0, [0x90, 5, 100]),
            (1, [0x90, 5, 100]),
            (50, [0x90, 6, 100]),
            (95, [0x90, 7, 100]),
            (96, [0x80, 7, 0]),
            (299, [0x90, 8, 100]),
        ];
        assert_eq!(outs(r.one("outevents"), &[300]), want);

        // meter has an audio input: its events are at the frames of the samples, and their values are read from the faded input.
        let x = vec![1.0f32; 300];
        let g = gains(48000.0);
        let fx = faded(&x, &g);
        let want: Vec<Out> = (0..300).map(|n| (n, [0xB0, 9, (fx[n] * 127.0) as u8])).collect();
        assert!(want[0].1[2] < 2 && want[95].1[2] == 127 && want[47].1[2] < 127);
        let r = run_active(
            process_in(made("meter").activate(RATE, MAX_FRAMES), &[64, 64, 172], std::slice::from_ref(&x)).outevents(),
        );
        processes(&r);
        assert_eq!(outs(r.one("outevents"), &[64, 64, 172]), want);
    }

    /// boom_s: y = g x + 0.5 y[n-1] (plus a zero) from a new state.
    fn gain_model(x: &[f32], g: f32) -> Vec<f32> {
        let mut y = 0.0f32;
        x.iter()
            .map(|&x| {
                y = g * x + 0.0 + 0.5 * y;
                y
            })
            .collect()
    }

    fn zeros(n: usize) -> Vec<Vec<u32>> {
        vec![vec![0u32; n]]
    }

    #[test]
    fn a_panic_zeroes_its_segment_and_the_next_call_starts_fresh_with_a_fade_and_the_same_values() {
        let g = gains(48000.0);
        // The sample stage: the third call starts from the state of init with the fade, and g is the value 1.5 with the amount 0.25.
        let x = [signal(530, 200), signal(531, 200), signal(532, 200)];
        let mut bad = x[1].clone();
        bad[50] = 1000.0;
        let r = run_active(
            made("boom_s")
                .activate(RATE, MAX_FRAMES)
                .events(&[set(0, "g", 1.5), amount(0, "g", 0.25)])
                .process(Mode::Separate, &[200], std::slice::from_ref(&x[0]))
                .process(Mode::Separate, &[200], std::slice::from_ref(&bad))
                .process(Mode::Separate, &[200], std::slice::from_ref(&x[2]))
                .get("g"),
        );
        let runs = processes(&r);
        assert_outputs("before the panic", &runs[0], &[gain_model(&faded(&x[0], &g), 1.75)], 0);
        assert_eq!(runs[1].outs, zeros(200), "the call that panicked");
        assert_outputs("after the panic", &runs[2], &[gain_model(&faded(&x[2], &g), 1.75)], 0);
        assert_eq!(r.one("value").0[0], format!("value 1 {:016x}", 1.5f64.to_bits()), "get_value has no amount");

        // Segments of one call of the host (the values change at 128 and 192): the one with the bad sample is zero, the one before
        // stays, the next one starts fresh with the fade at its first frame and the new value.
        let mut long = signal(533, 400);
        long[150] = 1000.0;
        let more = signal(534, 100);
        let r = run_active(
            made("boom_s")
                .activate(RATE, MAX_FRAMES)
                .events(&[set(128, "g", 2.0), set(192, "g", 3.0)])
                .process(Mode::Separate, &[400], std::slice::from_ref(&long))
                .process(Mode::Separate, &[100], std::slice::from_ref(&more)),
        );
        let runs = processes(&r);
        let mut after: Vec<f32> = long[192..].to_vec();
        after.extend_from_slice(&more);
        let after = gain_model(&faded(&after, &g), 3.0);
        let mut first = gain_model(&faded(&long[..128], &g), 1.0);
        first.extend(std::iter::repeat_n(0.0, 64));
        first.extend_from_slice(&after[..208]);
        assert_outputs("the segments of one call", &runs[0], &[first], 0);
        assert_outputs("the call after it goes on", &runs[1], &[after[208..].to_vec()], 0);

        // A panic inside the fade: after it the fade starts again from its first sample.
        let mut early = signal(535, 64);
        early[10] = 1.0e6;
        let next = signal(536, 200);
        let r = run_active(
            made("boom_s")
                .activate(RATE, MAX_FRAMES)
                .process(Mode::Separate, &[64], std::slice::from_ref(&early))
                .process(Mode::Separate, &[200], std::slice::from_ref(&next)),
        );
        let runs = processes(&r);
        assert_eq!(runs[0].outs, zeros(64));
        assert_outputs("after a panic in the fade", &runs[1], &[gain_model(&faded(&next, &g), 1.0)], 0);
    }

    #[test]
    fn a_panic_of_the_param_or_the_event_stage_recovers_and_forgets_the_keys_and_the_transport() {
        let g = gains(48000.0);
        // The param stage (k of 4 or more): while the value stays, every call is zero, also after the host's reset.
        let x = [signal(540, 200)];
        let boom = |x: &[f32], t: f32| -> Vec<f32> {
            let mut y = 0.0f32;
            x.iter()
                .map(|&x| {
                    y = t * x + 0.5 * y;
                    y
                })
                .collect()
        };
        let r = run_active(
            made("boom_p")
                .activate(RATE, MAX_FRAMES)
                .process(Mode::Separate, &[200], &x)
                .events(&[set(0, "k", 5.0)])
                .process(Mode::Separate, &[200], &x)
                .process(Mode::Separate, &[200], &x)
                .reset()
                .process(Mode::Separate, &[200], &x)
                .events(&[set(0, "k", 1.0)])
                .process(Mode::Separate, &[200], &x),
        );
        let runs = processes(&r);
        let fx = faded(&x[0], &g);
        assert_outputs("before the panic", &runs[0], &[boom(&fx, 1.0)], 0);
        for (k, run) in runs[1..4].iter().enumerate() {
            let k = k + 1;
            assert_eq!(run.outs, zeros(200), "call {k}: the value still panics");
        }
        assert_outputs("after a right value", &runs[4], &[boom(&fx, 2.0)], 0);

        // The event stage (a note on of key 99): the state of the flow is the one of init (the note on of key 60 is gone).
        let a = signal(541, 200);
        let r = run_active(
            made("notes")
                .activate(RATE, MAX_FRAMES)
                .input(&[on(10, 60)])
                .process(Mode::Separate, &[200], std::slice::from_ref(&a))
                .input(&[on(30, 99)])
                .process(Mode::Separate, &[200], std::slice::from_ref(&a))
                .process(Mode::Separate, &[200], std::slice::from_ref(&a)),
        );
        let runs = processes(&r);
        let fa = faded(&a, &g);
        let mut y = 0.0f32;
        let held: Vec<f32> = (0..200)
            .map(|n| {
                y = (if n >= 10 { 2.0f32 } else { 1.0 }) * fa[n] + 0.5 * y;
                y
            })
            .collect();
        assert_outputs("before the panic", &runs[0], &[held], 0);
        assert_eq!(runs[1].outs, zeros(200));
        let fresh = boom(&fa, 1.0);
        assert_outputs("after the panic", &runs[2], &[fresh], 0);

        // The keys are all up after the recovery: a choke of every key gives no note off, and gives one for a key pressed later.
        let r = run_active(
            made("keys")
                .activate(RATE, MAX_FRAMES)
                .input(&[on(0, 5)])
                .process(Mode::Separate, &[64], &[])
                .outevents()
                .input(&[on(0, 99)])
                .process(Mode::Separate, &[64], &[])
                .outevents()
                .input(&[choke_all(0), on(5, 7)])
                .process(Mode::Separate, &[64], &[])
                .outevents()
                .input(&[choke_all(0)])
                .process(Mode::Separate, &[64], &[])
                .outevents(),
        );
        processes(&r);
        let lists: Vec<Vec<Out>> = r.all("outevents").iter().map(|s| outs(s, &[64])).collect();
        assert_eq!(lists[0], [(0, [0x90, 5, 100])]);
        assert_eq!(lists[1], [], "the call that panicked");
        assert_eq!(lists[2], [(5, [0x90, 7, 100])], "no key is down after the recovery");
        assert_eq!(lists[3], [(0, [0x80, 7, 0])]);

        // The transport is told again at the next call: STOPPED is the state of the wrapper after the recovery, so CONTINUE (2), or
        // START (1) at beat 0, is sent though the host did not change. The flow gives the codes of the last events (2 = CONTINUE).
        let playing = Tr::new(ALL_INFO | PLAYING, 4.0, 120.0, 0.0, 4, 4);
        let start = Tr::new(ALL_INFO | PLAYING, 0.0, 120.0, 0.0, 4, 4);
        for (what, t, code) in [("continue", playing, 2.0f32), ("start", start, 1.0)] {
            let r = run_active(
                made("transports")
                    .activate(RATE, 64)
                    .xtransports(&[Some(t)])
                    .process(Mode::Separate, &[64], &[])
                    .xtransports(&[Some(t)])
                    .input(&[on(3, 99)])
                    .process(Mode::Separate, &[64], &[])
                    .xtransports(&[Some(t)])
                    .process(Mode::Separate, &[64], &[])
                    .xtransports(&[Some(t)])
                    .process(Mode::Separate, &[64], &[]),
            );
            let runs = processes(&r);
            assert_outputs(&format!("{what}: first"), &runs[0], &[vec![code; 64]], 0);
            assert_eq!(runs[1].outs, zeros(64), "{what}: the call that panicked");
            // Once again after the recovery (not twice: the call after it sends no event).
            assert_outputs(&format!("{what}: after the recovery"), &runs[2], &[vec![code; 64]], 0);
            assert_outputs(&format!("{what}: the call after"), &runs[3], &[vec![code; 64]], 0);
        }
    }

    #[test]
    fn a_full_list_keeps_only_the_keys_of_the_new_interval_after_a_panic() {
        let mut retained = vec![on(0, 99)];
        retained.extend((0..255).map(|_| on(1, 5)));
        retained.push(events::midi(1, [0xb0, 1, 2])); // Make room without pressing key 5 again.
        retained.push(off(2, -1));
        let mut want = vec![(1, [0x90, 5, 100]); 255];
        want.push((1, [0xb0, 1, 2]));
        want.push((2, [0x80, 5, 0]));

        // The first off fills the list. Making room for the second clears all the keys.
        let mut cleared = vec![on(0, 99), on(0, 5), on(0, 7)];
        cleared.extend((0..252).map(|_| events::midi(0, [0xb0, 1, 2])));
        cleared.push(off(0, -1));
        for (events, expected) in [(retained, want), (cleared, vec![])] {
            let r = run_active(
                made("keys").activate(RATE, 64).input(&events).process(Mode::Separate, &[64], &[]).outevents(),
            );
            processes(&r);
            assert_eq!(outs(r.one("outevents"), &[64]), expected);
        }
    }

    /// A full list and the transport at the head of an interval (S-1477): the events that do not fit move one frame, or
    /// are dropped after eight moves or at the last frame. The first call starts the transport and ends the fade;
    /// a restart after frame 0 is a CONTINUE, for the beat has moved.
    #[test]
    fn a_full_list_and_a_restart_leave_no_event_behind() {
        let (play, stop) = (events::playing(0.0), events::stopped(0.0));
        let ones = |at: usize, n: usize| (0..n).map(move |_| on(at, 1));
        // The code of the last three of a history.
        let h = |a: u32, b: u32, c: u32| (a * 16384 + b * 128 + c) as f32;
        // The values from each frame: the transport history (the same of both inputs) and the keys.
        type Steps = Vec<(usize, f32, f32)>;
        let cases: Vec<(&str, Vec<In>, Steps)> = vec![
            (
                "the last frame",
                [vec![on(0, 99)], ones(63, 253).collect(), vec![on(63, 3), on(63, 4), on(63, 5)]].concat(),
                vec![(0, 0.0, 0.0), (63, 2.0, h(1, 1, 3))],
            ),
            (
                "after eight moves",
                [ones(0, 2304).collect(), vec![on(9, 99)], ones(20, 253).collect()]
                    .concat()
                    .into_iter()
                    .chain([on(20, 3), on(20, 4), on(20, 5), on(40, 6)])
                    .collect(),
                vec![(0, 1.0, h(1, 1, 1)), (9, 0.0, 0.0), (20, 2.0, h(1, 1, 3)), (40, 2.0, h(1, 3, 6))],
            ),
            (
                "after eight moves, a cut at the next frame",
                [ones(0, 2304).collect(), vec![on(9, 99)], ones(20, 253).collect()]
                    .concat()
                    .into_iter()
                    .chain([on(20, 3), on(20, 4), on(20, 5), on(21, 6)])
                    .collect(),
                vec![(0, 1.0, h(1, 1, 1)), (9, 0.0, 0.0), (20, 2.0, h(1, 1, 3)), (21, 2.0, h(1, 3, 6))],
            ),
            (
                // 254 at the frame of the restart, then 256 a frame: the eighth move brings the last of 2302 to frame 18.
                "the cut and the move of one frame count once",
                [
                    vec![on(0, 99)],
                    ones(10, 2299).collect(),
                    vec![on(10, 3), on(10, 4), on(10, 5)],
                    ones(10, 9).collect(),
                ]
                .concat(),
                vec![(0, 0.0, 0.0), (10, 2.0, h(1, 1, 1)), (18, 2.0, h(3, 4, 5))],
            ),
            (
                "a start left in the queue at the cut",
                [
                    vec![on(0, 99), events::transport(10, stop)],
                    ones(10, 250).collect(),
                    vec![on(10, 3), events::transport(10, play), on(10, 4)],
                ]
                .concat(),
                vec![(0, 0.0, 0.0), (10, h(0, 2, 3), h(1, 1, 3)), (11, h(2, 3, 1), h(0, 0, 4))],
            ),
            (
                "one place left for the two of a stop",
                [vec![on(0, 99)], ones(10, 252).collect(), vec![on(10, 3), events::transport(10, stop), on(10, 4)]]
                    .concat(),
                vec![(0, 0.0, 0.0), (10, 2.0, h(1, 1, 3)), (11, h(0, 2, 3), h(1, 3, 4))],
            ),
            (
                "a stop at the cut of a restart",
                [
                    vec![on(0, 99), events::transport(10, stop)],
                    ones(10, 251).collect(),
                    vec![on(10, 3), on(10, 4), on(10, 5)],
                ]
                .concat(),
                vec![(0, 0.0, 0.0), (10, h(0, 2, 3), h(1, 1, 3)), (11, h(0, 2, 3), h(3, 4, 5))],
            ),
            (
                "a stop and a start at the cut of a restart",
                [
                    vec![on(0, 99), events::transport(10, stop), events::transport(10, play)],
                    ones(10, 249).collect(),
                    vec![on(10, 3), on(10, 4), on(10, 5)],
                ]
                .concat(),
                vec![(0, 0.0, 0.0), (10, h(2, 3, 1), h(1, 1, 3)), (11, h(2, 3, 1), h(3, 4, 5))],
            ),
            (
                "a stop after a move",
                [ones(5, 255).collect(), vec![on(5, 3), on(5, 4), events::transport(5, stop)]].concat(),
                vec![(0, 1.0, 0.0), (5, 1.0, h(1, 1, 3)), (6, h(0, 1, 3), h(1, 3, 4))],
            ),
        ];
        for (what, events, steps) in cases {
            let quiet = [vec![0.0; 64]];
            let r = run_active(
                made("replay")
                    .activate(RATE, 128)
                    .transports(&[Some(play)])
                    .process(Mode::Separate, &[128], &[vec![0.0; 128]])
                    .transports(&[Some(play)])
                    .input(&events)
                    .process(Mode::Separate, &[64], &quiet),
            );
            let row = |f: fn(&(usize, f32, f32)) -> f32| -> Vec<f32> {
                (0..64).map(|n| f(steps.iter().rev().find(|s| s.0 <= n).unwrap())).collect()
            };
            let transport = row(|s| s.1);
            assert_outputs(what, &processes(&r)[1], &[transport.clone(), transport, row(|s| s.2)], 0);
        }
    }

    /// The off of key 7 is dropped at the last frame, for the restart takes two places: the flow still holds the key, so
    /// the choke of the next call sends its off after that of key 1.
    #[test]
    fn a_dropped_note_off_leaves_its_key_held() {
        let play = events::playing(0.0);
        let mut events = vec![on(0, 99), on(63, 7)];
        events.extend((0..253).map(|_| on(63, 1)));
        events.extend([off(63, 7), on(63, 2)]); // The last one cuts the call before frame 63.
        let r = run_active(
            made("replay")
                .activate(RATE, 128)
                .transports(&[Some(play)])
                .process(Mode::Separate, &[128], &[vec![0.0; 128]])
                .transports(&[Some(play)])
                .input(&events)
                .process(Mode::Separate, &[64], &[vec![0.0; 64]])
                .transports(&[Some(play)])
                .input(&[choke_all(0)])
                .process(Mode::Separate, &[64], &[vec![0.0; 64]]),
        );
        let keys = (16384 + 128 + 7) as f32;
        assert_eq!(processes(&r)[2].outs[2], vec![keys.to_bits(); 64]);
    }

    #[test]
    fn a_change_reaches_both_transport_inputs_together_even_with_one_slot_left() {
        let play = events::playing(0.0);
        let stop = events::stopped(1.0);
        let mut events: Vec<_> = (0..255).map(|_| on(63, 1)).collect();
        events.push(events::transport(63, stop));
        let r = run_active(
            made("replay")
                .activate(RATE, 64)
                .transports(&[Some(play)])
                .process(Mode::Separate, &[64], &[vec![0.0; 64]])
                .transports(&[Some(play)])
                .input(&events)
                .process(Mode::Separate, &[64], &[vec![0.0; 64]])
                .transports(&[Some(stop), Some(stop)])
                .process(Mode::Separate, &[64, 64], &[vec![0.0; 128]]),
        );
        let runs = processes(&r);
        // No STOP fits at 63. Both histories become START, STOP (128 + 3) just once at the next call.
        for ch in 0..2 {
            assert_eq!(runs[1].outs[ch], vec![1.0f32.to_bits(); 64]);
            assert_eq!(runs[2].outs[ch], vec![131.0f32.to_bits(); 128]);
        }
    }

    #[test]
    fn a_restart_is_first_and_uses_the_beat_at_the_cut() {
        let play = Tr::new(ALL_INFO | PLAYING, 0.0, 120.0, 0.0, 4, 4);
        // At the fade boundary the beat has moved on from zero. The wildcard sees no old key.
        let r = run_active(
            made("replay").activate(RATE, 256).xtransports(&[Some(play)]).input(&[on(10, 99), off(96, -1)]).process(
                Mode::Separate,
                &[256],
                &[vec![0.0; 256]],
            ),
        );
        let history = [vec![0.0; 96], vec![2.0; 160]].concat();
        assert_outputs("one CONTINUE at 96", &processes(&r)[0], &[history.clone(), history, vec![0.0; 256]], 0);

        // The full list cuts before frame 10, retaining its notes. START precedes them and takes two slots, so the last note
        // moves one frame (S-1477), also when a later interval follows (the end of the fade at 96).
        let mut events = vec![on(0, 99)];
        events.extend((0..254).map(|_| on(10, 1)));
        events.push(on(10, 3));
        for frames in [64, 200] {
            let r = run_active(
                made("replay")
                    .activate(RATE, frames)
                    .xtransports(&[Some(Tr { flags: PLAYING, ..play })])
                    .input(&events)
                    .process(Mode::Separate, &[frames], &[vec![0.0; frames]]),
            );
            let history = [vec![0.0; 10], vec![1.0; frames - 10]].concat();
            let keys = [vec![0.0; 10], vec![16513.0], vec![16515.0; frames - 11]].concat();
            assert_outputs("START before the notes", &processes(&r)[0], &[history.clone(), history, keys], 0);
        }

        // A START waiting for space when the previous interval panics must arrive only once.
        let mut events = vec![on(10, 99)];
        events.extend((0..255).map(|_| on(10, 1)));
        events.push(events::transport(11, events::playing(0.0)));
        let r = run_active(made("transports").activate(RATE, 64).input(&events).process(Mode::Separate, &[64], &[]));
        assert_outputs("one START at 11", &processes(&r)[0], &[[vec![0.0; 11], vec![1.0; 53]].concat()], 0);
    }

    #[test]
    fn the_host_log_is_told_once_for_each_kind_after_a_callback_in_each_activation() {
        let ok = vec![0.0f32; 64];
        let mut bad = ok.clone();
        bad[0] = 1.0e9;
        let call = |s: Script, x: &Vec<f32>| s.process(Mode::Separate, &[64], std::slice::from_ref(x));
        // A process failure: nothing is logged on the audio thread; on_main_thread logs it once; not again for a later failure; once
        // again after a new activation.
        let mut s = call(made("boom_s").activate(RATE, 64), &ok).logs();
        s = call(s, &bad).logs().onmain().logs();
        s = call(s, &ok);
        s = call(s, &bad).onmain().logs().onmain().logs();
        s = call(s.deactivate().activate(RATE, 64), &bad).onmain().logs();
        let r = run_active(s);
        processes(&r);
        let l: Vec<(Vec<String>, u32)> = r.all("logs").iter().map(|s| logged(s)).collect();
        assert_eq!(l.len(), 6);
        assert_eq!(l[0].0, Vec::<String>::new(), "no message without a failure");
        assert_eq!(l[1].0, Vec::<String>::new(), "no message before on_main_thread");
        assert!(l[1].1 >= 1, "request_callback after the failure");
        assert_eq!(l[2].0.len(), 1, "one message: {:?}", l[2].0);
        assert!(l[2].0[0].contains("cr.boom_s") && l[2].0[0].is_ascii(), "{:?}", l[2].0);
        assert_eq!(l[3].0, Vec::<String>::new(), "not again in the same activation");
        assert_eq!(l[4].0, Vec::<String>::new(), "on_main_thread with nothing new");
        assert_eq!(l[5].0.len(), 1, "once again after a new activation: {:?}", l[5].0);

        // Events thrown away: 9 * 256 = 2304 fit a call with the smallest list (the move is no loss); one more is thrown away.
        // One message once, and a second one of the other kind.
        let many = |at: usize, n: usize| -> Vec<In> { vec![events::midi(at, [0xB0, 1, 2]); n] };
        let with = |s: Script, e: Vec<In>| s.input(&e).process(Mode::Separate, &[64], &[]);
        let mut s = with(made("keys").activate(RATE, 64), many(0, 2304)).onmain().logs();
        s = with(s, many(0, 2305)).logs().onmain().logs();
        s = with(s, many(0, 2305)).onmain().logs();
        // In notes: the list is over, then a panic: two messages at one on_main_thread.
        let x = [vec![0.0f32; 64]];
        s = s.create("cr.notes").activate(RATE, 64).input(&many(63, 257)).process(Mode::Separate, &[64], &x);
        s = s.input(&[on(0, 99)]).process(Mode::Separate, &[64], &x).onmain().logs();
        let r = run_active(s);
        processes(&r);
        let l: Vec<(Vec<String>, u32)> = r.all("logs").iter().map(|s| logged(s)).collect();
        assert_eq!(l.len(), 5);
        assert_eq!(l[0].0, Vec::<String>::new(), "2304 events move on and none is thrown away");
        assert_eq!(l[1].0, Vec::<String>::new(), "no message before on_main_thread");
        assert!(l[1].1 >= 1, "request_callback after events were thrown away");
        assert_eq!(l[2].0.len(), 1, "{:?}", l[2].0);
        assert!(l[2].0[0].contains("cr.keys") && l[2].0[0].is_ascii(), "{:?}", l[2].0);
        assert_eq!(l[3].0, Vec::<String>::new(), "not again in the same activation");
        assert_eq!(l[4].0.len(), 2, "one for the events and one for the failure: {:?}", l[4].0);
        assert!(l[4].0.iter().all(|m| m.contains("cr.notes")) && l[4].0[0] != l[4].0[1], "{:?}", l[4].0);

        // A host with no clap.log: the failure and the recovery work, nothing is logged, on_main_thread does nothing.
        let g = gains(48000.0);
        let x = signal(550, 64);
        let mut s = Script::new().cmd("host-log 0").create("cr.boom_s").activate(RATE, 64);
        s = call(s, &bad).onmain().logs();
        s = call(s, &x);
        let r = run_active(s);
        let runs = processes(&r);
        assert_eq!(runs[0].outs, zeros(64));
        assert_outputs("after the failure", &runs[1], &[gain_model(&faded(&x, &g), 1.0)], 0);
        assert_eq!(logged(r.one("logs")).0, Vec::<String>::new());
    }

    #[test]
    fn a_host_that_goes_on_after_a_failed_activation_gets_silence() {
        let x = signal(570, 64);
        let call = |s: Script| s.cmd("reset").process(Mode::Separate, &[64, 0], std::slice::from_ref(&x)).cmd("reset");
        let good = |s: Script| s.activate(48000.0, 64).process(Mode::Separate, &[64], std::slice::from_ref(&x));
        // Before and after an activation that works, and in place.
        let mut s = good(call(made("init_boom").activate(96000.0, 64)));
        s = good(call(s.deactivate().activate(96000.0, 64)).process(Mode::InPlace, &[64], std::slice::from_ref(&x)));
        let r = run(s);
        let runs = processes(&r);
        for k in [0, 2, 3] {
            assert_eq!(runs[k].outs, zeros(64), "{k}: silence");
        }
        for k in [1, 4] {
            assert_outputs("the next activation", &runs[k], &[faded(&x, &gains(48000.0))], 0);
        }
    }

    #[test]
    fn an_init_that_panics_fails_the_activation_and_logs_and_a_good_rate_works() {
        // init_boom indexes out of its array in _init for a rate of 60000 or more.
        let x = signal(560, 200);
        let r = run(made("init_boom")
            .activate(96000.0, 64)
            .logs()
            .activate(48000.0, 64)
            .process(Mode::Separate, &[64, 64, 64, 8], std::slice::from_ref(&x))
            .deactivate()
            .activate(96000.0, 64)
            .logs()
            .activate(44100.0, 64)
            .process(Mode::Separate, &[64], &[x[..64].to_vec()]));
        let activations: Vec<&str> = r.all("activate").iter().map(|s| s.0[0].as_str()).collect();
        assert_eq!(activations, ["activate 0", "activate 1", "activate 0", "activate 1"]);
        for s in r.all("logs") {
            let (messages, _) = logged(s);
            assert_eq!(messages.len(), 1, "logged at once: {messages:?}");
            assert!(messages[0].contains("cr.init_boom") && messages[0].is_ascii(), "{messages:?}");
        }
        let runs = processes(&r);
        assert_outputs("at 48000", &runs[0], &[faded(&x, &gains(48000.0))[..200].to_vec()], 0);
        assert_outputs("at 44100", &runs[1], &[faded(&x[..64], &gains(44100.0))], 0);
    }
}

// ---------------------------------------------------------------------------------------------
// U3: `@host`
// ---------------------------------------------------------------------------------------------

mod u3 {
    use super::*;

    fn xtransport(at: usize, t: Tr) -> In {
        let pos = events::Transport { flags: t.flags, beats: t.beats };
        events::event(at, events::Kind::XTransport(pos, t.tempo, t.bar, t.num, t.den))
    }

    fn set(at: usize, id: &'static str, value: f64) -> In {
        events::event(at, events::Kind::Value(id, value))
    }

    /// What the flow reads from the host, and its parameter `k`.
    #[derive(Clone, Copy)]
    struct Host {
        tempo: f64,
        beat: f64,
        bar: f64,
        num: u16,
        den: u16,
        k: f32,
    }

    const NONE: Host = Host { tempo: 120.0, beat: 0.0, bar: 0.0, num: 4, den: 4, k: 0.0 };

    /// The seven output channels (the fields of Info) as the flow gives them for `h`.
    fn row(h: Host) -> [f32; 7] {
        let hi = h.beat as f32;
        [h.tempo as f32, hi, (h.beat - f64::from(hi)) as f32, h.bar as f32, f32::from(h.num), f32::from(h.den), h.k]
    }

    /// The outputs of calls, each given as (frames, what every frame reads).
    fn want(parts: &[(usize, Host)]) -> Vec<Vec<f32>> {
        (0..7).map(|c| parts.iter().flat_map(|&(n, h)| std::iter::repeat_n(row(h)[c], n)).collect()).collect()
    }

    fn info(flags: u32, beat: f64, tempo: f64, bar: f64, num: u16, den: u16) -> Tr {
        Tr::new(flags, beat, tempo, bar, num, den)
    }

    #[test]
    fn the_five_kinds_arrive_and_a_value_that_is_not_right_is_the_default() {
        let full = Host { tempo: 90.0, beat: 12.5, bar: 8.0, num: 7, den: 8, k: 0.0 };
        let base = |f: u32| info(f, 12.5, 90.0, 8.0, 7, 8);
        // (what the host gives, what the flow reads). 4 frames each.
        let mut cases: Vec<(Option<Tr>, Host)> = vec![
            (Some(base(ALL_INFO | PLAYING)), full),
            (Some(base(ALL_INFO)), full),
            (
                Some(info(ALL_INFO, -2.5, 200.0, -4.0, 3, 4)),
                Host { tempo: 200.0, beat: -2.5, bar: -4.0, num: 3, den: 4, k: 0.0 },
            ),
            // No mark: nothing of the fields counts.
            (Some(base(0)), NONE),
            (Some(base(PLAYING)), NONE),
            (Some(base(HAS_TEMPO)), Host { tempo: 90.0, ..NONE }),
            (Some(base(HAS_BEATS)), Host { beat: 12.5, bar: 8.0, ..NONE }),
            (Some(base(HAS_TIME_SIG)), Host { num: 7, den: 8, ..NONE }),
            (Some(info(ALL_INFO, 12.5, 90.0, 8.0, 0, 8)), Host { num: 4, ..full }),
            (Some(info(ALL_INFO, 12.5, 90.0, 8.0, 7, 0)), Host { den: 4, ..full }),
            (Some(info(ALL_INFO, 12.5, 90.0, 8.0, u16::MAX, 1)), Host { num: u16::MAX, den: 1, ..full }),
            // A position that F32 does not hold: it is an F64.
            (
                Some(Tr { beats: 1_000_000 * (1 << 31) + 1, ..base(ALL_INFO) }),
                Host { beat: 1_000_000.0 + 1.0 / (1u64 << 31) as f64, ..full },
            ),
        ];
        // A tempo that is not right is 120 (at the first frame of a call the beat is the one of the information).
        for bad in [0.0, -0.0, -1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            cases.push((Some(info(ALL_INFO | PLAYING, 12.5, bad, 8.0, 7, 8)), Host { tempo: 120.0, ..full }));
        }
        cases.push((Some(base(ALL_INFO)), full));
        // No transport after one that had everything: the defaults again.
        cases.push((None, NONE));
        cases.push((Some(base(ALL_INFO)), full));
        cases.push((None, NONE));
        let calls = vec![4; cases.len()];
        let transports: Vec<Option<Tr>> = cases.iter().map(|c| c.0).collect();
        let parts: Vec<(usize, Host)> = cases.iter().map(|c| (4, c.1)).collect();
        let same = [Some(base(ALL_INFO)); 1];
        let r = run_active(
            made("info")
                .activate(RATE, 64)
                .xtransports(&transports)
                .process(Mode::Separate, &calls, &[])
                // The same values again give the same values, after a reset too.
                .xtransports(&same)
                .process(Mode::Separate, &[4], &[])
                .xtransports(&same)
                .process(Mode::Separate, &[4], &[])
                .reset()
                .xtransports(&same)
                .process(Mode::Separate, &[4], &[]),
        );
        let runs = processes(&r);
        assert_outputs("the values", &runs[0], &want(&parts), 0);
        for (k, p) in runs[1..].iter().enumerate() {
            assert_outputs(&format!("the same again, {k}"), p, &want(&[(4, full)]), 0);
        }
    }

    /// The tempo that moves 2^-16 beats in a sample at `rate`: every product and quotient of the advance is exact.
    fn tempo_of(rate: f64) -> f64 {
        60.0 * rate / 65536.0
    }

    #[test]
    fn the_beat_at_each_cut_is_the_beat_given_by_the_host() {
        for rate in [44100.0, 48000.0, 96000.0] {
            let t = tempo_of(rate);
            let playing = info(ALL_INFO | PLAYING, 4.0, t, 3.0, 4, 4);
            let stopped = info(ALL_INFO, 20.0, t, 16.0, 4, 4);
            let at = |k: f32| Host { tempo: t, beat: 4.0, bar: 3.0, num: 4, den: 4, k };
            let cuts = [set(100, "k", 1.0), set(1000, "k", 2.0), set(1001, "k", 3.0)];
            let still = |k: f32| Host { tempo: t, beat: 20.0, bar: 16.0, num: 4, den: 4, k };
            let r = run_active(
                made("info_k")
                    .activate(rate, 2048)
                    .xtransports(&[Some(playing)])
                    .input(&cuts)
                    .process(Mode::Separate, &[1536], &[])
                    // The next call receives the same information.
                    .xtransports(&[Some(playing)])
                    .process(Mode::Separate, &[64], &[])
                    // Stopped: the position stays.
                    .xtransports(&[Some(stopped)])
                    .input(&[set(10, "k", 4.0), set(20, "k", 5.0)])
                    .process(Mode::Separate, &[64], &[])
                    // No transport: the defaults at every cut.
                    .input(&[set(10, "k", 6.0), set(20, "k", 7.0)])
                    .process(Mode::Separate, &[64], &[]),
            );
            let runs = processes(&r);
            assert_outputs(
                &format!("playing at {rate}"),
                &runs[0],
                &want(&[(100, at(0.0)), (900, at(1.0)), (1, at(2.0)), (535, at(3.0))]),
                0,
            );
            assert_outputs(&format!("the next call at {rate}"), &runs[1], &want(&[(64, at(3.0))]), 0);
            assert_outputs(
                &format!("stopped at {rate}"),
                &runs[2],
                &want(&[(10, still(3.0)), (10, still(4.0)), (44, still(5.0))]),
                0,
            );
            assert_outputs(
                &format!("no transport at {rate}"),
                &runs[3],
                &want(&[(10, Host { k: 5.0, ..NONE }), (10, Host { k: 6.0, ..NONE }), (44, Host { k: 7.0, ..NONE })]),
                0,
            );
        }
        // Playing without a beat timeline: even after a cut the beat is still the default.
        let r = run_active(
            made("info_k")
                .activate(RATE, 200)
                .xtransports(&[Some(info(PLAYING | HAS_TEMPO, 4.0, 120.0, 3.0, 4, 4))])
                .input(&[set(100, "k", 1.0)])
                .process(Mode::Separate, &[200], &[]),
        );
        assert_outputs("no timeline", &processes(&r)[0], &want(&[(100, NONE), (100, Host { k: 1.0, ..NONE })]), 0);

        // An ordinary tempo: the cut after 1/12 of a beat still sees the initial beat.
        let r = run_active(
            made("info_k")
                .activate(RATE, 2048)
                .xtransports(&[Some(info(ALL_INFO | PLAYING, 1.0, 120.0, 0.0, 4, 4))])
                .input(&[set(2000, "k", 1.0)])
                .process(Mode::Separate, &[2001], &[]),
        );
        let p = &processes(&r)[0];
        let beat = |n: usize| f64::from(f32::from_bits(p.outs[1][n])) + f64::from(f32::from_bits(p.outs[2][n]));
        assert_eq!(beat(0), 1.0);
        assert_eq!(beat(2000), 1.0);
    }

    #[test]
    fn a_transport_event_gives_new_values_from_its_frame_until_the_next_transport_event() {
        let (t, t2) = (tempo_of(RATE), tempo_of(2.0 * RATE));
        let start = info(ALL_INFO | PLAYING, 4.0, t, 0.0, 4, 4);
        let events = [
            xtransport(100, info(ALL_INFO | PLAYING, 100.0, t2, 96.0, 7, 8)),
            set(200, "k", 1.0),
            xtransport(300, info(ALL_INFO, 50.0, 60.0, 48.0, 3, 4)),
            set(350, "k", 2.0),
            xtransport(400, info(ALL_INFO | PLAYING, 0.5, t, 0.0, 4, 4)),
            set(440, "k", 3.0),
            // An event with no mark: the defaults from its frame, as for a host that gives nothing.
            xtransport(450, info(0, 9.0, 99.0, 9.0, 9, 9)),
        ];
        let r = run_active(made("info_k").activate(RATE, 2048).xtransports(&[Some(start)]).input(&events).process(
            Mode::Separate,
            &[512],
            &[],
        ));
        let second = Host { tempo: t2, beat: 100.0, bar: 96.0, num: 7, den: 8, k: 0.0 };
        let third = Host { tempo: 60.0, beat: 50.0, bar: 48.0, num: 3, den: 4, k: 1.0 };
        let fourth = Host { tempo: t, beat: 0.5, bar: 0.0, num: 4, den: 4, k: 2.0 };
        assert_outputs(
            "transport events",
            &processes(&r)[0],
            &want(&[
                (100, Host { tempo: t, beat: 4.0, bar: 0.0, num: 4, den: 4, k: 0.0 }),
                (100, second),
                (100, Host { k: 1.0, ..second }),
                (50, third),
                (50, Host { k: 2.0, ..third }),
                (40, fourth),
                (10, Host { k: 3.0, ..fourth }),
                (62, Host { k: 3.0, ..NONE }),
            ]),
            0,
        );
    }

    #[test]
    fn a_transport_event_at_the_frame_of_a_value_change_or_of_a_note() {
        let start = info(ALL_INFO | PLAYING, 4.0, 90.0, 0.0, 4, 4);
        let next = info(ALL_INFO, 32.0, 100.0, 28.0, 5, 8);
        let before = Host { tempo: 90.0, beat: 4.0, bar: 0.0, num: 4, den: 4, k: 0.0 };
        let after = Host { tempo: 100.0, beat: 32.0, bar: 28.0, num: 5, den: 8, k: 5.0 };
        // The value first in the list, then the transport first: the frame 64 starts a segment with both.
        for (what, events) in [
            ("value, transport", [set(64, "k", 5.0), xtransport(64, next)]),
            ("transport, value", [xtransport(64, next), set(64, "k", 5.0)]),
        ] {
            let r = run_active(made("info_k").activate(RATE, 2048).xtransports(&[Some(start)]).input(&events).process(
                Mode::Separate,
                &[128],
                &[],
            ));
            assert_outputs(what, &processes(&r)[0], &want(&[(64, before), (64, after)]), 0);
        }
        // Notes at the frames of transports: a: the key of the last note on, b: the tempo.
        let notes = [
            on(64, 10),
            xtransport(64, info(ALL_INFO, 0.0, 100.0, 0.0, 4, 4)),
            xtransport(128, info(ALL_INFO, 0.0, 110.0, 0.0, 4, 4)),
            on(128, 20),
        ];
        let r = run_active(
            made("info_note")
                .activate(RATE, 2048)
                .xtransports(&[Some(info(ALL_INFO, 0.0, 90.0, 0.0, 4, 4))])
                .input(&notes)
                .process(Mode::Separate, &[192], &[]),
        );
        let part = |v: [f32; 3]| -> Vec<f32> { v.iter().flat_map(|&v| std::iter::repeat_n(v, 64)).collect() };
        assert_outputs(
            "notes and transports",
            &processes(&r)[0],
            &[part([0.0, 10.0, 20.0]), part([90.0, 100.0, 110.0])],
            0,
        );
    }

    #[test]
    fn host_inputs_are_no_parameters_and_no_state() {
        let r = run_active(
            made("info")
                .cmd("params")
                .activate(RATE, 64)
                .xtransports(&[Some(info(ALL_INFO, 2.0, 90.0, 0.0, 3, 4))])
                .process(Mode::Separate, &[4], &[])
                .create("cr.info_k")
                .cmd("params")
                .activate(RATE, 64)
                .xtransports(&[Some(info(ALL_INFO, 2.0, 90.0, 0.0, 3, 4))])
                .process(Mode::Separate, &[4], &[])
                .cmd("save 4096 -1"),
        );
        let params = r.all("params");
        assert_eq!(params.len(), 2);
        // A flow with @host inputs only has no parameter, with or without the extension.
        assert!(matches!(params[0].0[0].as_str(), "params 0" | "params none"), "{:?}", params[0].0);
        assert_eq!(params[1].0[0], "params 1", "only k: {:?}", params[1].0);
        assert_eq!(params[1].0[1].split(' ').nth(3), Some(number("k").to_string().as_str()), "{:?}", params[1].0);
        // The state has the parameters only: a value of the host is not in it (0.0 is 0x00000000 as an F32).
        let saved = r.one("save").0[0].split(' ').next_back().unwrap().to_string();
        let want: String = "onsa-state 1 1.0.0\nk = 0x00000000\nend\n".bytes().map(|b| format!("{b:02x}")).collect();
        assert_eq!(saved, want);
    }

    // ---- S-1604: the wrapper does not change the values of `@host` where it cuts a call by itself --------------------

    /// What `noted` (cuts.onsa) reads, the key of the last note on and the changes of the play state.
    fn want_noted(parts: &[(usize, Host, f32, f32)]) -> Vec<Vec<f32>> {
        let rows: Vec<(usize, [f32; 9])> = parts
            .iter()
            .map(|&(n, h, key, hist)| {
                let [tempo, beat, beat_lo, bar, num, den, k] = row(h);
                (n, [tempo, beat, beat_lo, bar, num, den, key, hist, k])
            })
            .collect();
        (0..9).map(|c| rows.iter().flat_map(|&(n, r)| std::iter::repeat_n(r[c], n)).collect()).collect()
    }

    /// The position of `t` as a number of beats, as the flow gets it.
    fn beat_of(t: &Tr) -> f64 {
        t.beats as f64 / (1u64 << 31) as f64
    }

    /// Calls of 256 frames at a constant tempo and then at a tempo that falls from call to call, each cut by changes of a
    /// parameter just after its head, in its middle and before its last frame: every part reads what the host told at the
    /// head of its call.
    #[test]
    fn every_part_of_a_call_cut_by_parameter_changes_reads_the_values_of_the_head_of_the_call() {
        const N: usize = 256;
        for falling in [false, true] {
            let mut beat = fixed(3.99);
            let (mut transports, mut events, mut parts) = (Vec::new(), Vec::new(), Vec::new());
            let mut k = 0.0f32;
            for call in 0..6 {
                let tempo = if falling { 180.0 - 20.0 * call as f64 } else { 120.0 };
                let position = beat as f64 / (1u64 << 31) as f64;
                let bar = 4.0 * (position / 4.0).floor();
                transports.push(Some(info(ALL_INFO | PLAYING, position, tempo, bar, 7, 8)));
                let head = Host { tempo, beat: position, bar, num: 7, den: 8, k: 0.0 };
                let cuts = [1, 128, 255];
                let mut from = 0;
                for (i, &at) in cuts.iter().enumerate() {
                    parts.push((at - from, Host { k, ..head }));
                    k = (3 * call + i + 1) as f32;
                    events.push(set(call * N + at, "k", f64::from(k)));
                    from = at;
                }
                parts.push((N - from, Host { k, ..head }));
                // A falling tempo: the next head is less far than the tempo of this head would give.
                beat += fixed(N as f64 * tempo / (60.0 * RATE)) - if falling { 20_000 } else { 0 };
            }
            let r = run_active(made("info_k").activate(RATE, N).xtransports(&transports).input(&events).process(
                Mode::Separate,
                &[N; 6],
                &[],
            ));
            let what = if falling { "a falling tempo" } else { "a constant tempo" };
            assert_outputs(what, &processes(&r)[0], &want(&parts), 0);
        }
    }

    /// More note events than one list takes cut a call of 64 frames; the parts after the cut read the head values too.
    #[test]
    fn a_cut_for_the_notes_that_do_not_fit_does_not_change_the_values_of_the_host() {
        let t = tempo_of(RATE);
        let notes = |at: usize, n: usize, key: i32| std::iter::repeat_n(on(at, key), n);
        let first: Vec<In> = notes(10, 200, 60).chain(notes(40, 100, 61)).collect();
        let second: Vec<In> = notes(0, 200, 62).chain(notes(20, 100, 63)).collect();
        let r = run_active(
            made("noted")
                .activate(RATE, 64)
                .xtransports(&[Some(info(ALL_INFO | PLAYING, 4.0, t, 3.0, 5, 8))])
                .input(&first)
                .process(Mode::Separate, &[64], &[])
                .xtransports(&[Some(info(ALL_INFO | PLAYING, 6.0, t, 5.5, 5, 8))])
                .input(&second)
                .process(Mode::Separate, &[64], &[]),
        );
        let runs = processes(&r);
        let a = Host { tempo: t, beat: 4.0, bar: 3.0, num: 5, den: 8, k: 0.0 };
        let b = Host { beat: 6.0, bar: 5.5, ..a };
        assert_outputs(
            "the first call",
            &runs[0],
            &want_noted(&[(10, a, 0.0, 2.0), (30, a, 60.0, 2.0), (24, a, 61.0, 2.0)]),
            0,
        );
        assert_outputs("the second call", &runs[1], &want_noted(&[(20, b, 62.0, 2.0), (44, b, 63.0, 2.0)]), 0);
    }

    /// A transport event in the middle of a call gives its values from its frame, and the cuts after it leave them as they are.
    #[test]
    fn the_values_of_a_transport_event_stay_over_the_cuts_after_it() {
        let (t, t2) = (tempo_of(RATE), tempo_of(2.0 * RATE));
        let events = [
            set(50, "k", 1.0),
            xtransport(100, info(ALL_INFO | PLAYING, 100.5, t2, 96.0, 7, 8)),
            on(150, 60),
            set(200, "k", 2.0),
            set(300, "k", 3.0),
            xtransport(320, info(ALL_INFO, 50.0, 60.0, 48.0, 3, 4)),
            set(350, "k", 4.0),
            on(400, 62),
            set(450, "k", 5.0),
        ];
        let r = run_active(
            made("noted")
                .activate(RATE, 512)
                .xtransports(&[Some(info(ALL_INFO | PLAYING, 4.0, t, 0.0, 4, 4))])
                .input(&events)
                .process(Mode::Separate, &[512], &[]),
        );
        let first = Host { tempo: t, beat: 4.0, bar: 0.0, num: 4, den: 4, k: 0.0 };
        let second = Host { tempo: t2, beat: 100.5, bar: 96.0, num: 7, den: 8, k: 1.0 };
        let third = Host { tempo: 60.0, beat: 50.0, bar: 48.0, num: 3, den: 4, k: 3.0 };
        assert_outputs(
            "transport events and cuts",
            &processes(&r)[0],
            &want_noted(&[
                (50, first, 0.0, 2.0),
                (50, Host { k: 1.0, ..first }, 0.0, 2.0),
                (50, second, 0.0, 2.0),
                (50, second, 60.0, 2.0),
                (100, Host { k: 2.0, ..second }, 60.0, 2.0),
                (20, Host { k: 3.0, ..second }, 60.0, 2.0),
                (30, third, 60.0, 23.0),
                (50, Host { k: 4.0, ..third }, 60.0, 23.0),
                (50, Host { k: 4.0, ..third }, 62.0, 23.0),
                (62, Host { k: 5.0, ..third }, 62.0, 23.0),
            ]),
            0,
        );
    }

    /// A panic at frame 0 and a cut at frame 100: the flow starts again there and reads the beat of the head of the call
    /// (S-1617, the provisional reading). Start or Continue is chosen by the beat that the tempo gives at frame 100
    /// (spec 14.3): from a head of 0 that is not 0, from a head of -100 samples it is 0.
    #[test]
    fn after_a_restart_inside_a_call_the_beat_is_that_of_the_head_and_start_or_continue_that_of_the_place() {
        const N: usize = 256;
        let t = tempo_of(RATE);
        let step = 1.0 / 65536.0;
        for (head, code) in [(0.0, 2.0f32), (-100.0 * step, 1.0)] {
            let next = head + N as f64 * step;
            let r = run_active(
                made("noted")
                    .activate(RATE, N)
                    .xtransports(&[Some(info(ALL_INFO | PLAYING, head, t, 0.0, 4, 4))])
                    .input(&[on(0, 99), set(100, "k", 1.0), set(200, "k", 2.0)])
                    .process(Mode::Separate, &[N], &[])
                    .xtransports(&[Some(info(ALL_INFO | PLAYING, next, t, 0.0, 4, 4))])
                    .process(Mode::Separate, &[N], &[]),
            );
            let runs = processes(&r);
            let h = Host { tempo: t, beat: head, bar: 0.0, num: 4, den: 4, k: 1.0 };
            let mut wanted =
                want_noted(&[(100, h, 0.0, code), (100, h, 0.0, code), (56, Host { k: 2.0, ..h }, 0.0, code)]);
            for channel in &mut wanted {
                channel[..100].fill(0.0); // The call that panicked.
            }
            assert_outputs(&format!("the restart, head {head}"), &runs[0], &wanted, 0);
            assert_outputs(
                &format!("the next call, head {head}"),
                &runs[1],
                &want_noted(&[(N, Host { beat: next, k: 2.0, ..h }, 0.0, code)]),
                0,
            );
        }
    }

    /// The tempo falls from 180 to 80 BPM in 4 s, the host tells each call of 2048 frames where its head is, and changes of
    /// a parameter cut every call, the last at its last frame: a sequencer on `playhead~` rings each step once, and gives
    /// bit for bit what it gives for calls that are not cut.
    #[test]
    fn a_sequencer_on_playhead_rings_each_step_once_when_the_tempo_falls_in_calls_that_are_cut() {
        const N: usize = 2048;
        const CALLS: usize = 94;
        const HALF: usize = CALLS / 2;
        const SECONDS: f64 = 4.0;
        const CUTS: [usize; 4] = [100, 700, 1500, N - 1];
        let song: Vec<Option<Tr>> = (0..CALLS)
            .map(|call| {
                let s = (call * N) as f64 / RATE;
                let (fall, after) = (s.min(SECONDS), (s - SECONDS).max(0.0));
                let tempo = 180.0 - 100.0 * fall / SECONDS;
                let beat = (180.0 * fall - 50.0 * fall * fall / SECONDS + 80.0 * after) / 60.0;
                Some(info(ALL_INFO | PLAYING, beat, tempo, 4.0 * (beat / 4.0).floor(), 4, 4))
            })
            .collect();
        let run_song = |cut: bool| {
            let mut s = made("seq").activate(RATE, N);
            for (half, part) in song.chunks(HALF).enumerate() {
                let mut events = Vec::new();
                if cut {
                    for call in 0..part.len() {
                        for (i, at) in CUTS.iter().enumerate() {
                            let k = (4 * (half * HALF + call) + i) % 100 + 1;
                            events.push(set(call * N + at, "k", k as f64));
                        }
                    }
                }
                s = s.xtransports(part).input(&events).process(Mode::Separate, &[N; HALF], &[]);
            }
            joined(&processes(&run_active(s)))
        };
        let (whole, cut) = (run_song(false), run_song(true));
        // The last beat that is shown is that of the last sample of the song; the steps are those up to it.
        let last = song[CALLS - 1].unwrap();
        let shown = beat_of(&last) + ((N - 1) as f64 + 0.001) * last.tempo / (60.0 * RATE);
        let steps: Vec<f32> = (1..=(shown * 4.0).floor() as u32 + 1).map(|n| n as f32).collect();
        assert!(steps.len() > 30, "{}", steps.len());
        let rung = |p: &Processed| -> Vec<f32> {
            p.outs[0].iter().map(|&b| f32::from_bits(b)).filter(|&v| v != 0.0).collect()
        };
        assert_eq!(rung(&whole), steps, "calls that are not cut");
        assert_eq!(rung(&cut), steps, "calls that are cut");
        // The changes did arrive at their frames.
        assert_eq!([99, 100, N - 1].map(|n| f32::from_bits(cut.outs[1][n])), [0.0, 1.0, 4.0]);
        let first_difference = whole.outs[0].iter().zip(&cut.outs[0]).position(|(a, b)| a != b);
        assert_eq!(first_difference, None, "the frame where the calls that are cut ring elsewhere");
    }

    /// Transport events that change the beat only, as at a loop or a jump of the host (the tempo, the time signature, the
    /// bar and playing stay): each part reads the beat of the last information, over a cut after it too, and no change of
    /// the play state is told (spec 14.3). The head of the next call gives its beat again.
    #[test]
    fn a_transport_event_that_changes_the_beat_only_gives_that_beat_from_its_frame() {
        let t = tempo_of(RATE);
        let at_beat = |beat: f64| info(ALL_INFO | PLAYING, beat, t, 3.0, 7, 8);
        // Forward, back to before the head, to 0 while playing, and by one step of CLAP's fixed point.
        let jumps = [(100, 20.25), (200, 1.5), (300, 0.0), (400, 4.0 + 1.0 / (1u64 << 31) as f64)];
        let mut events: Vec<In> = jumps.iter().map(|&(at, beat)| xtransport(at, at_beat(beat))).collect();
        events.push(set(450, "k", 1.0));
        let r = run_active(
            made("noted")
                .activate(RATE, 512)
                .xtransports(&[Some(at_beat(4.0))])
                .input(&events)
                .process(Mode::Separate, &[512], &[])
                .xtransports(&[Some(at_beat(4.0))])
                .process(Mode::Separate, &[64], &[]),
        );
        let runs = processes(&r);
        let head = Host { tempo: t, beat: 4.0, bar: 3.0, num: 7, den: 8, k: 0.0 };
        let mut parts = vec![(100, head, 0.0, 2.0)];
        for (k, &(at, beat)) in jumps.iter().enumerate() {
            let end = jumps.get(k + 1).map_or(450, |next| next.0);
            parts.push((end - at, Host { beat, ..head }, 0.0, 2.0));
        }
        parts.push((62, Host { beat: jumps[3].1, k: 1.0, ..head }, 0.0, 2.0));
        assert_outputs("the jumps", &runs[0], &want_noted(&parts), 0);
        assert_outputs("the next call", &runs[1], &want_noted(&[(64, Host { k: 1.0, ..head }, 0.0, 2.0)]), 0);
    }
}
