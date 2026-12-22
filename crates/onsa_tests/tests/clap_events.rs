//! The notes, the MIDI and the transport of the CLAP wrapper at the boundary (M10-03 U1/t): the C host loads the plugin library of
//! tests/pipeline/clap_events and checks what the host sees of the events (spec 14.3 "ノートとボイス" and the event paragraphs of
//! "状態と構成", 14.2 the event columns, 11.11, 11.10; S-582, S-1465 3, S-1466, S-1476, S-1477; CLAP 1.2.10 events.h, note-ports.h
//! and process.h; what the host sees of the decisions of M10-03, items 3 to 9). Written from the spec before the implementation: the
//! expected values are worked out by hand from the spec; no value is an output of the wrapper. The meaning of each flow (the order
//! of two inputs, a reset by an event, the value of a sample output) was tried with test blocks of the language.
//!
//! The harness is `onsa_tests::clap`. The event commands and the script shared with c-sanitize are in its `events` module.
//!
//! Provisional (S-1481, OPEN; marked at their places): what a value or an event outside the ranges gives, CC 120 and 123 and the
//! table of the keys, a message that has not the form of MIDI 1.0 and an event that the host refuses. The names of the note
//! ports follow S-1469 (OPEN).
//!
//! Not written, because the spec does not say: the order of the note offs that one event with -1 gives; port_index -1 in a note off
//! or a choke; the ids of the note ports; the `flags` of an event that goes out.

use onsa_tests::clap::events::*;
use onsa_tests::clap::*;

fn run(script: Script) -> Reply {
    let r = events_bundle().run(&script.destroy());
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

// ---- the events that go out ------------------------------------------------------------------------------------

/// An event that went out: its frame, counted from the first call of the list, and its three bytes.
type Out = (usize, [u8; 3]);

/// The answer of `outevents` for calls of `chunks` frames (every call since the `outevents` before). Each event is a
/// `CLAP_EVENT_MIDI` of the core space on port 0, inside its call, in the order of the frames.
fn outs(s: &Section, chunks: &[usize]) -> Vec<Out> {
    let head: Vec<&str> = s.0[0].split(' ').collect();
    let n: usize = head[1].parse().unwrap();
    let midi_size: u32 = head[5].parse().unwrap();
    let mut starts = vec![0usize];
    for c in chunks {
        starts.push(starts.last().unwrap() + c);
    }
    let mut last = 0;
    let list: Vec<Out> = s.0[1..]
        .iter()
        .map(|line| {
            let w: Vec<&str> = line.split(' ').collect();
            let num = |k: usize| -> usize { w[k].parse().unwrap() };
            let (call, time) = (num(1), num(2));
            assert_eq!((num(3), num(4)), (0, 10), "{line}: the core space, CLAP_EVENT_MIDI");
            assert_eq!(num(5) as u32, midi_size, "{line}: the size of the header");
            assert_eq!(num(6), 0, "{line}: port_index");
            assert!(time < chunks[call], "{line}: the time is inside the call");
            let at = starts[call] + time;
            assert!(at >= last, "{line}: the events go out in the order of the frames");
            last = at;
            let byte = |k: usize| u8::from_str_radix(&w[7][2 * k..2 * k + 2], 16).unwrap();
            (at, [byte(0), byte(1), byte(2)])
        })
        .collect();
    assert_eq!(list.len(), n);
    list
}

/// The events of the one `outevents` of a reply.
fn the_outs(r: &Reply, chunks: &[usize]) -> Vec<Out> {
    outs(r.one("outevents"), chunks)
}

/// The same events, whatever the order of those of one frame (for what one event with -1 gives).
fn assert_events(what: &str, mut got: Vec<Out>, mut want: Vec<Out>) {
    got.sort_unstable();
    want.sort_unstable();
    assert_eq!(got, want, "{what}");
}

/// Long lists: the first difference, not the whole list.
fn assert_long(what: &str, got: &[Out], want: &[Out]) {
    for (k, (g, w)) in got.iter().zip(want).enumerate() {
        assert_eq!(g, w, "{what}: event {k} (frame, bytes)");
    }
    assert_eq!(got.len(), want.len(), "{what}: the number of events");
}

// ---- 1. the note ports ---------------------------------------------------------------------------------------------

#[test]
fn a_note_port_for_each_midi_input_and_one_for_a_midi_output() {
    // (flow, the names of the midi inputs in order, has a midi output). A transport input takes no port.
    let flows: [(&str, &[&str], bool); 11] = [
        ("echo", &["m"], true),
        ("two", &["a", "b"], false),
        ("transport_echo", &[], true),
        ("transport_note", &["m"], false),
        ("transports", &[], false),
        ("value_note", &["m"], true),
        ("inst", &["m"], false),
        ("gate", &["m"], false),
        ("gen", &[], true),
        ("gen2", &[], true),
        ("held", &["m"], true),
    ];
    let mut got = Vec::new();
    for chunk in flows.chunks(6) {
        let mut s = Script::new();
        for (flow, ..) in chunk {
            s = s.create(&format!("ce.{flow}")).noteports().ports();
        }
        let r = run(s);
        let ports = r.all("noteports");
        let audio = r.all("ports");
        assert_eq!((ports.len(), audio.len()), (chunk.len(), chunk.len()));
        for (p, a) in ports.iter().zip(audio) {
            got.push((p.0.clone(), a.ports()));
        }
    }
    // The names of the audio ports are not of this ticket: only how many there are.
    let audio_counts = [(0, 0), (0, 3), (0, 0), (0, 1), (0, 3), (0, 0), (0, 1), (1, 1), (0, 0), (0, 0), (0, 0)];
    for (((flow, inputs, output), (lines, (ain, aout))), (want_in, want_out)) in flows.iter().zip(got).zip(audio_counts)
    {
        assert_eq!((ain.len(), aout.len()), (want_in, want_out), "{flow}: the audio ports");
        // "noteports none": a plugin with no note port may have no clap.note-ports at all.
        if lines[0] == "noteports none" {
            assert!(inputs.is_empty() && !output, "{flow}: no clap.note-ports");
            continue;
        }
        assert_eq!(lines[0], format!("noteports {} {}", inputs.len(), *output as u32), "{flow}");
        let mut ids = Vec::new();
        for (k, line) in lines[1..].iter().enumerate() {
            let w: Vec<&str> = line.split(' ').collect();
            let (direction, index, name, supported, preferred) = if k < inputs.len() {
                // CLAP (1) and MIDI (2), MIDI preferred (S-1476 3).
                ("in", k, inputs[k], "3", "2")
            } else {
                // The name of a single output is "out" (S-1469, provisional). The output is MIDI.
                ("out", 0, "out", "2", "2")
            };
            let hex: String = name.bytes().map(|b| format!("{b:02x}")).collect();
            assert_eq!((w[1], w[2], w[6]), (direction, index.to_string().as_str(), hex.as_str()), "{flow}: {line}");
            assert_eq!((w[8], w[10]), (supported, preferred), "{flow}: {line}: the dialects");
            if direction == "in" {
                assert!(!ids.contains(&w[4]), "{flow}: {line}: the ids of the input ports are distinct");
                ids.push(w[4]);
            }
        }
    }
}

// ---- 2. the values that arrive ------------------------------------------------------------------------------------

#[test]
fn a_clap_note_becomes_a_midi_note_with_the_velocity_rounded_and_no_note_id() {
    let on_velocities: [(f64, u8); 12] = [
        (0.0, 1),
        (1.0e-300, 1),
        (0.5, 64),
        (1.0, 127),
        (-0.5, 1),
        (1.5, 127),
        (f64::NAN, 1),
        (f64::INFINITY, 127),
        (f64::NEG_INFINITY, 1),
        (0.25, 32),
        (1.0 / 127.0, 1),
        (0.999, 127),
    ];
    let off_velocities: [(f64, u8); 10] = [
        (0.0, 0),
        (1.0e-300, 0),
        (0.5, 64),
        (1.0, 127),
        (-0.5, 0),
        (1.5, 127),
        (f64::NAN, 0),
        (f64::INFINITY, 127),
        (0.25, 32),
        (0.1, 13),
    ];
    // The provisional part (S-1481 2): a velocity outside [0, 1] is brought inside, a NaN is 0 (and then 1 for a note on).
    let mut events = Vec::new();
    let mut want: Vec<Out> = Vec::new();
    for &(v, k) in &on_velocities {
        let at = events.len();
        events.push(on(at, 0, 60, v));
        want.push((at, [0x90, 60, k]));
    }
    for &(v, k) in &off_velocities {
        let at = events.len();
        events.push(off(at, 0, 60, v));
        want.push((at, [0x80, 60, k]));
    }
    // The ends of the channels and the keys; note_id is thrown away.
    for (ch, key, id) in [(0, 0, -1), (15, 127, 0), (15, 0, 5), (0, 127, i32::MAX), (7, 64, 12345)] {
        let at = events.len();
        events.push(In { note_id: id, ..on(at, ch, key, vel(100)) });
        events.push(In { note_id: id.wrapping_add(1), ..off(at, ch, key, vel(7)) });
        want.push((at, [0x90 + ch as u8, key as u8, 100]));
        want.push((at, [0x80 + ch as u8, key as u8, 7]));
    }
    let r = run(start("echo", 64).input(&events).process(Mode::Separate, &[64], &[]).outevents());
    processes(&r);
    assert_long("velocities", &the_outs(&r, &[64]), &want);
}

#[test]
fn midi_of_the_host_arrives_as_its_bytes_and_other_events_are_thrown_away() {
    let dropped = [
        In { kind: Kind::Expression, ..on(1, 0, 60, 0.5) },
        note(1, "end", 0, 10, 0.5),
        event(1, Kind::Midi2),
        event(1, Kind::Sysex),
        // Another space (S-1481 2, provisional, as the rows below).
        In { space: 1, ..on(1, 0, 61, 0.5) },
        In { space: 1, ..midi(1, [0x90, 61, 1]) },
        In { space: 0x7FFF, ..off(1, 0, 10, 0.5) },
        // Outside the range.
        on(2, 16, 60, 0.5),
        on(2, 0, 128, 0.5),
        In { port: 1, ..on(2, 0, 60, 0.5) },
        In { port: 1, ..off(2, 0, 10, 0.5) },
        In { port: 1, ..midi(2, [0x90, 60, 1]) },
        off(2, 16, 10, 0.5),
        off(2, 0, 128, 0.5),
        choke(2, 16, 10, 0.5),
        // A note on with -1 (S-1476 2).
        on(3, -1, 60, 0.5),
        on(3, 0, -1, 0.5),
        on(3, -1, -1, 0.5),
        In { port: -1, ..on(3, 0, 60, 0.5) },
    ];
    // Bytes that are a MIDI 1.0 message go through as they are.
    let through: [[u8; 3]; 8] = [
        [0x92, 0x40, 0x50],
        [0xB0, 0x7B, 0x00],
        [0xF8, 0x00, 0x00],
        [0xE0, 0x7F, 0x7F],
        [0xC5, 0x01, 0x7F],
        [0x93, 0x3C, 0x00],
        [0x80, 0x00, 0x00],
        [0xFF, 0x00, 0x00],
    ];
    // No MIDI 1.0 form: a data byte above 0x7F, a status below 0x80. It reaches the flow and does not go out (S-1481 6,
    // provisional).
    let formless: [[u8; 3]; 5] =
        [[0x90, 0x80, 0x40], [0x90, 0x40, 0x80], [0x7F, 0x00, 0x00], [0x3C, 0x40, 0x10], [0x00, 0x00, 0x00]];
    let mut events = vec![on(0, 0, 10, vel(9))];
    events.extend(dropped);
    events.extend(formless.iter().map(|&b| midi(4, b)));
    events.extend(through.iter().map(|&b| midi(5, b)));
    events.push(off(6, 0, 10, vel(3)));
    let mut want: Vec<Out> = vec![(0, [0x90, 10, 9])];
    want.extend(through.iter().map(|&b| (5, b)));
    want.push((6, [0x80, 10, 3]));
    let r = run(start("echo", 64).input(&events).process(Mode::Separate, &[8], &[]).outevents());
    processes(&r);
    assert_eq!(the_outs(&r, &[8]), want);
}

// ---- 3. the frames, the order and the blocks ---------------------------------------------------------------------

#[test]
fn the_events_keep_their_frames_and_their_order_however_the_frames_are_split_into_calls() {
    let frames = [0, 0, 0, 1, 63, 64, 64, 65, 100, 511, 512, 512, 513, 999];
    let events: Vec<In> = frames.iter().enumerate().map(|(k, &at)| on(at, 0, k as i32, vel(1))).collect();
    let want: Vec<Out> = frames.iter().enumerate().map(|(k, &at)| (at, [0x90, k as u8, 1])).collect();
    let by_64: Vec<usize> = std::iter::repeat_n(64, 15).chain([40]).collect();
    let splits: [&[usize]; 4] = [&[1000], &by_64, &[1, 62, 1, 36, 411, 1, 1, 486, 1], &[999, 1]];
    let mut s = Script::new();
    for split in splits {
        assert_eq!(split.iter().sum::<usize>(), 1000);
        s = s
            .create("ce.echo")
            .activate(48000.0, MAX_FRAMES)
            .input(&events)
            .process(Mode::Separate, split, &[])
            .outevents();
    }
    let r = run(s);
    processes(&r);
    let lists = r.all("outevents");
    assert_eq!(lists.len(), splits.len());
    for (list, split) in lists.iter().zip(splits) {
        assert_eq!(outs(list, split), want, "calls of {split:?}");
    }
}

/// `message_code` of fx.two.
fn code(kind: u32, channel: u32, key: u32, velocity: u32) -> f32 {
    (kind * 262_144 + channel * 16_384 + key * 128 + velocity) as f32
}

/// A sample output from `(first frame, value)` steps.
fn steps(frames: usize, at: &[(usize, f32)]) -> Vec<f32> {
    let mut v = 0.0f32;
    (0..frames)
        .map(|n| {
            if let Some(&(_, x)) = at.iter().find(|s| s.0 == n) {
                v = x;
            }
            v
        })
        .collect()
}

#[test]
fn two_midi_inputs_have_their_own_ports_and_the_order_of_the_list_of_the_host() {
    // order: the keys of a (base 128, the newest the lowest), 0 after a note on of b.
    let b = |mut e: In| {
        e.port = 1;
        e
    };
    let events = [
        on(1, 0, 5, vel(1)),
        b(on(1, 0, 1, vel(1))),
        b(on(10, 0, 1, vel(1))),
        on(10, 0, 7, vel(1)),
        midi(20, [0x90, 9, 1]),
        b(midi(20, [0x80, 1, 2])),
        b(midi(30, [0x90, 2, 3])),
        // Every key of port 1: only the key of b that is down. Port 0 keeps its keys.
        b(choke(40, -1, -1, 1.0)),
        // Key 7 of every channel on port 0.
        choke(50, -1, 7, 1.0),
    ];
    let r = run(start("two", 64).input(&events).process(Mode::Separate, &[64], &[]));
    let p = &processes(&r)[0];
    let a = steps(64, &[(1, code(1, 0, 5, 1)), (10, code(1, 0, 7, 1)), (20, code(1, 0, 9, 1)), (50, code(2, 0, 7, 0))]);
    let second =
        steps(64, &[(1, code(1, 0, 1, 1)), (20, code(2, 0, 1, 2)), (30, code(1, 0, 2, 3)), (40, code(2, 0, 2, 0))]);
    // The note off of key 7 on a is an event of a too, the first one after the reset at frame 30.
    let order = steps(64, &[(1, 0.0), (10, 7.0), (20, 905.0), (30, 0.0), (50, 7.0)]);
    assert_outputs("two", p, &[a, second, order], 0);
}

// ---- 4. a change of a value and a note at one frame -----------------------------------------------------------------

#[test]
fn a_note_at_the_frame_of_a_change_reads_the_new_value_in_either_order() {
    let cc = |at: usize, key: u8, v: u8| -> Out { (at, [0xB0, key, v]) };
    let want = [
        cc(5, 60, 1),
        cc(10, 61, 5),
        cc(20, 62, 7),
        cc(30, 63, 9),
        cc(30, 64, 9),
        cc(31, 65, 9),
        cc(40, 66, 12),
        cc(50, 60, 12),
        cc(55, 70, 13),
    ];
    let r = run(value_notes());
    processes(&r);
    let lists = r.all("outevents");
    assert_eq!(outs(lists[0], &[64]), want);
    assert_eq!(outs(lists[1], &VALUE_SPLIT), want, "calls of {VALUE_SPLIT:?}");
}

// ---- 5. the chokes, -1 and the table of the keys ----------------------------------------------------------------------

#[test]
fn a_choke_and_a_note_off_with_minus_one_give_a_note_off_for_each_key_that_is_down() {
    let events = [
        on(0, 0, 60, vel(1)),
        on(0, 0, 64, vel(1)),
        on(0, 3, 60, vel(1)),
        on(0, 3, 67, vel(1)),
        // A key pressed by the host's MIDI counts as one pressed by a CLAP note.
        midi(0, [0x95, 72, 100]),
        // Pressed twice: one note off.
        on(1, 0, 60, vel(2)),
        // A note on of velocity 0 releases.
        midi(2, [0x93, 67, 0]),
        off(10, 0, -1, vel(10)),
        off(11, 0, -1, vel(10)),
        off(20, -1, 60, vel(20)),
        choke(30, -1, -1, 1.0),
        choke(31, -1, -1, f64::NAN),
        // A key that is not down: a note off and a choke that name it still go through.
        choke(40, 1, 10, f64::NAN),
        off(40, 2, 11, vel(4)),
        on(45, 9, 1, vel(1)),
        on(45, 9, 2, vel(1)),
        on(45, 8, 1, vel(1)),
        choke(46, 9, -1, 1.0),
        choke(47, -1, 1, 1.0),
        off(48, -1, -1, vel(5)),
        // CC 123 and 120 do not release the table of the keys (S-1481 3, provisional).
        on(50, 6, 50, vel(1)),
        midi(51, [0xB6, 123, 0]),
        midi(51, [0xB6, 120, 0]),
        off(52, 6, -1, vel(6)),
    ];
    let want: Vec<Out> = vec![
        (0, [0x90, 60, 1]),
        (0, [0x90, 64, 1]),
        (0, [0x93, 60, 1]),
        (0, [0x93, 67, 1]),
        (0, [0x95, 72, 100]),
        (1, [0x90, 60, 2]),
        (2, [0x93, 67, 0]),
        (10, [0x80, 60, 10]),
        (10, [0x80, 64, 10]),
        (20, [0x83, 60, 20]),
        (30, [0x85, 72, 0]),
        (40, [0x81, 10, 0]),
        (40, [0x82, 11, 4]),
        (45, [0x99, 1, 1]),
        (45, [0x99, 2, 1]),
        (45, [0x98, 1, 1]),
        (46, [0x89, 1, 0]),
        (46, [0x89, 2, 0]),
        (47, [0x88, 1, 0]),
        (50, [0x96, 50, 1]),
        (51, [0xB6, 123, 0]),
        (51, [0xB6, 120, 0]),
        (52, [0x86, 50, 6]),
    ];
    let r = run(start("echo", 64).input(&events).process(Mode::Separate, &[64], &[]).outevents());
    processes(&r);
    assert_events("choke and -1", the_outs(&r, &[64]), want);
}

#[test]
fn the_keys_stay_down_from_call_to_call_and_a_reset_and_a_new_activation_release_them() {
    let all = |at: usize| off(at, -1, -1, vel(1));
    let r = run(start("echo", 64)
        .input(&[on(0, 0, 60, vel(1)), midi(0, [0x91, 40, 5])])
        .process(Mode::Separate, &[8], &[])
        .input(&[all(0)])
        .process(Mode::Separate, &[8], &[])
        .input(&[on(0, 0, 61, vel(1)), midi(0, [0x91, 41, 5])])
        .process(Mode::Separate, &[8], &[])
        .reset()
        .input(&[all(0), choke(1, -1, -1, 1.0), on(2, 0, 62, vel(1)), all(3), on(4, 0, 63, vel(1))])
        .process(Mode::Separate, &[8], &[])
        .deactivate()
        .activate(48000.0, 64)
        .input(&[all(0), on(2, 0, 64, vel(1)), all(3)])
        .process(Mode::Separate, &[8], &[])
        .outevents());
    processes(&r);
    let want: Vec<Out> = vec![
        (0, [0x90, 60, 1]),
        (0, [0x91, 40, 5]),
        (8, [0x80, 60, 1]),
        (8, [0x81, 40, 1]),
        (16, [0x90, 61, 1]),
        (16, [0x91, 41, 5]),
        // After the reset nothing is down: the two keys of the call before give no note off.
        (26, [0x90, 62, 1]),
        (27, [0x80, 62, 1]),
        (28, [0x90, 63, 1]),
        // After the new activation key 63 is not down.
        (34, [0x90, 64, 1]),
        (35, [0x80, 64, 1]),
    ];
    assert_events("the table of the keys", the_outs(&r, &[8; 5]), want);
}

// ---- 6. the transport -------------------------------------------------------------------------------------------------

const START: u8 = 1;
const CONT: u8 = 2;
const STOP: u8 = 3;

/// The control change that fx.transport_echo makes of a transport event.
fn heard(at: usize, what: u8) -> Out {
    (at, [0xB0, 20, what])
}

#[test]
fn a_change_of_the_play_state_at_the_head_of_a_call_is_one_event_at_frame_0() {
    let nobeats = Transport { flags: HAS_TEMPO | PLAYING, beats: fixed(8.0) };
    let marked = Transport { flags: playing(2.0).flags | RECORDING | LOOPING | PRE_ROLL, ..playing(2.0) };
    // (the transport of the call, what arrives). The position may jump and go back: no event.
    let calls: [(Option<Transport>, Option<u8>); 17] = [
        (None, None),
        (Some(stopped(5.0)), None),
        (Some(playing(0.0)), Some(START)),
        (Some(playing(0.5)), None),
        (Some(playing(100.0)), None),
        (Some(playing(0.0)), None),
        (Some(marked), None),
        (Some(stopped(2.0)), Some(STOP)),
        (Some(playing(4.0)), Some(CONT)),
        (None, Some(STOP)),
        // No position in beats is beat 0 (decision 7 of M10-03).
        (Some(nobeats), Some(START)),
        (Some(stopped(0.0)), Some(STOP)),
        (Some(playing(-1.0)), Some(CONT)),
        (Some(stopped(0.0)), Some(STOP)),
        (Some(Transport { flags: playing(0.0).flags, beats: 1 }), Some(CONT)),
        (Some(stopped(0.0)), Some(STOP)),
        // The mark of the pre-roll is not read.
        (Some(marked), Some(CONT)),
    ];
    let chunks = [8usize; 17];
    let transports: Vec<Option<Transport>> = calls.iter().map(|c| c.0).collect();
    let want: Vec<Out> = calls.iter().enumerate().filter_map(|(k, c)| c.1.map(|w| heard(8 * k, w))).collect();
    let r = run(start("transport_echo", 64)
        .transports(&transports)
        .process(Mode::Separate, &chunks, &[])
        .outevents()
        // Playing already at the first call of an instance, not from beat 0.
        .create("ce.transport_echo")
        .activate(48000.0, 64)
        .transports(&[Some(playing(4.0))])
        .process(Mode::Separate, &[8], &[])
        .outevents());
    processes(&r);
    let lists = r.all("outevents");
    assert_eq!(outs(lists[0], &chunks), want);
    assert_eq!(outs(lists[1], &[8]), [heard(0, CONT)], "playing at the first call");
}

#[test]
fn a_transport_event_inside_a_call_changes_the_state_at_its_frame() {
    let r = run(start("transport_echo", 64)
        .transports(&[Some(stopped(0.0))])
        .input(&[
            transport(3, playing(0.0)),
            transport(5, playing(1.0)),
            transport(7, stopped(1.0)),
            transport(9, playing(8.0)),
            transport(12, stopped(8.0)),
            transport(12, playing(0.0)),
        ])
        .process(Mode::Separate, &[16], &[])
        // The head of the next call says what the last event said: nothing.
        .transports(&[Some(playing(10.0))])
        .input(&[transport(2, stopped(10.0))])
        .process(Mode::Separate, &[16], &[])
        .process(Mode::Separate, &[16], &[])
        .transports(&[Some(playing(4.0))])
        .input(&[transport(0, playing(4.0))])
        .process(Mode::Separate, &[16], &[])
        .outevents());
    processes(&r);
    let want = [
        heard(3, START),
        heard(7, STOP),
        heard(9, CONT),
        heard(12, STOP),
        heard(12, START),
        heard(18, STOP),
        heard(48, CONT),
    ];
    assert_eq!(the_outs(&r, &[16; 4]), want);
}

#[test]
fn an_initialization_starts_from_stopped_and_every_transport_input_hears_the_change() {
    let r = run(start("transport_echo", 64)
        .transports(&[Some(playing(0.0))])
        .process(Mode::Separate, &[8], &[])
        .reset()
        .transports(&[Some(playing(4.0))])
        .process(Mode::Separate, &[8], &[])
        .reset()
        // Stopped after a reset: no STOP.
        .transports(&[Some(stopped(4.0))])
        .process(Mode::Separate, &[8], &[])
        .transports(&[Some(playing(0.0))])
        .process(Mode::Separate, &[8], &[])
        .deactivate()
        .activate(48000.0, 64)
        .transports(&[Some(playing(0.0)), Some(playing(0.0))])
        .process(Mode::Separate, &[8, 8], &[])
        .reset()
        .process(Mode::Separate, &[8], &[])
        .outevents()
        // Two transport inputs: both get the event, t1 first (the order of the declaration).
        .create("ce.transports")
        .activate(48000.0, 64)
        .transports(&[Some(playing(0.0)), Some(stopped(1.0)), Some(playing(4.0)), Some(playing(4.0))])
        .input(&[transport(28, stopped(4.0))])
        .process(Mode::Separate, &[8, 8, 8, 8], &[]));
    let runs = processes(&r);
    let want = [heard(0, START), heard(8, CONT), heard(24, START), heard(32, START)];
    assert_eq!(the_outs(&r, &[8; 7]), want);
    // The last three events of each input as digits of base 128, and the events of t1 since the last START of t2.
    let each = steps(32, &[(0, 1.0), (8, 131.0), (16, 16_770.0), (28, 49_411.0)]);
    let order = steps(32, &[(0, 0.0), (8, 3.0), (16, 386.0), (28, 49_411.0)]);
    assert_outputs("transports", &runs[runs.len() - 1], &[each.clone(), each, order], 0);
}

#[test]
fn a_change_at_the_head_of_a_call_comes_before_the_notes_at_frame_0() {
    // order: the keys, 0 at each START and CONTINUE. Inside a call the order is that of the list of the host.
    let events = [
        on(0, 0, 60, vel(1)),
        on(4, 0, 61, vel(1)),
        transport(4, stopped(1.0)),
        on(6, 0, 62, vel(1)),
        transport(6, playing(8.0)),
        transport(8, stopped(8.0)),
        transport(8, playing(0.0)),
        on(8, 0, 63, vel(1)),
        on(10, 0, 64, vel(1)),
        transport(10, stopped(9.0)),
    ];
    let r = run(start("transport_note", 64)
        .transports(&[Some(playing(0.0))])
        .input(&events)
        .process(Mode::Separate, &[16], &[])
        .transports(&[Some(playing(2.0))])
        .input(&[on(0, 0, 65, vel(1))])
        .process(Mode::Separate, &[16], &[]));
    let runs = processes(&r);
    let first = steps(16, &[(0, 60.0), (4, 7_741.0), (6, 0.0), (8, 63.0), (10, 8_128.0)]);
    assert_outputs("the first call", &runs[0], &[first], 0);
    assert_outputs("the second call", &runs[1], &[vec![65.0; 16]], 0);
}

// ---- 7. more events at one frame than the list holds -------------------------------------------------------------------

/// The k-th filler event: a control change that no other k gives (k below 2^18).
fn filler(k: usize) -> [u8; 3] {
    [0xB0 | (k >> 14) as u8, ((k >> 7) & 127) as u8, (k & 127) as u8]
}

/// Fillers at the frames of `groups` (frame, number), numbered through the call.
fn fill(groups: &[(usize, usize)]) -> Vec<In> {
    let mut events = Vec::new();
    for &(at, n) in groups {
        for _ in 0..n {
            events.push(midi(at, filler(events.len())));
        }
    }
    events
}

#[test]
fn what_does_not_fit_the_list_moves_to_the_next_frame_at_most_eight_times_in_a_call() {
    // A call of at most 64 frames: the list holds 256 events (decision 3 of M10-03). 8 moves in a call of the host; what needs
    // a ninth, or a frame past the end of the call, is thrown away (S-1477).
    // Each call: the groups of its events, and the fillers that arrive as (first number, frame, how many).
    type Case = (Vec<(usize, usize)>, Vec<(usize, usize, usize)>);
    let full = |at: usize, first: usize, moves: usize| -> Vec<(usize, usize, usize)> {
        (0..=moves).map(|m| (first + 256 * m, at + m, 256)).collect()
    };
    let mut cases: Vec<Case> = vec![
        // Even a backwards timestamp stays behind the preceding events. The 257th moves one frame.
        (vec![(10, 255), (5, 1), (10, 1)], vec![(0, 10, 256), (256, 11, 1)]),
        (vec![(5, 256)], full(5, 0, 0)),
        (vec![(5, 257)], vec![(0, 5, 256), (256, 6, 1)]),
        (vec![(5, 2304)], full(5, 0, 8)),
        // The 2305th is thrown away; the count of the call before is not carried over.
        (vec![(5, 2305)], full(5, 0, 8)),
        // What was moved comes before the events of the frame it lands on; an event of a later frame keeps its frame.
        (vec![(0, 300), (1, 230), (5, 3)], vec![(0, 0, 256), (256, 1, 256), (512, 2, 18), (530, 5, 3)]),
        // The last frame of the call of the host: nothing to move to.
        (vec![(63, 257)], vec![(0, 63, 256)]),
        (vec![(62, 522)], vec![(0, 62, 256), (256, 63, 256)]),
    ];
    // The count is of the call, not of a frame: 5 moves at frame 0 leave 3 for frame 20. The event at frame 40 is not one of
    // frame 20 and arrives.
    let mut two_frames = full(0, 0, 5);
    two_frames.extend(full(20, 1536, 3));
    two_frames.push((3072, 40, 1));
    cases.push((vec![(0, 1536), (20, 1536), (40, 1)], two_frames));
    // Many events at many frames are no move: all arrive at their frames.
    let scattered: Vec<(usize, usize)> = (0..64).map(|at| (at, 40)).collect();
    cases.push((scattered.clone(), scattered.iter().map(|&(at, n)| (40 * at, at, n)).collect()));
    // Ten frames with exactly 256 events each, then 2304 at one frame: the ten lists are full and nothing moved.
    let mut groups: Vec<(usize, usize)> = (0..10).map(|at| (at, 256)).collect();
    groups.push((20, 2304));
    let mut arrive: Vec<(usize, usize, usize)> = (0..10).map(|at| (256 * at, at, 256)).collect();
    arrive.extend(full(20, 2560, 8));
    cases.push((groups, arrive));

    let mut s = start("echo", 64);
    for (groups, _) in &cases {
        s = s.input(&fill(groups)).process(Mode::Separate, &[64], &[]).outevents();
    }
    let r = run(s);
    processes(&r);
    let lists = r.all("outevents");
    assert_eq!(lists.len(), cases.len());
    for (k, (list, (_, arrive))) in lists.iter().zip(&cases).enumerate() {
        let want: Vec<Out> =
            arrive.iter().flat_map(|&(first, at, n)| (first..first + n).map(move |i| (at, filler(i)))).collect();
        assert_long(&format!("call {k}"), &outs(list, &[64]), &want);
    }
}

/// Note ons for the first `n` keys (channel k / 128, key k % 128), 32 at a frame.
fn press(n: usize) -> Vec<In> {
    (0..n).map(|k| on(k / 32, (k / 128) as i32, (k % 128) as i32, vel(1))).collect()
}

fn released(k: usize) -> [u8; 3] {
    [0x80 | (k / 128) as u8, (k % 128) as u8, 0]
}

#[test]
fn the_note_offs_of_minus_one_move_on_and_an_event_thrown_away_changes_no_key() {
    let all = choke(0, -1, -1, 1.0);
    let last_frame_full = |then: In| {
        let mut e = fill(&[(63, 256)]);
        e.push(then);
        e
    };
    let inputs: Vec<Vec<In>> = vec![
        press(2048),
        // All the keys of all the channels, with the smallest list: 256 at each of the frames 0 to 7.
        vec![all],
        vec![all],
        press(300),
        // The note on after the choke comes after all its note offs.
        vec![choke(10, -1, -1, 1.0), on(10, 0, 5, vel(1))],
        vec![all],
        // The note on is thrown away, so key 9 of channel 2 is not down.
        last_frame_full(on(63, 2, 9, vel(1))),
        vec![all],
        vec![on(0, 1, 1, vel(1))],
        // The note off is thrown away, so key 1 of channel 1 is still down.
        last_frame_full(off(63, 1, 1, vel(1))),
        vec![all],
    ];
    let mut s = start("echo", 64);
    for e in &inputs {
        s = s.input(e).process(Mode::Separate, &[64], &[]).outevents();
    }
    let r = run(s);
    processes(&r);
    let lists: Vec<Vec<Out>> = r.all("outevents").iter().map(|l| outs(l, &[64])).collect();
    assert_eq!(lists.len(), inputs.len());
    assert_eq!(lists[0].len(), 2048, "every note on arrives");
    for m in 0..8 {
        assert_eq!(lists[1].iter().filter(|e| e.0 == m).count(), 256, "the note offs at frame {m}");
    }
    let mut got: Vec<[u8; 3]> = lists[1].iter().map(|e| e.1).collect();
    got.sort_unstable();
    let mut want: Vec<[u8; 3]> = (0..2048).map(released).collect();
    want.sort_unstable();
    assert!(got == want, "one note off for each of the 2048 keys");
    assert_eq!(lists[2], [], "no key is down after them");
    assert_eq!(lists[4].len(), 301);
    assert_eq!(lists[4].iter().filter(|e| e.0 == 10).count(), 256);
    assert_eq!(lists[4][300], (11, [0x90, 5, 1]), "the note on comes last");
    let mut got: Vec<[u8; 3]> = lists[4][..300].iter().map(|e| e.1).collect();
    got.sort_unstable();
    let mut want: Vec<[u8; 3]> = (0..300).map(released).collect();
    want.sort_unstable();
    assert!(got == want, "one note off for each of the 300 keys");
    assert_eq!(lists[5], [(0, [0x80, 5, 0])]);
    assert_eq!(lists[6].len(), 256);
    assert_eq!(lists[7], [], "a note on that was thrown away");
    assert_eq!(lists[9].len(), 256);
    assert_eq!(lists[10], [(0, [0x81, 1, 0])], "a note off that was thrown away");
}

// ---- 8. the events that go out -------------------------------------------------------------------------------------

/// The message that fx.gen and the inner flow of fx.gen2 make of their count.
fn counted(channel: u8, n: usize) -> [u8; 3] {
    [0xB0 | channel, ((n / 128) % 128) as u8, (n % 128) as u8]
}

#[test]
fn the_events_of_a_flow_go_out_at_their_frames_also_in_long_blocks_and_to_a_list_that_refuses() {
    // gen: one event at each frame; gen2: two. A call longer than 4096 frames.
    let gen_want: Vec<Out> = (0..8292).map(|p| (p, counted(0, p + 1))).collect();
    let gen2_want: Vec<Out> =
        (0..5000).flat_map(|p| [(p, counted(1, 2 * p + 1)), (p, counted(1, 2 * p + 2))]).collect();
    // held: the velocity of the last message at each frame.
    let held_events = [on(100, 0, 1, vel(9)), on(100, 0, 1, vel(11)), off(4096, 0, 1, vel(5)), on(6000, 0, 2, vel(33))];
    let held = |p: usize| match p {
        0..100 => 0u8,
        100..4096 => 11,
        4096..6000 => 5,
        _ => 33,
    };
    let held_want: Vec<Out> = (0..8192).map(|p| (p, [0xB0, 3, held(p)])).collect();
    // 300 events at frame 10 with a list of 256: frame 10 sees the 256th, the frames after it see the last.
    let mut many: Vec<In> = (0..300).map(|_| on(10, 0, 1, vel(1))).collect();
    many[255] = on(10, 0, 1, vel(2));
    many[299] = on(10, 0, 1, vel(3));
    let many_want: Vec<Out> = (0..16)
        .map(|p| {
            (
                p,
                [
                    0xB0,
                    3,
                    if p < 10 {
                        0
                    } else if p == 10 {
                        2
                    } else {
                        3
                    },
                ],
            )
        })
        .collect();
    let r = run(start("gen", 8192)
        .cmd("process separate 1 8192")
        .process(Mode::Separate, &[100], &[])
        .outevents()
        .create("ce.gen2")
        .activate(48000.0, 8192)
        .cmd("process separate 1 5000")
        .outevents()
        .create("ce.held")
        .activate(48000.0, 8192)
        .input(&held_events)
        .cmd("process separate 1 8192")
        .outevents()
        .create("ce.held")
        .activate(48000.0, 64)
        .input(&many)
        .process(Mode::Separate, &[16], &[])
        .outevents());
    processes(&r);
    let lists = r.all("outevents");
    assert_long("gen", &outs(lists[0], &[8192, 100]), &gen_want);
    assert_long("gen2", &outs(lists[1], &[5000]), &gen2_want);
    assert_long("held", &outs(lists[2], &[8192]), &held_want);
    assert_eq!(outs(lists[3], &[16]), many_want, "held with more events than the list holds");

    // An event that the host's list refuses is not sent again and stops nothing (S-1481 6, provisional).
    let six: Vec<In> = (0..6).map(|k| on(k, 0, k as i32, vel(1))).collect();
    let r = run(start("echo", 64)
        .outlist("refuse")
        .input(&six)
        .process(Mode::Separate, &[8], &[])
        .outevents()
        .outlist("alternate")
        .input(&six)
        .process(Mode::Separate, &[8], &[])
        .outevents()
        .outlist("accept")
        .input(&six)
        .process(Mode::Separate, &[8], &[])
        .outevents());
    processes(&r);
    let lists = r.all("outevents");
    let want: Vec<Out> = (0..6).map(|k| (k, [0x90, k as u8, 1])).collect();
    assert_eq!(outs(lists[0], &[8]), [], "a list that refuses every event");
    assert_eq!(outs(lists[1], &[8]), [want[0], want[2], want[4]], "a list that refuses every other event");
    assert_eq!(outs(lists[2], &[8]), want);
}

// ---- 9. no audio input ---------------------------------------------------------------------------------------------

#[test]
fn an_instrument_with_no_audio_input_and_an_effect_with_a_note_input_change_at_the_frames_of_the_notes() {
    // inst: key * 128 + velocity, the velocity 0 after a note off.
    let events = [
        on(0, 0, 60, vel(100)),
        off(10, 0, 60, vel(9)),
        on(10, 0, 62, vel(50)),
        midi(20, [0xB0, 1, 2]),
        on(63, 0, 64, vel(1)),
        off(100, 0, 64, vel(1)),
    ];
    let want = steps(128, &[(0, 7780.0), (10, 7986.0), (63, 8193.0), (100, 8192.0)]);
    // gate: the input while a note is on. Compared from frame 200: the first 2 ms after an initialization are faded in (14.3).
    let x = signal(1003, 1024);
    let notes = [on(300, 0, 60, vel(1)), off(500, 0, 60, vel(1)), on(700, 0, 61, vel(1))];
    let open = |n: usize| if (300..500).contains(&n) || n >= 700 { 1.0f32 } else { 0.0 };
    let gate_want: Vec<f32> = x.iter().enumerate().map(|(n, &x)| x * open(n)).collect();
    let r = run(start("inst", 128)
        .input(&events)
        .process(Mode::Separate, &[128], &[])
        .create("ce.inst")
        .activate(48000.0, 128)
        .input(&events)
        .process(Mode::Separate, &[1, 9, 1, 9, 43, 1, 36, 28], &[])
        .create("ce.gate")
        .activate(48000.0, MAX_FRAMES)
        .input(&notes)
        .process(Mode::Separate, &[1024], std::slice::from_ref(&x)));
    let runs = processes(&r);
    assert_outputs("inst", &runs[0], std::slice::from_ref(&want), 0);
    assert_outputs("inst, split", &runs[1], std::slice::from_ref(&want), 0);
    assert_outputs("gate", &runs[2], &[gate_want], 200);
}
