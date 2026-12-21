//! The CLAP wrapper at the boundary (M10-01 U1/t): a C host loads the plugin library built from the CLAP target of
//! tests/pipeline/clap_audio and clap_meta, and checks what the spec fixes of what the host sees (spec 14.3 "プラグイン", 14.2, 11.6,
//! 15.3 `[[plugin]]`, 13.4; S-580, S-583, S-576). The harness is `onsa_tests::clap`; the commands and the answers are the head of
//! `clap_host.c`. The interpreter gives the expected samples. The latencies are worked out by hand from 11.6 and the strings
//! come from the manifests.
//!
//! What the spec fixes and is checked here (the number of the case is the order of the work ticket):
//! 1. a wrapper gives the output of the flow, bit for bit, for each shape: mono, stereo, a stereo main port with a mono sidechain, a struct
//!    output (a stereo field and a mono one), no input, a bulk delay line. The channels have their own coefficients and inputs.
//! 2. the output does not depend on how the frames are split into calls, and a buffer that is both the input and the output gives the same
//!    output as two (14.2; only for the ports the wrapper names as a pair).
//! 3. `reset` gives the first output again; `deactivate`, then `activate` at another sample rate, starts from the beginning at that rate.
//! 4. two instances that run by turns each give what one alone gives.
//! 5. the latency is 0 without a declaration and `samples +| U32.trunc_sat(seconds * sample_rate)` (F32 product, saturating sum) at the
//!    rate of the activation; `clap_host_latency.changed` follows a change of that value (11.6, 14.3); the tail is infinite.
//! 6. the ports: their number, names, channels, the main one, the pairs of the same buffer (S-1469, provisional).
//! 7. the descriptors: the rows of `[[plugin]]` in the order of the manifest with the strings byte for byte, the feature of the category,
//!    NULL for an id that is not a row.
//! 8. an `@export` flow that no row names does not matter; two rows can name one flow.
//! 9. a panic of the `sample` stage: that call gives all zeros (§9.2), and the status is `CLAP_PROCESS_CONTINUE`; after the host's `reset` the
//!    plugin is whole again.
//!
//! Not written, because the spec does not say: the first `changed` of an instance (does the latency before the first `activate` count as
//! 0?); the calls between a panic and the host's `reset` (§14.3 has the wrapper reset on its own, M10-03; a wrapper of M10-01 stays
//! silent); the `port_type` and the other fields of the descriptors (url, description); the tail of a plugin that is not activated.

use onsa_tests::clap::*;

fn all_activated(r: &Reply) {
    let activations = r.all("activate");
    assert!(!activations.is_empty());
    for s in activations {
        assert_eq!(s.0[0], "activate 1", "activate gave false");
    }
}

/// A flow of tests/pipeline/clap_audio run on its own: create, activate, process in `chunks`, destroy.
fn run_flow(flow: &str, mode: Mode, chunks: &[usize], rate: f32, x: &[Vec<f32>]) -> Processed {
    let s = shape(flow);
    let r =
        audio().run(&Script::new().create(s.id).activate(rate as f64, MAX_FRAMES).process(mode, chunks, x).destroy());
    assert_eq!(r.instances().len(), 1, "create_plugin of {} gave NULL", s.id);
    all_activated(&r);
    let p = r.one("process").processed();
    assert_eq!(p.statuses, vec![CONTINUE; chunks.len()], "{flow}: the status of each call");
    p
}

fn matches_the_flow(flow: &str) {
    let s = shape(flow);
    let x = inputs(s, MAX_FRAMES, 1);
    let p = run_flow(flow, Mode::Separate, &[MAX_FRAMES], 48000.0, &x);
    assert_outputs(flow, &p, &interpret(flow, 48000.0, MAX_FRAMES, &x), COMPARE_FROM);
}

// ---- 1. the shapes ------------------------------------------------------------------------------------

#[test]
fn a_mono_plugin_gives_the_output_of_the_flow() {
    matches_the_flow("mono");
}

#[test]
fn a_stereo_plugin_keeps_the_left_and_the_right_channel_apart() {
    matches_the_flow("stereo");
}

#[test]
fn a_sidechain_port_is_read_as_the_second_input() {
    matches_the_flow("side");
}

#[test]
fn a_struct_output_is_one_port_for_each_field() {
    matches_the_flow("two");
}

#[test]
fn a_plugin_without_an_input_gives_the_output_of_the_flow() {
    matches_the_flow("gen");
}

#[test]
fn a_flow_with_a_bulk_delay_line_gives_the_output_of_the_flow() {
    matches_the_flow("echo");
}

// ---- 2. the blocks and the buffers ---------------------------------------------------------------------

#[test]
fn the_output_does_not_depend_on_how_the_frames_are_split_into_calls() {
    let sixty_fours: Vec<usize> = std::iter::repeat_n(64, 33).chain([8]).collect();
    let splits: [&[usize]; 4] = [&[1, 7, 64, 2048], &[2048, 64, 7, 1], &[7, 1, 2048, 64], &sixty_fours];
    for flow in ["mono", "side", "two", "echo", "gen"] {
        let s = shape(flow);
        let x = inputs(s, 2120, 2);
        let want = interpret(flow, 48000.0, 2120, &x);
        for split in splits {
            assert_eq!(split.iter().sum::<usize>(), 2120);
            let p = run_flow(flow, Mode::Separate, split, 48000.0, &x);
            assert_outputs(&format!("{flow} {split:?}"), &p, &want, COMPARE_FROM);
        }
    }
}

#[test]
fn a_buffer_that_is_the_input_and_the_output_gives_the_same_output() {
    for flow in ["mono", "stereo", "side", "two", "echo", "gen"] {
        let s = shape(flow);
        let x = inputs(s, 2120, 3);
        let p = run_flow(flow, Mode::InPlace, &[1, 7, 64, 2048], 48000.0, &x);
        // The host gives one buffer only to the pair that the port names (S-1469, provisional: the first input and the first output when
        // they have the same channels), so what it aliased is what the wrapper offered.
        let (ins, _) = provisional_ports(s);
        let offered: Vec<(usize, usize)> =
            ins.iter().enumerate().filter(|(_, p)| p.pair.is_some()).map(|(i, _)| (i, 0)).collect();
        assert_eq!(p.aliased, offered, "{flow}: the ports that got one buffer");
        assert_outputs(flow, &p, &interpret(flow, 48000.0, 2120, &x), COMPARE_FROM);
    }
}

// ---- 3. reset and a new activation ---------------------------------------------------------------------

#[test]
fn reset_gives_the_first_output_again() {
    for flow in ["mono", "echo", "two"] {
        let s = shape(flow);
        let x = inputs(s, 300, 4);
        let r = audio().run(&Script::reset_run(s.id, &x).destroy());
        all_activated(&r);
        let want = interpret(flow, 48000.0, 300, &x);
        let runs = r.all("process");
        assert_eq!(runs.len(), 2);
        for (k, run) in runs.iter().enumerate() {
            let p = run.processed();
            assert_eq!(p.statuses.len(), if k == 0 { 1 } else { 2 });
            assert_outputs(&format!("{flow} run {k}"), &p, &want, COMPARE_FROM);
        }
    }
}

#[test]
fn a_new_activation_starts_from_the_beginning_at_its_own_sample_rate() {
    // rate: y = x sample_rate + 0.5 y[-1]. 0.5 at 48000 and at 44100 is 24000 and 22050 for the first frame (the interpreter is held to these by
    // the_interpreter_agrees_with_values_worked_out_by_hand).
    let s = shape("rate");
    let (x1, x2) = (inputs(s, 512, 5), inputs(s, 512, 6));
    let r = audio().run(
        &Script::new()
            .create(s.id)
            .activate(48000.0, MAX_FRAMES)
            .process(Mode::Separate, &[512], &x1)
            .deactivate()
            .activate(44100.0, MAX_FRAMES)
            .process(Mode::Separate, &[200, 312], &x2)
            .destroy(),
    );
    all_activated(&r);
    let runs = r.all("process");
    assert_outputs("rate at 48000", &runs[0].processed(), &interpret("rate", 48000.0, 512, &x1), COMPARE_FROM);
    assert_outputs("rate at 44100", &runs[1].processed(), &interpret("rate", 44100.0, 512, &x2), COMPARE_FROM);
    // The bulk area is made again by the activation: the delay line of the first run is not in the second.
    let s = shape("echo");
    let x = inputs(s, 300, 7);
    let r = audio().run(
        &Script::new()
            .create(s.id)
            .activate(48000.0, MAX_FRAMES)
            .process(Mode::Separate, &[300], &x)
            .reactivate_run(&x)
            .destroy(),
    );
    let want = interpret("echo", 48000.0, 300, &x);
    all_activated(&r);
    let runs = r.all("process");
    assert_eq!(runs.len(), 2);
    for (k, run) in runs.iter().enumerate() {
        assert_outputs(&format!("echo activation {k}"), &run.processed(), &want, COMPARE_FROM);
    }
}

// ---- 4. two instances ------------------------------------------------------------------------------------

#[test]
fn two_instances_that_run_by_turns_each_give_what_one_alone_gives() {
    // Two rows of one flow (ca.mono, ca.mono-again) and another flow, three instances, one call each in turn.
    let ids = ["ca.mono", "ca.mono-again", "ca.stereo"];
    let flows = ["mono", "mono", "stereo"];
    let chunks = [64usize, 7, 1, 2048, 5];
    let total: usize = chunks.iter().sum();
    let xs: Vec<Vec<Vec<f32>>> =
        flows.iter().enumerate().map(|(k, f)| inputs(shape(f), total, 20 + k as u32)).collect();
    let mut s = Script::new();
    for id in ids {
        s = s.create(id);
    }
    for k in 0..ids.len() {
        s = s.select(k).activate(48000.0, MAX_FRAMES);
    }
    let mut at = 0;
    for n in chunks {
        for (k, x) in xs.iter().enumerate() {
            let part: Vec<Vec<f32>> = x.iter().map(|row| row[at..at + n].to_vec()).collect();
            s = s.select(k).process(Mode::Separate, &[n], &part);
        }
        at += n;
    }
    let r = audio().run(&s);
    assert_eq!(r.instances().len(), 3);
    all_activated(&r);
    let calls = r.all("process");
    assert_eq!(calls.len(), chunks.len() * 3);
    for k in 0..ids.len() {
        let mut got: Vec<Vec<u32>> = vec![Vec::new(); shape(flows[k]).out_channels()];
        for round in 0..chunks.len() {
            let p = calls[round * 3 + k].processed();
            assert_eq!(p.statuses, vec![CONTINUE]);
            for (g, o) in got.iter_mut().zip(p.outs) {
                g.extend(o);
            }
        }
        let want = interpret(flows[k], 48000.0, total, &xs[k]);
        for (c, (g, w)) in got.iter().zip(&want).enumerate() {
            assert_same(&format!("instance {k} ({}) channel {c}", ids[k]), g, w, COMPARE_FROM);
        }
    }
}

// ---- 5. latency and tail -------------------------------------------------------------------------------

#[test]
fn the_latency_is_the_declared_one_at_the_rate_of_the_activation_and_the_tail_is_infinite() {
    // 11.6: no declaration is 0; the others are samples +| U32.trunc_sat(seconds * sample_rate), the product in F32 (0.01 gives 480 and 441,
    // not the 479 and 440 of F64), the sum saturating (4294967290 + 480 is U32::MAX).
    for m in META {
        let r = meta().run(
            &Script::new()
                .create(m.id)
                .activate(48000.0, 64)
                .latency()
                .tail()
                .deactivate()
                .activate(48000.0, 64)
                .latency()
                .deactivate()
                .activate(44100.0, 64)
                .latency()
                .destroy(),
        );
        assert_eq!(r.instances().len(), 1, "{}", m.id);
        all_activated(&r);
        let l: Vec<(u32, u32)> = r.all("latency").iter().map(|s| s.latency()).collect();
        let values: Vec<u32> = l.iter().map(|x| x.0).collect();
        assert_eq!(values, vec![m.latency_48000, m.latency_48000, m.latency_44100], "{}: latency.get", m.id);
        // changed follows the value: not again for the same rate, once for a value that is not the one before. (How many it made before the
        // first read is not written: it is not asserted.)
        assert_eq!(l[1].1, l[0].1, "{}: the same value is not a change", m.id);
        assert_eq!(
            l[2].1,
            l[1].1 + (m.latency_48000 != m.latency_44100) as u32,
            "{}: changed after the rate changed",
            m.id
        );
        // 14.3: the tail is reported as infinite (clap_plugin_tail: INT32_MAX or more).
        assert!(r.one("tail").tail() >= INFINITE_TAIL, "{}: tail", m.id);
    }
}

// ---- 6. the ports ----------------------------------------------------------------------------------------

#[test]
fn the_ports_are_the_inputs_and_the_outputs_of_the_flow() {
    // 14.3: one input port for each sample input (the first is the main one, the others are sidechains) and, for the output, one port for
    // a single value and one for each field of a struct. The channels are 1 for a scalar and 2 for [F32; 2]. The names, the ids and the pairs
    // are S-1469's provisional ones (provisional_ports).
    for s in SHAPES {
        let r = audio().run(&Script::new().create(s.id).ports().destroy());
        assert_eq!(r.instances().len(), 1, "{}", s.id);
        let (ins, outs) = r.one("ports").ports();
        let (want_ins, want_outs) = provisional_ports(s);
        for (what, got, want) in [("input", &ins, &want_ins), ("output", &outs, &want_outs)] {
            assert_eq!(got.len(), want.len(), "{} {what} ports", s.flow);
            for (k, (g, w)) in got.iter().zip(want).enumerate() {
                let at = format!("{} {what} port {k}", s.flow);
                assert_eq!(g.channels, w.channels, "{at}: channels");
                assert_eq!(g.flags & 1 == 1, w.main, "{at}: the main flag (CLAP_AUDIO_PORT_IS_MAIN)");
                assert_eq!(g.name, w.name.as_bytes(), "{at}: name");
                assert_eq!(g.id, k as u32, "{at}: id");
                assert_eq!(g.pair, w.pair, "{at}: in_place_pair");
            }
        }
    }
}

// ---- 7. the descriptors ----------------------------------------------------------------------------------

#[test]
fn the_descriptors_are_the_rows_of_the_manifest_byte_for_byte() {
    // Five rows. The name and the vendor have a quote, a backslash, the trigraphs of C (one at the end of a string), a tab, a newline, Japanese
    // and a character outside the BMP, and are given through as they are (S-1470). A row is a descriptor in the order of the manifest; the
    // features are the one word of the category (instrument, audio-effect for effect, note-effect: S-1461, plugin-features.h).
    let r = meta().run(&Script::new().descs().create("ex.meta.none").create(META[1].id).destroy());
    let counted = r.one("count");
    assert_eq!(counted.0[0], format!("count {}", META.len()));
    let descs = counted.descs();
    assert_eq!(descs.len(), META.len());
    for (k, (d, m)) in descs.iter().zip(META).enumerate() {
        assert!(d.clap_major >= 1, "row {k}: clap_version");
        assert_eq!(d.id.as_deref(), Some(m.id.as_bytes()), "row {k}: id");
        assert_eq!(d.name.as_deref(), Some(m.name.as_bytes()), "row {k}: name");
        assert_eq!(d.vendor.as_deref(), Some(m.vendor.as_bytes()), "row {k}: vendor");
        assert_eq!(d.version.as_deref(), Some(m.version.as_bytes()), "row {k}: version");
        assert_eq!(
            d.features,
            vec![m.feature.as_bytes().to_vec()],
            "row {k}: the features are the word of the category only"
        );
    }
    // create_plugin gives NULL for an id that no row has, and the plugin of a row has that row's descriptor.
    assert_eq!(r.all("null").len(), 1, "create_plugin of an id that is not a row");
    assert_eq!(r.instances(), vec![META[1].id.as_bytes().to_vec()], "the descriptor of the created plugin");
}

// ---- 8. the exports no row names, and the rows that name one flow ------------------------------------------

#[test]
fn an_incompatible_host_cannot_create_a_known_plugin() {
    let r = audio().run(&Script::new().create_old("ca.mono").create("ca.mono"));
    r.one("null");
    r.one("instance");
}

#[test]
fn an_export_that_no_row_names_is_no_plugin_and_two_rows_can_name_one_flow() {
    // fx.spare has an F64 input and an @param and is @export, and no [[plugin]] names it: the package builds, it is not in the factory,
    // and the rows that exist are all there. ca.mono and ca.mono-again are two rows of the flow fx.mono: two descriptors, and two plugins
    // that each give the output of the flow.
    let s = shape("mono");
    let x = inputs(s, 600, 9);
    let r = audio().run(
        &Script::new()
            .descs()
            .create("ca.spare")
            .create("spare")
            .create("ca.mono")
            .create("ca.mono-again")
            .select(0)
            .activate(48000.0, MAX_FRAMES)
            .select(1)
            .activate(48000.0, MAX_FRAMES)
            .select(0)
            .process(Mode::Separate, &[600], &x)
            .select(1)
            .process(Mode::Separate, &[600], &x)
            .destroy(),
    );
    all_activated(&r);
    assert_eq!(r.all("null").len(), 2, "no plugin for an export that is not named");
    let descs = r.one("count").descs();
    let ids: Vec<Vec<u8>> = descs.iter().map(|d| d.id.clone().unwrap()).collect();
    let want_ids: Vec<Vec<u8>> = AUDIO_IDS.iter().map(|i| i.as_bytes().to_vec()).collect();
    assert_eq!(ids, want_ids, "the plugins are the rows of the manifest, in order");
    assert_ne!(descs[0].name, descs[8].name, "the two rows of one flow are two descriptors");
    let want = interpret("mono", 48000.0, 600, &x);
    let runs = r.all("process");
    assert_eq!(runs.len(), 2);
    for (k, run) in runs.iter().enumerate() {
        assert_outputs(&format!("row {k} of mono"), &run.processed(), &want, COMPARE_FROM);
    }
}

// ---- 9. a panic -------------------------------------------------------------------------------------------

#[test]
fn a_panic_of_the_sample_stage_zeroes_the_call_and_the_host_reset_brings_the_sound_back() {
    // boom: y = t[trunc x] + 0.5 y[-1], t = [1, 2, 4, 8]. 9.0 indexes out of the array: the second call panics at its frame 5, so all 8 of its
    // frames are 0 (§9.2, §11.6: the frames done before the panic too), and the status is CLAP_PROCESS_CONTINUE as for every call (the host is
    // not told of an error). The call after the host's reset starts from the state of init: it equals the first.
    let ok = vec![0.0f32, 1.0, 2.0, 3.0, 0.0, 1.0, 2.0, 3.0];
    let bad = vec![1.0f32, 2.0, 3.0, 0.0, 1.0, 9.0, 2.0, 3.0];
    let r = audio().run(
        &Script::new()
            .create("ca.boom")
            .activate(48000.0, 64)
            .process(Mode::Separate, &[8], std::slice::from_ref(&ok))
            .process(Mode::Separate, &[8], &[bad])
            .reset()
            .process(Mode::Separate, &[8], std::slice::from_ref(&ok))
            .destroy(),
    );
    all_activated(&r);
    let runs: Vec<Processed> = r.all("process").iter().map(|s| s.processed()).collect();
    assert_eq!(runs.len(), 3);
    let want = interpret("boom", 48000.0, 8, &[ok]);
    for p in &runs {
        assert_eq!(p.statuses, vec![CONTINUE], "the status of a call, a panic or not");
    }
    assert_outputs("before the panic", &runs[0], &want, COMPARE_FROM);
    assert_eq!(runs[1].outs, vec![vec![0u32; 8]], "the call that panicked gives zeros in all its frames");
    assert_outputs("after the host reset", &runs[2], &want, COMPARE_FROM);
}

// ---- the interpreter ---------------------------------------------------------------------------------------------

#[test]
fn the_interpreter_agrees_with_values_worked_out_by_hand() {
    // Worked out from the bodies of tests/pipeline/clap_audio/fx.onsa with exact binary fractions (the same values are asserted by a test
    // block of the language that was run with `onsa test` before this test was written).
    let m = |f: &str, rate: f32, x: Vec<Vec<f32>>| interpret(f, rate, x.first().map_or(2, |c| c.len()), &x);
    assert_eq!(m("mono", 48000.0, vec![vec![1.0, 0.0, 0.0, 2.0]]), vec![vec![0.75, 0.375, 0.1875, 1.59375]]);
    assert_eq!(
        m("stereo", 48000.0, vec![vec![1.0, 0.0, 0.0], vec![0.0, 1.0, 0.0]]),
        vec![vec![0.75, 0.09375, 0.01171875], vec![0.0625, 0.484375, -0.12109375]]
    );
    assert_eq!(
        m("side", 48000.0, vec![vec![1.0, 1.0], vec![2.0, 2.0], vec![2.0, 0.0]]),
        vec![vec![0.5, 0.5625], vec![2.25, 2.21875]]
    );
    assert_eq!(
        m("two", 48000.0, vec![vec![1.0, 2.0], vec![4.0, 8.0]]),
        vec![vec![1.0, 2.25], vec![1.0, 1.75], vec![4.0, 16.0]]
    );
    assert_eq!(m("rate", 48000.0, vec![vec![0.5, 0.0]]), vec![vec![24000.0, 12000.0]]);
    assert_eq!(m("rate", 44100.0, vec![vec![0.5, 0.0]]), vec![vec![22050.0, 11025.0]]);
    assert_eq!(m("boom", 48000.0, vec![vec![0.0, 1.0, 2.0, 3.0]]), vec![vec![1.0, 2.5, 5.25, 10.625]]);
    let mut echo_in = vec![0.0f32; 34];
    (echo_in[0], echo_in[32]) = (1.0, 2.0);
    let e = m("echo", 48000.0, vec![echo_in]);
    assert_eq!((e[0][0], e[0][31], e[0][32], e[0][33]), (0.5, 0.0, 1.5, 0.0));
    assert_eq!(interpret("gen", 48000.0, 1, &[])[0][0], -0.49);
}
