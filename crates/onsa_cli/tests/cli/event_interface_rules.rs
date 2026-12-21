//! The generated API of the flows with an event in their head in `onsa interface` and in the notes (W7-11 U2h/t, W10-07 U1/t; spec §11.6, §11.9, §11.11, §14.2, §15.1, §18.1, §18.2; S-564, S-570, S-571, S-572, S-1087, S-560, S-1407, S-1409).
//!
//! - `onsa interface` lists `process`, `render` (and `process_inplace` where the `sample` inputs and outputs agree and the flow gives no event) of a flow with an event input or an event output with the signatures of §11.6: `events: Span[f.Event]`
//!   after `params` and before the `sample` inputs, the event output as `inout output: Span[(U32, E)]` with `-> U32`, and `frames: U32` in the place of the `sample` inputs of the `process` of a flow that gives events and has none (S-1407);
//!   `Event` and the constructors `f.Event.<input>` (`rt fn`, S-1409) of a flow with an event input; the types `Rendered` of every flow, `Out` of a struct at `sample`, `In` of two inputs at `sample`
//!   (the `Rendered` of an event output has the positions and the values, §11.6: `out: Buf[(U32, E)]`). A flow with no event is listed as it is. A flow with a derived clock in a port (`slow_first`, `wide`) has none of the functions of
//!   the border and none of `In`, `Out` and `Rendered` (W10-01 U3, S-1205): that is in `conversion_flow_commands.rs`.
//! - The event types of an exported flow are E0810 (S-572).
//! - The E0302 of the `process_inplace` of a flow with an event output says that the flow gives events (a note with the word `event`; the words are not fixed, §18.1).
//!
//! The texts are written from the spec; no expectation is taken from the output of the compiler.

use crate::test_support::sweep::{Texts, check_input_out, input_of};
use crate::test_support::{Dir, code_of, diagnostics, doc_of, notes_of, run, span_of, str_of};
use serde_json::Value;

const SOURCE: &str = "\
pub struct Pair: Default {
  l: F32,
  r: F32,
}

pub enum Mode {
  A,
  B,
}

pub flow plain(x: F32 at sample) -> F32 at sample {
  x
}

pub flow wide(x: F32 at sample) -> F32 at (sample * 2) {
  [x, x]
}

pub flow in_only(m: U32 at event) -> U32 at sample {
  m
}

pub flow in_two(a: F32 at sample, b: F32 at sample, m: U32 at event) -> F32 at sample {
  a + b
}

pub flow in_struct(x: F32 at sample, m: U32 at event) -> Pair at sample {
  Pair { l: x, r: x }
}

pub flow out_only(x: F32 at sample) -> U32 at event {
  if x > 0.5 { Some(1) } else { None }
}

pub flow out_same(x: F32 at sample) -> F32 at event {
  Some(x)
}

pub flow out_pair(x: F32 at sample) -> Pair at event {
  Some(Pair { l: x, r: x })
}

pub flow out_mode(x: F32 at sample) -> Mode at event {
  if x > 0.5 { Some(Mode.A) } else { None }
}

pub flow both(m: U32 at event) -> U32 at event {
  Some(m)
}

pub flow slow_first(x: F32 at (sample / 4), m: U32 at event) -> F32 at sample {
  0.0
}

pub flow fx(x: F32 at sample, m: U32 at event) -> F32 at sample { x }

pub flow fx_p(x: F32 at sample, g: F32 at param, m: U32 at event) -> F32 at sample { x }

pub flow syn(note: U32 at event, vel: F32 at event) -> U32 at sample { note }

pub flow gate(go: () at event) -> U32 at sample { 0 }

pub flow cfg_ev(c: U32 at init, m: U32 at event) -> U32 at sample { c + m }

pub flow tick(rate: F32 at param) -> () at event { Some(()) }

pub flow mixed(x: F32 at sample, m: U32 at event) -> U32 at event { Some(m) }
";

/// The names of the members that `onsa interface --json` lists under the flow `flow`.
fn members(doc: &Value, flow: &str) -> Vec<String> {
    let items = doc["modules"][0]["items"].as_array().expect("items");
    let item =
        items.iter().find(|i| i["kind"] == "flow" && i["name"] == flow).unwrap_or_else(|| panic!("no flow {flow}"));
    item["members"].as_array().expect("members").iter().map(|m| str_of(m, "name").to_string()).collect()
}

fn listed(doc: &Value, flow: &str, name: &str) -> bool {
    members(doc, flow).contains(&format!("{flow}.{name}"))
}

/// The names and the types of the fields of the `Rendered` listed under the flow `flow`.
fn rendered_fields(doc: &Value, flow: &str) -> Vec<(String, String)> {
    let items = doc["modules"][0]["items"].as_array().expect("items");
    let item = items.iter().find(|i| i["kind"] == "flow" && i["name"] == flow).expect("the flow");
    let name = format!("{flow}.Rendered");
    let members = item["members"].as_array().expect("members");
    let rendered = members.iter().find(|m| m["name"] == name.as_str()).unwrap_or_else(|| panic!("no {name}"));
    let fields = rendered["fields"].as_array().expect("fields");
    fields.iter().map(|f| (str_of(f, "name").to_string(), str_of(f, "ty").to_string())).collect()
}

fn interface_doc(tag: &str) -> Value {
    let d = Dir::pkg(tag);
    d.write("main.onsa", SOURCE);
    let out = run(d.root(), &["interface", "--json"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(!out.stderr.contains("internal error"), "{}", out.stderr);
    doc_of(&out)
}

const EVENT_FLOWS: [&str; 9] =
    ["in_only", "in_two", "in_struct", "out_only", "out_same", "out_pair", "out_mode", "both", "slow_first"];

/// `process` and `render` are listed for each of them but `slow_first` (a derived clock in a port: none of the three, §11.6, §11.9). `process_inplace` is listed for none: the numbers or the types of the `sample` inputs and outputs do not agree,
/// or the flow gives events.
#[test]
fn the_functions_of_the_border_are_listed_for_a_flow_with_an_event() {
    let doc = interface_doc("event_interface_border");
    for flow in EVENT_FLOWS {
        for name in ["process", "render"] {
            assert_eq!(listed(&doc, flow, name), flow != "slow_first", "{flow}.{name}: {:?}", members(&doc, flow));
        }
        assert!(!listed(&doc, flow, "process_inplace"), "{flow}.process_inplace: {:?}", members(&doc, flow));
    }
}

/// `Event` is listed for a flow with an event input and for no other (§11.6).
#[test]
fn the_event_type_is_listed_for_a_flow_with_an_event_input_only() {
    let doc = interface_doc("event_interface_event_type");
    for flow in ["in_only", "in_two", "in_struct", "both", "fx", "fx_p", "syn", "gate", "cfg_ev", "mixed"] {
        assert!(listed(&doc, flow, "Event"), "{flow}.Event: {:?}", members(&doc, flow));
    }
    for flow in ["plain", "wide", "out_only", "out_same", "out_pair", "out_mode", "tick"] {
        assert!(!listed(&doc, flow, "Event"), "{flow}.Event: {:?}", members(&doc, flow));
    }
}

/// The lines of the signatures of §11.6, each whole (the form of a line is the one of the other items: `pub rt fn` / `pub fn`, `uses {Alloc}` of `render`): the place of `events` (after `params`, before the `sample` inputs), `In` and `Out`,
/// the event output (`inout output: Span[(U32, E)]`, `-> U32`), `frames` in the place of the `sample` inputs of the `process` that gives events and has none (S-1407; `render` has `frames` after the inputs, and `cfg` before `params`),
/// and the constructors (`rt fn`, S-1409; `v: ()` for an input of `()`).
#[test]
fn the_signatures_of_the_generated_functions_are_the_ones_of_the_spec() {
    let d = Dir::pkg("event_interface_signatures");
    let ports = "use std.midi\nuse std.transport\n@export\n\
        pub flow thru(m: midi.Message at event, t: transport.Event at event) -> midi.Message at event { Some(m) }";
    d.write("main.onsa", &format!("{SOURCE}\n{ports}"));
    let out = run(d.root(), &["interface"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let lines: Vec<&str> = out.stdout.lines().map(str::trim).collect();
    let want = [
        "m: std.midi.Message at event,  // event 0",
        "t: std.transport.Event at event,  // event 1",
        "pub rt fn thru.Event.m(pos: U32, v: std.midi.Message) -> thru.Event",
        "pub rt fn thru.Event.t(pos: U32, v: std.transport.Event) -> thru.Event",
        "pub rt fn thru.process(inout s: thru.State, events: Span[thru.Event], frames: U32, inout output: Span[(U32, std.midi.Message)]) -> U32",
        "pub rt fn fx.process(inout s: fx.State, events: Span[fx.Event], input: Span[F32], inout output: Span[F32])",
        "pub rt fn fx.process_inplace(inout s: fx.State, events: Span[fx.Event], inout output: Span[F32])",
        "pub fn fx.render(events: Span[fx.Event], input: Span[F32], sample_rate: F32) -> fx.Rendered uses {Alloc}",
        "pub rt fn fx.Event.m(pos: U32, v: U32) -> fx.Event",
        "pub rt fn fx_p.process(inout s: fx_p.State, params: fx_p.Params, events: Span[fx_p.Event], input: Span[F32], inout output: Span[F32])",
        "pub rt fn fx_p.process_inplace(inout s: fx_p.State, params: fx_p.Params, events: Span[fx_p.Event], inout output: Span[F32])",
        "pub fn fx_p.render(params: fx_p.Params, events: Span[fx_p.Event], input: Span[F32], sample_rate: F32) -> fx_p.Rendered uses {Alloc}",
        "pub rt fn syn.process(inout s: syn.State, events: Span[syn.Event], inout output: Span[U32])",
        "pub fn syn.render(events: Span[syn.Event], frames: U32, sample_rate: F32) -> syn.Rendered uses {Alloc}",
        "pub rt fn syn.Event.note(pos: U32, v: U32) -> syn.Event",
        "pub rt fn syn.Event.vel(pos: U32, v: F32) -> syn.Event",
        "pub rt fn gate.Event.go(pos: U32, v: ()) -> gate.Event",
        "pub rt fn in_two.process(inout s: in_two.State, events: Span[in_two.Event], input: in_two.In, inout output: Span[F32])",
        "pub fn in_two.render(events: Span[in_two.Event], input: in_two.In, sample_rate: F32) -> in_two.Rendered uses {Alloc}",
        "pub rt fn in_struct.process(inout s: in_struct.State, events: Span[in_struct.Event], input: Span[F32], inout output: in_struct.Out)",
        "pub rt fn cfg_ev.process(inout s: cfg_ev.State, events: Span[cfg_ev.Event], inout output: Span[U32])",
        "pub fn cfg_ev.render(cfg: cfg_ev.Config, events: Span[cfg_ev.Event], frames: U32, sample_rate: F32) -> cfg_ev.Rendered uses {Alloc}",
        "pub rt fn out_only.process(inout s: out_only.State, input: Span[F32], inout output: Span[(U32, U32)]) -> U32",
        "pub fn out_only.render(input: Span[F32], sample_rate: F32) -> out_only.Rendered uses {Alloc}",
        "pub rt fn mixed.process(inout s: mixed.State, events: Span[mixed.Event], input: Span[F32], inout output: Span[(U32, U32)]) -> U32",
        // S-1407: no `sample` input and events given: `frames` is in the place of the inputs, before `output`.
        "pub rt fn tick.process(inout s: tick.State, params: tick.Params, frames: U32, inout output: Span[(U32, ())]) -> U32",
        "pub fn tick.render(params: tick.Params, frames: U32, sample_rate: F32) -> tick.Rendered uses {Alloc}",
        "pub rt fn both.process(inout s: both.State, events: Span[both.Event], frames: U32, inout output: Span[(U32, U32)]) -> U32",
        "pub fn both.render(events: Span[both.Event], frames: U32, sample_rate: F32) -> both.Rendered uses {Alloc}",
    ];
    for line in want {
        assert!(lines.contains(&line), "no line `{line}`:\n{}", out.stdout);
    }
    for flow in ["syn", "in_two", "in_struct", "cfg_ev", "out_only", "mixed", "tick", "both"] {
        let at = format!("fn {flow}.process_inplace(");
        assert!(!out.stdout.contains(&at), "`{at}` is listed:\n{}", out.stdout);
    }
}

#[test]
fn state_init_and_reset_are_listed_for_a_flow_with_an_event() {
    let doc = interface_doc("event_interface_state");
    for flow in EVENT_FLOWS {
        for name in ["State", "init", "reset"] {
            assert!(listed(&doc, flow, name), "{flow}.{name} is not listed: {:?}", members(&doc, flow));
        }
    }
}

/// `Rendered` of a flow with a `sample` output is listed, and of an event output with the positions and the values (§11.6); `Out` of a struct at `sample` and `In` of two inputs at `sample` are listed, and an event output has no `Out`.
#[test]
fn the_generated_types_are_listed_where_they_are_generated() {
    let doc = interface_doc("event_interface_types");
    for flow in ["in_only", "in_two", "in_struct"] {
        assert!(listed(&doc, flow, "Rendered"), "{flow}.Rendered: {:?}", members(&doc, flow));
    }
    for (flow, event) in
        [("out_only", "U32"), ("out_same", "F32"), ("out_pair", "Pair"), ("out_mode", "Mode"), ("both", "U32")]
    {
        let fields = rendered_fields(&doc, flow);
        assert_eq!(fields, [("out".to_string(), format!("Buf[(U32, {event})]"))], "{flow}.Rendered");
        assert!(!listed(&doc, flow, "Out"), "{flow}.Out: {:?}", members(&doc, flow));
    }
    assert!(listed(&doc, "in_struct", "Out"), "{:?}", members(&doc, "in_struct"));
    assert!(listed(&doc, "in_two", "In"), "{:?}", members(&doc, "in_two"));
    assert!(!listed(&doc, "in_only", "Out") && !listed(&doc, "in_only", "In"), "{:?}", members(&doc, "in_only"));
}

/// A flow with no event is listed with the three functions (and `process_inplace` where the types agree). A flow at `sample * N` (`wide`) is not: its functions and types are not generated (W10-01 U3, S-1205; in `conversion_flow_commands.rs`).
#[test]
fn a_flow_with_no_event_is_listed_as_it_is() {
    let doc = interface_doc("event_interface_plain");
    for name in ["State", "init", "reset", "process", "process_inplace", "render", "Rendered"] {
        assert!(listed(&doc, "plain", name), "plain.{name}: {:?}", members(&doc, "plain"));
    }
    for name in ["State", "init", "reset"] {
        assert!(listed(&doc, "wide", name), "wide.{name}: {:?}", members(&doc, "wide"));
    }
}

/// The text output has the same: the lines of `process` and `render` under a flow with an event (not `slow_first`) and the lines of the flow beside it, and no line of `process_inplace`.
#[test]
fn the_text_of_interface_has_the_same_lists() {
    let d = Dir::pkg("event_interface_text");
    d.write("main.onsa", SOURCE);
    let out = run(d.root(), &["interface"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(!out.stdout.contains("E0200") && !out.stderr.contains("internal error"), "{}{}", out.stdout, out.stderr);
    for flow in EVENT_FLOWS {
        for name in ["process", "render"] {
            let at = format!("fn {flow}.{name}(");
            assert_eq!(out.stdout.contains(&at), flow != "slow_first", "`{at}`:\n{}", out.stdout);
        }
        assert!(!out.stdout.contains(&format!("fn {flow}.process_inplace(")), "{flow}:\n{}", out.stdout);
        assert!(out.stdout.contains(&format!("fn {flow}.init(")), "no `{flow}.init`:\n{}", out.stdout);
    }
    assert!(out.stdout.contains("fn plain.process_inplace("), "{}", out.stdout);
    assert!(out.stdout.contains("fn plain.render("), "{}", out.stdout);
}

/// A flow with an event in its head and a flow with a heading that is in error: the error is the only diagnostic of `interface` (the flow with the error lists nothing it cannot know), and the flows beside it are listed as above.
#[test]
fn interface_of_a_package_with_a_heading_in_error_is_stopped_by_that_error_alone() {
    let d = Dir::pkg("event_interface_heading_error");
    d.write("main.onsa", &format!("{SOURCE}\npub flow bad(x: F32 at sample) -> Nope at event {{\n  None\n}}\n"));
    let out = run(d.root(), &["interface"]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("error[E0302]") || out.stderr.contains("error[E0302]"), "{}{}", out.stdout, out.stderr);
    assert!(!out.stdout.contains("E0200") && !out.stderr.contains("E0200"), "{}{}", out.stdout, out.stderr);
}

// ---------------------------------------------------------------- the port that the E0200 of the border is of

/// A flow with a derived clock in a port and an event in its head: the use of its `process` and of its `render` is E0810, whichever of the two ports is written first, and there is no E0200 of the border of the events
/// (§11.9: "`sample / N`・`sample * N` は E0810 である。誤りの位置は、その flow の `process`・`process_inplace`・`render` を使う所"; W10-01 U3, S-574: the border of a derived clock comes first). Before W10-01 this was an E0200 of
/// the port written first (the text had its clock, and the note of `.down~(N)` was only for a derived clock).
#[test]
fn the_use_of_a_flow_with_a_derived_clock_and_an_event_is_e0810() {
    let flows = [
        "flow k(m: U32 at event, x: F32 at (sample / 4)) -> F32 at sample {\n  0.0\n}\n",
        "flow k(x: F32 at (sample / 4), m: U32 at event) -> F32 at sample {\n  0.0\n}\n",
        "flow k(x: F32 at (sample / 4)) -> U32 at event {\n  None\n}\n",
    ];
    for flow in flows {
        for name in ["process", "render"] {
            let src = format!("{flow}\nfn u() {{\n  let _ = k.{name}\n}}\n");
            let diags = check_main(&src);
            let codes: Vec<&str> = diags.iter().map(code_of).collect();
            assert_eq!(codes, ["E0810"], "{src}\n{diags:?}");
        }
    }
}

// ---------------------------------------------------------------- the note of the E0302 of `process_inplace`

fn check_main(src: &str) -> Vec<Value> {
    let mut texts = Texts::new();
    texts.insert("main.onsa".to_string(), src.to_string());
    let out = check_input_out(&input_of("demo", &texts));
    assert!(out.code == 0 || out.code == 1, "the command ended with {}: {}\n{src}", out.code, out.stderr);
    diagnostics(&doc_of(&out)).clone()
}

/// The `process_inplace` of a flow that gives events is E0302 with a note that says so (the flow is not one whose types differ: the types of the `sample` inputs and the output of `out_same` agree as written), for each
/// shape of the output (the one value of the type of the input, a struct, an enum) and each number of inputs.
#[test]
fn the_e0302_of_a_flow_with_an_event_output_says_that_it_gives_events() {
    let flows = [
        "flow k(x: F32 at sample) -> F32 at event {\n  Some(x)\n}\n",
        "flow k(x: F32 at sample) -> Pair at event {\n  Some(Pair { l: x, r: x })\n}\n",
        "flow k(a: F32 at sample, b: F32 at sample) -> Pair at event {\n  Some(Pair { l: a, r: b })\n}\n",
        "flow k(x: F32 at sample) -> Mode at event {\n  if x > 0.5 { Some(Mode.A) } else { None }\n}\n",
        "flow k(m: F32 at event) -> F32 at event {\n  Some(m)\n}\n",
    ];
    for flow in flows {
        let src = format!(
            "struct Pair: Default {{\n  l: F32,\n  r: F32,\n}}\n\nenum Mode {{\n  A,\n  B,\n}}\n\n{flow}\nfn u() {{\n  let _ = k.process_inplace\n}}\n"
        );
        let diags = check_main(&src);
        let codes: Vec<&str> = diags.iter().map(code_of).collect();
        assert_eq!(codes, ["E0302"], "{src}\n{diags:?}");
        let notes: Vec<String> = notes_of(&diags[0]).iter().map(|n| str_of(n, "message").to_string()).collect();
        assert!(notes.iter().any(|n| n.contains("event")), "no note with `event`: {notes:?}\n{src}");
    }
}

// ---------------------------------------------------------------- the event types at the border (S-572)

/// The case file e0810_event_export_boundary_types.onsa: the event types of the flows marked `@export` (§11.11: the scalars, `()` and the std types, E0810 for the others; §14.2: the position is the type that is written). The
/// lines of the E0810 are the lines of the `//~ E0810` marks of the case file (one for each), and there is no other code.
#[test]
fn the_event_types_of_an_exported_flow_are_e0810_at_the_written_type() {
    let case = include_str!("../../../../tests/spec/flow_clock/e0810_event_export_boundary_types.onsa");
    let src: String = case
        .lines()
        .map(|l| if l.starts_with("//") && !l.contains("//~") { "" } else { l })
        .collect::<Vec<_>>()
        .join("\n");
    let want: Vec<u64> =
        case.lines().enumerate().filter(|(_, l)| l.contains("//~ E0810")).map(|(i, _)| i as u64 + 1).collect();
    let diags = check_main(&src);
    let mut got: Vec<u64> = diags.iter().filter(|d| code_of(d) == "E0810").map(|d| span_of(&d["span"]).line).collect();
    got.sort();
    assert_eq!(got, want, "{diags:?}");
    assert!(diags.iter().all(|d| code_of(d) == "E0810"), "{diags:?}");
}

// ---------------------------------------------------------------- the size and the align of `Event` (W10-07 U1+U2a fix 2/t; spec §14.2)

const EVENT_LAYOUT_SOURCE: &str = "\
pub struct Wide {
  d: F64,
  u: U8,
}

pub flow ev_f64(m: F64 at event) -> F64 at sample { 0.0 }

pub flow ev_unit(a: () at event, b: () at event) -> F64 at sample { 0.0 }

pub flow ev_unit_u8(a: () at event, b: U8 at event) -> F64 at sample { 0.0 }

pub flow ev_u8_f32(a: U8 at event, b: F32 at event) -> F64 at sample { 0.0 }

pub flow ev_wide(a: Wide at event, b: U8 at event) -> F64 at sample { 0.0 }
";

/// The `size` and the `align` of `f.Event` that `onsa interface` lists are the ones of the C struct `<p>_event` (§14.2: a `uint32_t pos`, a `uint32_t input` and a union `v` of the types of the inputs, none when all
/// the inputs are `()`; the natural alignment of C, and the size rounded up to the largest alignment): the 8 bytes of the two `U32` and then the union. One flow for each shape of the union, in one run: an `F64` (8 bytes
/// of union, align 8: 16, 8), all `()` (no union: 8, 4), `()` and `U8` (a union of 1 byte: 12, 4), `U8` and `F32` (the largest is 4 bytes: 12, 4), and a struct of `F64` and `U8` with a `U8` (the union of 16 bytes, align 8: 24, 8).
#[test]
fn the_size_and_the_align_of_the_event_are_the_ones_of_the_c_struct() {
    let d = Dir::pkg("event_interface_layout");
    d.write("main.onsa", EVENT_LAYOUT_SOURCE);
    let out = run(d.root(), &["interface", "--json"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(!out.stderr.contains("internal error"), "{}", out.stderr);
    let doc = doc_of(&out);
    let items = doc["modules"][0]["items"].as_array().expect("items");
    let want = [("ev_f64", 16, 8), ("ev_unit", 8, 4), ("ev_unit_u8", 12, 4), ("ev_u8_f32", 12, 4), ("ev_wide", 24, 8)];
    for (flow, size, align) in want {
        let item =
            items.iter().find(|i| i["kind"] == "flow" && i["name"] == flow).unwrap_or_else(|| panic!("no flow {flow}"));
        let name = format!("{flow}.Event");
        let members = item["members"].as_array().expect("members");
        let event = members.iter().find(|m| m["name"] == name.as_str()).unwrap_or_else(|| panic!("no {name}"));
        assert_eq!(event["size"].as_u64(), Some(size), "{name}: size");
        assert_eq!(event["align"].as_u64(), Some(align), "{name}: align");
    }
}
