//! The C API of the flows with events (W10-07 U3b/t; spec §14.2, §11.11; S-570, S-571, S-587, S-1408), by hand from the text: the fields are the names of the inputs and an input of `()` has none (all of
//! `()` and there is no `v`), `<P>_EV_<NAME>` numbers the inputs in the declaration order, A is 0 for an output at an input event, 1 at `sample` and the product of the `.up~` ratios on the path (4; 4 * 2).

use std::process::Command;

use crate::package_header_files::{SRC_TARGET, built, manifest, package};

const SOURCE: &str = r##"use std.midi
use std.transport

@export
pub flow notes(m: midi.Message at event, t: transport.Event at event) -> midi.Message at event { Some(m) }

@export
pub flow clocked(t: transport.Event at event) -> transport.Event at event { Some(t) }

@export
pub flow tone(
  x: F32 at sample,
  @param(min: 0.0, max: 1.0, default: 0.5)
  g: F32 at param,
  note: U32 at event,
  vel: F32 at event,
  off: () at event,
) -> F32 at sample {
  x * g
}

@export
pub flow gate(go: () at event, off: () at event) -> () at event { Some(go) }

@export
pub flow byte(a: () at event, b: U8 at event) -> U8 at sample { 0 }

@export
pub flow seq(x: F32 at sample) -> U8 at event { Some(7) }

flow leaf(p: U32 at param) -> U32 at event { Some(p + sample_tick()) }

@export
pub flow fast(@param(min: 0, max: 100, default: 100) p: U32 at param) -> U32 at event { Some(leaf~(p).up~(4)) }

@export
pub flow deep(@param(min: 0, max: 100, default: 100) p: U32 at param) -> U32 at event { Some(fast~(p).up~(2)) }
@export
pub flow plain(x: F32 at sample) -> F32 at sample { x }
"##;

const USE_C: &str = r##"#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include "vh_evh.h"
#include "vh_evh.h"

/* The argument lists of _process (params, events and events_len, sample input, output or events_out, frames), by the types the compiler checks. */
int (*tone_p)(vh_tone*, const vh_tone_params*, const vh_tone_event*, uint32_t, const float*, float*, uint32_t) = vh_tone_process;
int (*gate_p)(vh_gate*, const vh_gate_event*, uint32_t, vh_gate_events_out*, uint32_t) = vh_gate_process;
int (*seq_p)(vh_seq*, const float*, vh_seq_events_out*, uint32_t) = vh_seq_process;
int (*fast_p)(vh_fast*, const vh_fast_params*, vh_fast_events_out*, uint32_t) = vh_fast_process;
int (*plain_p)(vh_plain*, const float*, float*, uint32_t) = vh_plain_process;

static int bad = 0;
#define NEED(c) do { if (!(c)) { printf("%d: %s\n", __LINE__, #c); bad++; } } while (0)

int main(void) {
  vh_notes_event n;
  vh_notes_out_event msg;
  vh_clocked_out_event tr;
  onsa_transport_kind start = ONSA_TRANSPORT_START;
  uint32_t *word = &n.v.m;
  *word = 0x903c40;
  msg.value = n.v.m;
  n.v.t = start;
  tr.value = n.v.t;
  NEED(msg.value == 0x903c40 && tr.value == 1 && ONSA_TRANSPORT_STOP == 0 && ONSA_TRANSPORT_CONTINUE == 2);
  NEED(ONSA_EVENT_MIDI_MESSAGE == 11 && ONSA_EVENT_TRANSPORT_EVENT == 12);
  NEED(vh_notes_event_in_info[0].kind == ONSA_EVENT_MIDI_MESSAGE && VH_NOTES_EVENT_OUT_KIND == ONSA_EVENT_MIDI_MESSAGE);
  NEED(vh_notes_event_in_info[1].kind == ONSA_EVENT_TRANSPORT_EVENT && VH_CLOCKED_EVENT_OUT_KIND == ONSA_EVENT_TRANSPORT_EVENT);
  vh_tone_event e;
  vh_byte_event b;
  vh_gate_event g;
  vh_seq_out_event o;
  vh_gate_out_event q;
  vh_seq_events_out s;
  e.pos = 3u; e.input = VH_TONE_EV_VEL; e.v.vel = 0.5f; e.v.note = 7u;
  b.pos = 0u; b.input = VH_BYTE_EV_B; b.v.b = 255;
  g.pos = 1u; g.input = VH_GATE_EV_OFF;
  o.pos = 2u; o.value = 9;
  q.pos = 4u;
  s.data = &o; s.cap = 1u; s.len = 0u;
  NEED(e.pos == 3u && e.v.note == 7u && b.v.b == 255 && g.pos == 1u && o.value == 9 && q.pos == 4u && s.cap == 1u);
  NEED(VH_TONE_EV_NOTE == 0 && VH_TONE_EV_VEL == 1 && VH_TONE_EV_OFF == 2 && VH_GATE_EV_GO == 0 && VH_BYTE_EV_A == 0);
  NEED(offsetof(vh_tone_event, pos) == 0 && offsetof(vh_tone_event, input) == 4 && offsetof(vh_tone_event, v) == 8);
  NEED(sizeof(e.v) == 4 && sizeof(b.v) == 1 && sizeof(vh_byte_event) == 12 && sizeof(g) == 8 && sizeof(q) == 4);
  NEED(VH_TONE_EVENT_IN_COUNT == 3 && VH_GATE_EVENT_IN_COUNT == 2 && VH_SEQ_EVENT_IN_COUNT == 0 && VH_PLAIN_EVENT_IN_COUNT == 0);
  NEED(strcmp(vh_tone_event_in_info[0].name, "note") == 0 && vh_tone_event_in_info[0].kind == ONSA_EVENT_U32);
  NEED(strcmp(vh_tone_event_in_info[1].name, "vel") == 0 && vh_tone_event_in_info[1].kind == ONSA_EVENT_F32);
  NEED(strcmp(vh_tone_event_in_info[2].name, "off") == 0 && vh_tone_event_in_info[2].kind == ONSA_EVENT_UNIT);
  NEED(VH_TONE_EVENT_OUT_KIND == ONSA_EVENT_NONE && VH_GATE_EVENT_OUT_KIND == ONSA_EVENT_UNIT && VH_SEQ_EVENT_OUT_KIND == ONSA_EVENT_U8);
  NEED(VH_TONE_OUT_EVENTS_PER_FRAME == 0 && VH_GATE_OUT_EVENTS_PER_FRAME == 0 && VH_SEQ_OUT_EVENTS_PER_FRAME == 1);
  NEED(VH_FAST_OUT_EVENTS_PER_FRAME == 4 && VH_DEEP_OUT_EVENTS_PER_FRAME == 8 && VH_PLAIN_OUT_EVENTS_PER_FRAME == 0);
  if (bad == 0) printf("ok\n");
  return 0;
}
"##;

/// The header and the program are read by C99 and C++11 with `-Wall -Wextra -pedantic -Werror` (no linking), then run as C11 with the generated source: it prints `ok`.
#[test]
fn the_header_of_the_flows_with_events_is_the_one_of_the_spec() {
    let d = package("event_header", &manifest("evh", Some("vh_"), SRC_TARGET), &[("main.onsa", SOURCE)]);
    built(&d, "src");
    let (include, exe) = (d.path("target/src"), d.path("run"));
    for (cc, std, name) in [("clang", "-std=c99", "use.c"), ("clang++", "-std=c++11", "use.cpp")] {
        let src = d.file(name, USE_C);
        let out = Command::new(cc)
            .args(["-Wall", "-Wextra", "-pedantic", "-Werror", "-fsyntax-only", std])
            .args(["-I", &include, &src])
            .output();
        let out = out.unwrap_or_else(|e| panic!("the C compiler `{cc}` is needed: {e}"));
        assert!(out.status.success(), "{cc} {std}:\n{}", String::from_utf8_lossy(&out.stderr));
    }
    let unit = d.path("target/src/vh_evh.c");
    let cc = Command::new("clang")
        .args(["-std=c11", "-Wall", "-Wextra", "-pedantic", "-I", &include, &d.path("use.c"), &unit, "-o", &exe])
        .output();
    let cc = cc.expect("the C compiler `clang` is needed");
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the program");
    assert_eq!((ran.status.code(), String::from_utf8_lossy(&ran.stdout).trim()), (Some(0), "ok"));
}
