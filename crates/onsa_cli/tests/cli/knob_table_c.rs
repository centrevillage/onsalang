//! The C API of an exported flow with grouped, array and enum knobs (M11-05 U2b/t; spec §14.2 the fields of `<p>_params`, `<p>_params_default`, `onsa_param_info`, `onsa_enum_value`, `<p>_param_index`,
//! `onsa_host_info`; §11.7 the knobs, the outermost `default`, the IDs, the display texts and groups; §15.5 `strict-ftz`; S-1515, S-1516, S-1619, S-1620). By hand from the text; no golden. The number of an ID is
//! computed here by the rule of §11.7 (FNV-1a, low 30 bits), not copied. The sizes 104 of `onsa_param_info` on a 64-bit host are of S-1515 (6). The values that reach the output of a flow are in
//! tests/host/knob_params_c.onsa. Not asked, because the text does not fix it: the form of the comment of an enum field beyond the ID and the name of each variant, the `id` of the last row of `values` (only its
//! `label` is NULL), the sign of the zero of a negative subnormal default under `strict-ftz`.
//! Tests that the implementation does not pass yet carry `#[ignore = "<work>: ..."]`.

use std::fmt::Write as _;

use crate::c_promise_alias_storage::compile_and_run;
use crate::package_header_files::{SRC_TARGET, built, compiles_in_c99_and_cpp11, manifest, package, read};
use crate::test_support::Dir;

/// Builds the targets of the package and runs `host` (C11, clang, `-Wall -Wextra -pedantic -Werror`) with the C of `target`: what it printed.
fn run_host(d: &Dir, target: &str, stem: &str, host: &str) -> String {
    let unit = d.path(&format!("target/{target}/{stem}.c"));
    compile_and_run(d, target, "clang", &[&unit], host)
}

/// The helpers of the hosts: `NEED` and the number of a string ID (§11.7).
const PRELUDE: &str = r##"#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int bad = 0;
#define NEED(c) do { if (!(c)) { printf("line %d: %s\n", __LINE__, #c); bad++; } } while (0)
"##;

const NUMBER_OF: &str = r##"static uint32_t number_of(const char* id) {
  uint32_t h = 0x811C9DC5u;
  for (; *id != '\0'; id++) {
    h ^= (unsigned char)*id;
    h *= 0x01000193u;
  }
  return h & 0x3FFFFFFFu;
}
"##;

/// The readers of the rows of a table: the text keys, the number, the offset and `_param_index` in `row`; the values by the type of the knob.
const ROWS: &str = r##"static int same(const char* a, const char* b) { return a != NULL && strcmp(a, b) == 0; }

static const onsa_param_info* row(const onsa_param_info* t, int k, int (*index)(uint32_t), int line, const char* name, const char* id, size_t off, const char* label, const char* group, const char* unit,
                                  uint32_t kind) {
  const onsa_param_info* p = &t[k];
  const char* what = NULL;
  if (!same(p->name, name)) what = "name";
  else if (!same(p->id, id)) what = "id";
  else if (p->number != number_of(id)) what = "number";
  else if (p->offset != off) what = "offset";
  else if (!same(p->label, label)) what = "label";
  else if (!same(p->group, group)) what = "group";
  else if (!same(p->unit, unit)) what = "unit";
  else if (p->kind != kind) what = "kind";
  else if (index(number_of(id)) != k) what = "param_index";
  if (what != NULL) {
    printf("line %d, %s: %s\n", line, name, what);
    bad++;
  }
  return p;
}

static void floats(const onsa_param_info* p, int line, double mn, double mx, double def, double step, uint32_t scale) {
  if (p->v.f.min != mn || p->v.f.max != mx || p->v.f.def != def || p->v.f.step != step || p->v.f.scale != scale) {
    printf("line %d: min, max, def, step or scale\n", line);
    bad++;
  }
}

/* §14.2: an integer knob has `values` NULL. */
static void ints(const onsa_param_info* p, int line, int64_t mn, int64_t mx, int64_t def, int64_t step) {
  if (p->v.i.min != mn || p->v.i.max != mx || p->v.i.def != def || p->v.i.step != step || p->v.i.scale != ONSA_PARAM_LINEAR || p->v.i.values != NULL) {
    printf("line %d: min, max, def, step, scale or values\n", line);
    bad++;
  }
}

/* §14.2: an enum knob has `min`, `max`, `def` as IDs, `step` 1, linear, and `values`: (display text, ID) in the order of declaration and a row of a NULL `label`. `texts` ends with NULL. */
static void choices(const onsa_param_info* p, int line, int64_t def, const char* const* texts) {
  const onsa_enum_value* v = p->v.i.values;
  uint32_t n = 0, k;
  while (texts[n] != NULL) n++;
  if (p->v.i.min != 0 || p->v.i.max != (int64_t)n - 1 || p->v.i.def != def || p->v.i.step != 1 || p->v.i.scale != ONSA_PARAM_LINEAR) {
    printf("line %d: min, max, def, step or scale of an enum\n", line);
    bad++;
  }
  if (v == NULL) {
    printf("line %d: values is NULL\n", line);
    bad++;
    return;
  }
  for (k = 0; k < n; k++) {
    if (v[k].label == NULL || strcmp(v[k].label, texts[k]) != 0 || v[k].id != k) {
      printf("line %d: the row %u of values\n", line, (unsigned)k);
      bad++;
      return;
    }
  }
  if (v[n].label != NULL) {
    printf("line %d: values does not end\n", line);
    bad++;
  }
}

static void boolean(const onsa_param_info* p, int line, bool def) {
  if (p->v.b.def != def) {
    printf("line %d: def of a Bool\n", line);
    bad++;
  }
}

#define ROW(name, id, field, label, group, unit, kind) p = row(T, k++, INDEX, __LINE__, name, id, offsetof(P, field), label, group, unit, kind)
#define F(mn, mx, def, step, scale) floats(p, __LINE__, mn, mx, def, step, scale)
#define I(mn, mx, def, step) ints(p, __LINE__, mn, mx, def, step)
#define E(def, texts) choices(p, __LINE__, def, texts)
#define B(def) boolean(p, __LINE__, def)
"##;

/// Grouped knobs of every shape: structs in arrays, a struct in a struct, arrays of numbers, of enums and of structs in two dimensions, `id` that replaces a step or removes it, `label` (empty too), `@host` between
/// and after the groups. And the two exported flows of the example of §11.7.
const KNOBS: &str = r##"use std.dsp.db_to_amp

pub enum Shape: Ordinal {
  Sine,
  @param(label: "Tri wave")
  Tri,
  @param(label: "")
  Saw,
  Square,
}

pub struct Env {
  @param(min: 0.0, max: 10.0, default: 1.0, unit: "s", label: "Attack")
  attack: F32,
  @param(min: 0.0, max: 10.0, default: 2.0, label: "")
  decay: F32,
}

pub struct Op {
  @param(default: Shape.Saw)
  shape: Shape,
  @param(default: Env { attack: 3.0, decay: 4.0 }, label: "Envelope")
  env: Env,
  @param(min: 0, max: 100, default: [10, 20], label: "Lv", unit: "%", id: "lvl")
  levels: [I16; 2],
}

pub struct Cell {
  mute: Bool,
}

pub struct Tone {
  @param(min: 20.0, max: 20000.0, default: 500.0, scale: "log")
  cutoff: F32,
}

pub struct Amp {
  @param(min: 0.0, max: 1.0, default: 0.25)
  res: F32,
}

@export
pub flow rack(
  x: F32 at sample,
  @param(label: "Op")
  ops: [Op; 2] at param,
  @param(id: "main.lead", default: Op { shape: Shape.Square, env: Env { attack: 5.0, decay: 6.0 }, levels: [30, 40] })
  lead: Op at param,
  @host(tempo)
  bpm: F64 at param,
  plain: Env at param,
  @param(default: [Shape.Tri, Shape.Sine])
  waves: [Shape; 2] at param,
  @param(id: "", label: "Tone")
  tone: Tone at param,
  @param(id: "")
  amp: Amp at param,
  @param(default: [[Cell { mute: false }, Cell { mute: true }], [Cell { mute: true }, Cell { mute: false }]], label: "Pad")
  cells: [[Cell; 2]; 2] at param,
  @param(default: true, label: "On/Off")
  on: Bool at param,
  @param(min: 0.0, max: 1.0, default: 0.5, label: "")
  gain: F32 at param,
  @host(sig_num)
  num: U16 at param,
) -> F32 at sample {
  x
}

pub enum Mode: Ordinal {
  Low,
  @param(label: "Band pass")
  Band,
  High,
}

pub struct Band {
  @param(min: 20.0, max: 20000.0, default: 1000.0, unit: "Hz", scale: "log", label: "Freq")
  freq: F32,
  @param(min: -24.0, max: 24.0, default: 0.0, unit: "dB", label: "Gain")
  gain: F32,
}

@export
pub flow strip(
  x: F32 at sample,
  @param(min: -60.0, max: 12.0, default: 0.0, unit: "dB")
  level: F32 at param,
  @param(default: Mode.Low)
  mode: Mode at param,
  @param(label: "EQ")
  eq: [Band; 4] at param,
) -> F32 at sample {
  let trim = match mode {
    Mode.Low => eq[0].gain,
    Mode.Band => eq[1].gain,
    Mode.High => eq[3].gain,
  }
  x * db_to_amp(level + trim)
}

pub struct GateKnobs {
  @param(min: -80.0, max: 0.0, default: -40.0, unit: "dB")
  threshold: F32,
}

pub struct ToneKnobs {
  @param(min: 20.0, max: 20000.0, default: 1000.0, unit: "Hz")
  cutoff: F32,
}

const GATE: GateKnobs = GateKnobs { threshold: -30.0 }

@export
pub flow seq(
  x: F32 at sample,
  @param(min: 1, max: 16, default: [4; 4])
  len: [U32; 4] at param,
  @param(default: [[false; 4]; 2])
  steps: [[Bool; 4]; 2] at param,
  @param(id: "gate", default: GATE)
  gate_k: GateKnobs at param,
  @param(id: "")
  tone: ToneKnobs at param,
) -> F32 at sample {
  x
}

@export
pub flow flat(
  x: F32 at sample,
  @param(min: 0.0, max: 1.0, default: 0.5)
  mix: F32 at param,
  @param(min: 0.0, max: 1.0, default: 0.25, label: "")
  wet: F64 at param,
  @param(min: 0, max: 8, default: 3)
  taps: U8 at param,
  @param(default: true)
  mute: Bool at param,
  @param(min: -1.0, max: 1.0, default: 0.0, label: "Pan", id: "p")
  pan: F32 at param,
) -> F32 at sample {
  x
}
"##;

/// The layout of `pt_rack_params` against a struct written by hand from the order and the types of the inputs and the fields (§14.2), and the defaults of every field (§11.7 the outermost `default`, the ID of an enum,
/// the default of the kind of a `@host`), each field filled with 0xA5 before.
const LAYOUT_C: &str = r##"#include "pt_knobs.h"

typedef struct { float attack; float decay; } want_env;
typedef struct { uint8_t shape; want_env env; int16_t levels[2]; } want_op;
typedef struct {
  want_op ops[2];
  want_op lead;
  double bpm;
  want_env plain;
  uint8_t waves[2];
  struct { float cutoff; } tone;
  struct { float res; } amp;
  struct { bool mute; } cells[2][2];
  bool on;
  float gain;
  uint16_t num;
} want_rack;

#define AT(f) NEED(offsetof(pt_rack_params, f) == offsetof(want_rack, f))
#define IS(f, t) NEED(_Generic((v.f), t: 1, default: 0))

int main(void) {
  pt_rack_params v;
  pt_strip_params s;
  int i;
  NEED(sizeof(pt_rack_params) == sizeof(want_rack));
  AT(ops); AT(ops[0].shape); AT(ops[0].env); AT(ops[0].env.attack); AT(ops[0].env.decay); AT(ops[0].levels); AT(ops[0].levels[1]);
  AT(ops[1].shape); AT(ops[1].env.decay); AT(ops[1].levels[1]); AT(lead); AT(lead.shape); AT(lead.env.attack); AT(lead.levels[1]);
  AT(bpm); AT(plain.attack); AT(plain.decay); AT(waves); AT(waves[1]); AT(tone.cutoff); AT(amp.res);
  AT(cells); AT(cells[0][1].mute); AT(cells[1][0].mute); AT(cells[1][1].mute); AT(on); AT(gain); AT(num);
  IS(ops[0].shape, uint8_t); IS(ops[1].env.attack, float); IS(ops[0].levels[0], int16_t); IS(lead.shape, uint8_t);
  IS(bpm, double); IS(waves[0], uint8_t); IS(cells[1][1].mute, bool); IS(on, bool); IS(gain, float); IS(num, uint16_t);
  NEED(sizeof v.ops / sizeof v.ops[0] == 2 && sizeof v.waves == 2 && sizeof v.cells / sizeof v.cells[0] == 2);

  memset(&v, 0xA5, sizeof v);
  pt_rack_params_default(&v);
  for (i = 0; i < 2; i++) {
    NEED(v.ops[i].shape == 2 && v.ops[i].env.attack == 3.0f && v.ops[i].env.decay == 4.0f);
    NEED(v.ops[i].levels[0] == 10 && v.ops[i].levels[1] == 20);
  }
  NEED(v.lead.shape == 3 && v.lead.env.attack == 5.0f && v.lead.env.decay == 6.0f && v.lead.levels[0] == 30 && v.lead.levels[1] == 40);
  NEED(v.bpm == 120.0 && v.num == 4);
  NEED(v.plain.attack == 1.0f && v.plain.decay == 2.0f);
  NEED(v.waves[0] == 1 && v.waves[1] == 0);
  NEED(v.tone.cutoff == 500.0f && v.amp.res == 0.25f);
  NEED(!v.cells[0][0].mute && v.cells[0][1].mute && v.cells[1][0].mute && !v.cells[1][1].mute);
  NEED(v.on && v.gain == 0.5f);

  memset(&s, 0xA5, sizeof s);
  pt_strip_params_default(&s);
  NEED(_Generic(s.mode, uint8_t: 1, default: 0) && s.level == 0.0f && s.mode == 0);
  for (i = 0; i < 4; i++) NEED(s.eq[i].freq == 1000.0f && s.eq[i].gain == 0.0f);
  if (bad == 0) printf("ok\n");
  return 0;
}
"##;

/// The header of the package is read by C99 and C++11 with `-pedantic -Werror`, with the values of the tables named.
const HEADER_USE: &str = r##"#include <stddef.h>
#include "pt_knobs.h"
#include "pt_knobs.h"
int main(void) {
  pt_rack_params p;
  const onsa_enum_value* v;
  pt_rack_params_default(&p);
  v = pt_rack_param_info[0].v.i.values;
  return p.ops[1].env.decay > 0.0f && v->label != NULL && v->id == 0 && pt_rack_param_info[0].group != NULL ? 0 : 1;
}
"##;

fn knobs_package(tag: &str) -> Dir {
    let d = package(tag, &manifest("knobs", Some("pt_"), SRC_TARGET), &[("main.onsa", KNOBS)]);
    built(&d, "src");
    d
}

/// §14.2 (the fields of `<p>_params`: numbers and `Bool` as §14.1, an enum as the ID in the type of §11.7 with a comment of the IDs and the names of the variants, arrays as C arrays, structs with no type name, nested
/// the same; `_params_default`), §11.7 (the outermost `default`), S-1515 (5).
#[test]
fn the_params_struct_and_the_defaults_of_grouped_knobs() {
    let d = knobs_package("knob_layout");
    let header = read(&d, "src", "pt_knobs.h");
    for comment in ["0 Sine", "1 Tri", "2 Saw", "3 Square", "0 Low", "1 Band", "2 High"] {
        assert!(header.contains(comment), "no `{comment}` in the header:\n{header}");
    }
    compiles_in_c99_and_cpp11(&d, "src", HEADER_USE);
    assert_eq!(run_host(&d, "src", "pt_knobs", &format!("{PRELUDE}{LAYOUT_C}")).trim(), "ok");
}

/// The tables of `rack`, `strip`, `seq` and `flat`, row by row in the order of the fields of `Params`, nested and arrays first inside (§14.2).
const TABLES_C: &str = r##"#define NEED_ORDER(a, b) _Static_assert(offsetof(onsa_param_info, a) < offsetof(onsa_param_info, b), "order of the fields")
NEED_ORDER(name, id); NEED_ORDER(id, number); NEED_ORDER(number, offset); NEED_ORDER(offset, unit); NEED_ORDER(unit, label); NEED_ORDER(label, group); NEED_ORDER(group, kind); NEED_ORDER(kind, v);
_Static_assert(sizeof(void*) != 8 || sizeof(onsa_param_info) == 104, "104 bytes on 64 bits (S-1515)");
_Static_assert(sizeof(void*) != 8 || sizeof(onsa_enum_value) == 16, "a text and an ID");

static const char* const SHAPES[] = {"Sine", "Tri wave", "Saw", "Square", NULL};
static const char* const MODES[] = {"Low", "Band pass", "High", NULL};

static void rack(void) {
#define T pt_rack_param_info
#define P pt_rack_params
#define INDEX pt_rack_param_index
  const onsa_param_info* p;
  int k = 0, i;
  NEED(PT_RACK_PARAM_COUNT == 27);
  if (PT_RACK_PARAM_COUNT != 27) return;
  ROW("ops.0.shape", "ops.0.shape", ops[0].shape, "shape", "Op 1", "", ONSA_PARAM_U8); E(2, SHAPES);
  ROW("ops.0.env.attack", "ops.0.env.attack", ops[0].env.attack, "Attack", "Op 1/Envelope", "s", ONSA_PARAM_F32); F(0.0, 10.0, 3.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("ops.0.env.decay", "ops.0.env.decay", ops[0].env.decay, "decay", "Op 1/Envelope", "", ONSA_PARAM_F32); F(0.0, 10.0, 4.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("ops.0.levels.0", "ops.0.lvl.0", ops[0].levels[0], "Lv 1", "Op 1", "%", ONSA_PARAM_I16); I(0, 100, 10, 1);
  ROW("ops.0.levels.1", "ops.0.lvl.1", ops[0].levels[1], "Lv 2", "Op 1", "%", ONSA_PARAM_I16); I(0, 100, 20, 1);
  ROW("ops.1.shape", "ops.1.shape", ops[1].shape, "shape", "Op 2", "", ONSA_PARAM_U8); E(2, SHAPES);
  ROW("ops.1.env.attack", "ops.1.env.attack", ops[1].env.attack, "Attack", "Op 2/Envelope", "s", ONSA_PARAM_F32); F(0.0, 10.0, 3.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("ops.1.env.decay", "ops.1.env.decay", ops[1].env.decay, "decay", "Op 2/Envelope", "", ONSA_PARAM_F32); F(0.0, 10.0, 4.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("ops.1.levels.0", "ops.1.lvl.0", ops[1].levels[0], "Lv 1", "Op 2", "%", ONSA_PARAM_I16); I(0, 100, 10, 1);
  ROW("ops.1.levels.1", "ops.1.lvl.1", ops[1].levels[1], "Lv 2", "Op 2", "%", ONSA_PARAM_I16); I(0, 100, 20, 1);
  ROW("lead.shape", "main.lead.shape", lead.shape, "shape", "lead", "", ONSA_PARAM_U8); E(3, SHAPES);
  ROW("lead.env.attack", "main.lead.env.attack", lead.env.attack, "Attack", "lead/Envelope", "s", ONSA_PARAM_F32); F(0.0, 10.0, 5.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("lead.env.decay", "main.lead.env.decay", lead.env.decay, "decay", "lead/Envelope", "", ONSA_PARAM_F32); F(0.0, 10.0, 6.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("lead.levels.0", "main.lead.lvl.0", lead.levels[0], "Lv 1", "lead", "%", ONSA_PARAM_I16); I(0, 100, 30, 1);
  ROW("lead.levels.1", "main.lead.lvl.1", lead.levels[1], "Lv 2", "lead", "%", ONSA_PARAM_I16); I(0, 100, 40, 1);
  ROW("plain.attack", "plain.attack", plain.attack, "Attack", "plain", "s", ONSA_PARAM_F32); F(0.0, 10.0, 1.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("plain.decay", "plain.decay", plain.decay, "decay", "plain", "", ONSA_PARAM_F32); F(0.0, 10.0, 2.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("waves.0", "waves.0", waves[0], "waves 1", "", "", ONSA_PARAM_U8); E(1, SHAPES);
  ROW("waves.1", "waves.1", waves[1], "waves 2", "", "", ONSA_PARAM_U8); E(0, SHAPES);
  ROW("tone.cutoff", "cutoff", tone.cutoff, "cutoff", "Tone", "", ONSA_PARAM_F32); F(20.0, 20000.0, 500.0, 0.0, ONSA_PARAM_LOG);
  ROW("amp.res", "res", amp.res, "res", "", "", ONSA_PARAM_F32); F(0.0, 1.0, 0.25, 0.0, ONSA_PARAM_LINEAR);
  ROW("cells.0.0.mute", "cells.0.0.mute", cells[0][0].mute, "mute", "Pad 1 1", "", ONSA_PARAM_BOOL); B(false);
  ROW("cells.0.1.mute", "cells.0.1.mute", cells[0][1].mute, "mute", "Pad 1 2", "", ONSA_PARAM_BOOL); B(true);
  ROW("cells.1.0.mute", "cells.1.0.mute", cells[1][0].mute, "mute", "Pad 2 1", "", ONSA_PARAM_BOOL); B(true);
  ROW("cells.1.1.mute", "cells.1.1.mute", cells[1][1].mute, "mute", "Pad 2 2", "", ONSA_PARAM_BOOL); B(false);
  ROW("on", "on", on, "On/Off", "", "", ONSA_PARAM_BOOL); B(true);
  ROW("gain", "gain", gain, "gain", "", "", ONSA_PARAM_F32); F(0.0, 1.0, 0.5, 0.0, ONSA_PARAM_LINEAR);
  /* §14.2: `@host` is not in `_param_info`; the number of a name that is not the ID, and 0, are not found. */
  for (i = 0; i < 27; i++) NEED(!same(T[i].name, "bpm") && !same(T[i].name, "num"));
  NEED(INDEX(number_of("lead.shape")) == -1 && INDEX(number_of("ops.0.levels.0")) == -1 && INDEX(number_of("tone.cutoff")) == -1);
  NEED(INDEX(number_of("bpm")) == -1 && INDEX(0u) == -1);
  NEED(PT_RACK_HOST_COUNT == 2);
  if (PT_RACK_HOST_COUNT != 2) return;
  NEED(same(pt_rack_host_info[0].name, "bpm") && pt_rack_host_info[0].kind == ONSA_HOST_TEMPO && pt_rack_host_info[0].offset == offsetof(pt_rack_params, bpm));
  NEED(same(pt_rack_host_info[1].name, "num") && pt_rack_host_info[1].kind == ONSA_HOST_SIG_NUM && pt_rack_host_info[1].offset == offsetof(pt_rack_params, num));
#undef T
#undef P
#undef INDEX
}

static void strip(void) {
#define T pt_strip_param_info
#define P pt_strip_params
#define INDEX pt_strip_param_index
  const onsa_param_info* p;
  int k = 0;
  NEED(PT_STRIP_PARAM_COUNT == 10);
  if (PT_STRIP_PARAM_COUNT != 10) return;
  ROW("level", "level", level, "level", "", "dB", ONSA_PARAM_F32); F(-60.0, 12.0, 0.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("mode", "mode", mode, "mode", "", "", ONSA_PARAM_U8); E(0, MODES);
#define BAND(n, g) \
  ROW("eq." #n ".freq", "eq." #n ".freq", eq[n].freq, "Freq", g, "Hz", ONSA_PARAM_F32); F(20.0, 20000.0, 1000.0, 0.0, ONSA_PARAM_LOG); \
  ROW("eq." #n ".gain", "eq." #n ".gain", eq[n].gain, "Gain", g, "dB", ONSA_PARAM_F32); F(-24.0, 24.0, 0.0, 0.0, ONSA_PARAM_LINEAR)
  BAND(0, "EQ 1"); BAND(1, "EQ 2"); BAND(2, "EQ 3"); BAND(3, "EQ 4");
#undef T
#undef P
#undef INDEX
}

static void seq(void) {
#define T pt_seq_param_info
#define P pt_seq_params
#define INDEX pt_seq_param_index
  const onsa_param_info* p;
  int k = 0;
  NEED(PT_SEQ_PARAM_COUNT == 14);
  if (PT_SEQ_PARAM_COUNT != 14) return;
#define LEN(n, t) ROW("len." #n, "len." #n, len[n], t, "", "", ONSA_PARAM_U32); I(1, 16, 4, 1)
  LEN(0, "len 1"); LEN(1, "len 2"); LEN(2, "len 3"); LEN(3, "len 4");
#define STEP(a, b, t) ROW("steps." #a "." #b, "steps." #a "." #b, steps[a][b], t, "", "", ONSA_PARAM_BOOL); B(false)
  STEP(0, 0, "steps 1 1"); STEP(0, 1, "steps 1 2"); STEP(0, 2, "steps 1 3"); STEP(0, 3, "steps 1 4");
  STEP(1, 0, "steps 2 1"); STEP(1, 1, "steps 2 2"); STEP(1, 2, "steps 2 3"); STEP(1, 3, "steps 2 4");
  ROW("gate_k.threshold", "gate.threshold", gate_k.threshold, "threshold", "gate_k", "dB", ONSA_PARAM_F32); F(-80.0, 0.0, -30.0, 0.0, ONSA_PARAM_LINEAR);
  ROW("tone.cutoff", "cutoff", tone.cutoff, "cutoff", "", "Hz", ONSA_PARAM_F32); F(20.0, 20000.0, 1000.0, 0.0, ONSA_PARAM_LINEAR);
#undef T
#undef P
#undef INDEX
}

/* S-1620: with no `label`, or an empty one, the row of a flat knob has its name; `group` is "". */
static void flat(void) {
#define T pt_flat_param_info
#define P pt_flat_params
#define INDEX pt_flat_param_index
  const onsa_param_info* p;
  int k = 0;
  NEED(PT_FLAT_PARAM_COUNT == 5);
  if (PT_FLAT_PARAM_COUNT != 5) return;
  ROW("mix", "mix", mix, "mix", "", "", ONSA_PARAM_F32); F(0.0, 1.0, 0.5, 0.0, ONSA_PARAM_LINEAR);
  ROW("wet", "wet", wet, "wet", "", "", ONSA_PARAM_F64); F(0.0, 1.0, 0.25, 0.0, ONSA_PARAM_LINEAR);
  ROW("taps", "taps", taps, "taps", "", "", ONSA_PARAM_U8); I(0, 8, 3, 1);
  ROW("mute", "mute", mute, "mute", "", "", ONSA_PARAM_BOOL); B(true);
  ROW("pan", "p", pan, "Pan", "", "", ONSA_PARAM_F32); F(-1.0, 1.0, 0.0, 0.0, ONSA_PARAM_LINEAR);
#undef T
#undef P
#undef INDEX
}

int main(void) {
  rack();
  strip();
  seq();
  flat();
  if (bad == 0) printf("ok\n");
  return 0;
}
"##;

/// §14.2 (`onsa_param_info`, `onsa_enum_value`, one row a knob in the order of the fields of `Params`, `values` of an enum and NULL of an integer, `_param_index`, `onsa_host_info`), §11.7 (the code path, the string ID,
/// the number, the display text and the group), S-1619, S-1620.
#[test]
fn the_rows_of_the_tables_of_grouped_array_and_enum_knobs() {
    let d = knobs_package("knob_tables");
    let host = format!("{PRELUDE}#include \"pt_knobs.h\"\n{NUMBER_OF}{ROWS}{TABLES_C}");
    assert_eq!(run_host(&d, "src", "pt_knobs", &host).trim(), "ok");
}

// ---- the C type of an enum by its largest ID

/// Two enums of 256 and 257 variants (the largest ID 255 and 256) as knobs, one of each also in an array.
fn wide_source() -> String {
    let mut s = String::new();
    for n in [256, 257] {
        writeln!(s, "pub enum W{n}: Ordinal {{").unwrap();
        for v in 0..n {
            writeln!(s, "  V{v},").unwrap();
        }
        writeln!(s, "}}\n").unwrap();
        writeln!(
            s,
            "@export
pub flow w{n}(
  x: F64 at sample,
  @param(default: W{n}.V{last})
  m: W{n} at param,
  @param(default: [W{n}.V0, W{n}.V{last}])
  t: [W{n}; 2] at param,
) -> F64 at sample {{
  x + (m.ordinal() as F64) + 1000.0 * (t[1].ordinal() as F64)
}}
",
            last = n - 1
        )
        .unwrap();
    }
    s
}

const WIDE_C: &str = r##"#include "pt_wide.h"

static void table(const onsa_param_info* p, int line, uint32_t kind, uint32_t n, int64_t def) {
  const onsa_enum_value* v = p->v.i.values;
  char text[16];
  uint32_t k;
  if (p->kind != kind || p->v.i.min != 0 || p->v.i.max != (int64_t)n - 1 || p->v.i.def != def || p->v.i.step != 1 || v == NULL) {
    printf("line %d: kind, min, max, def, step or values\n", line);
    bad++;
    return;
  }
  for (k = 0; k < n; k++) {
    snprintf(text, sizeof text, "V%u", (unsigned)k);
    if (v[k].label == NULL || strcmp(v[k].label, text) != 0 || v[k].id != k) {
      printf("line %d: the row %u of values\n", line, (unsigned)k);
      bad++;
      return;
    }
  }
  if (v[n].label != NULL) {
    printf("line %d: values does not end\n", line);
    bad++;
  }
}

#define RUN(n, id0, id1, want) do { \
    static union { double d; void* q; unsigned char b[PT_W##n##_SIZE + 1]; } mem; \
    pt_w##n* s = (pt_w##n*)mem.b; \
    pt_w##n##_params p; \
    double x = 0.5, y = 0.0; \
    NEED(pt_w##n##_init(s, NULL, 48000.0f) == 0); \
    pt_w##n##_params_default(&p); \
    p.m = id0; \
    p.t[1] = id1; \
    NEED(pt_w##n##_process(s, &p, &x, &y, 1) == 0 && y == (want)); \
  } while (0)

int main(void) {
  pt_w256_params a;
  pt_w257_params b;
  NEED(_Generic(a.m, uint8_t: 1, default: 0) && _Generic(a.t[0], uint8_t: 1, default: 0));
  NEED(_Generic(b.m, uint16_t: 1, default: 0) && _Generic(b.t[0], uint16_t: 1, default: 0));
  memset(&a, 0xA5, sizeof a);
  memset(&b, 0xA5, sizeof b);
  pt_w256_params_default(&a);
  pt_w257_params_default(&b);
  NEED(a.m == 255 && a.t[0] == 0 && a.t[1] == 255);
  NEED(b.m == 256 && b.t[0] == 0 && b.t[1] == 256);
  NEED(PT_W256_PARAM_COUNT == 3 && PT_W257_PARAM_COUNT == 3);
  table(&pt_w256_param_info[0], __LINE__, ONSA_PARAM_U8, 256, 255);
  table(&pt_w256_param_info[2], __LINE__, ONSA_PARAM_U8, 256, 255);
  table(&pt_w257_param_info[0], __LINE__, ONSA_PARAM_U16, 257, 256);
  table(&pt_w257_param_info[2], __LINE__, ONSA_PARAM_U16, 257, 256);
  RUN(256, 200, 130, 130200.5);
  RUN(256, 255, 0, 255.5);
  RUN(257, 256, 255, 255256.5);
  RUN(257, 1, 256, 256001.5);
  if (bad == 0) printf("ok\n");
  return 0;
}
"##;

/// §11.7 ("C の型と種類は、一番大きい ID が 255 までなら `U8`、65535 までなら `U16`"), §14.2 (the field, the comment of the IDs, the table), S-1516: an ID the host writes into the field reaches the output.
#[test]
fn the_c_type_of_an_enum_knob_is_one_byte_for_256_variants_and_two_for_257() {
    let source = wide_source();
    let d = package("knob_wide", &manifest("wide", Some("pt_"), SRC_TARGET), &[("main.onsa", &source)]);
    built(&d, "src");
    let header = read(&d, "src", "pt_wide.h");
    for comment in ["255 V255", "256 V256"] {
        assert!(header.contains(comment), "no `{comment}` in the header");
    }
    assert_eq!(run_host(&d, "src", "pt_wide", &format!("{PRELUDE}{WIDE_C}")).trim(), "ok");
}

// ---- strict-ftz

const FTZ_TARGET: &str = "\n[targets.ftz]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nfp = \"strict-ftz\"\n";

const TINY: &str = "pub struct Tiny {
  @param(min: 0.0, max: 1.0, default: 1.0e-40)
  a: F32,
}

@export
pub flow tiny(x: F32 at sample, g: [Tiny; 2] at param) -> F32 at sample {
  x + g[1].a
}
";

/// 1.0e-40 as `F32` is 71362 times 2 to the power -149 (bits 0x000116c2).
const TINY_C: &str = r##"#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "pt_tiny.h"

int main(void) {
  pt_tiny_params p;
  uint32_t a, b;
  memset(&p, 0xA5, sizeof p);
  pt_tiny_params_default(&p);
  memcpy(&a, &p.g[0].a, sizeof a);
  memcpy(&b, &p.g[1].a, sizeof b);
  printf("%08x %08x", (unsigned)a, (unsigned)b);
  printf(" %d %d\n", pt_tiny_param_info[0].v.f.def == ldexp(71362.0, -149), pt_tiny_param_info[1].v.f.def == ldexp(71362.0, -149));
  return 0;
}
"##;

/// §15.5 ("`_param_info`（§14.2）の値は評価した値のままで、`_params_default` が書く値は 0 である"), for the leaves of an array of structs.
#[test]
fn under_strict_ftz_the_default_written_is_zero_and_the_table_keeps_the_value() {
    let targets = format!("{SRC_TARGET}{FTZ_TARGET}");
    let d = package("knob_ftz", &manifest("tiny", Some("pt_"), &targets), &[("main.onsa", TINY)]);
    for (target, want) in [("src", "000116c2 000116c2 1 1"), ("ftz", "00000000 00000000 1 1")] {
        built(&d, target);
        assert_eq!(run_host(&d, target, "pt_tiny", TINY_C).trim(), want, "{target}");
    }
}

// ---- the writes of the host and `_process` in one translation unit and with LTO

const PAIR: &str = "pub enum Mode: Ordinal {
  Low,
  Band,
  High,
}

pub struct Band {
  @param(min: 0.0, max: 100.0, default: 1.0)
  gain: F32,
  @param(default: Mode.Low)
  mode: Mode,
}

@export
pub flow mix(x: F32 at sample, eq: [Band; 2] at param) -> F32 at sample {
  let w = match eq[1].mode {
    Mode.Low => 1.0,
    Mode.Band => 2.0,
    Mode.High => 3.0,
  }
  x + eq[0].gain + eq[1].gain * 10.0 + w * 100.0
}
";

fn pair_c(source: &str) -> String {
    let d = package("knob_pair", &manifest("j4", Some("pt_"), SRC_TARGET), &[("main.onsa", source)]);
    built(&d, "src");
    read(&d, "src", "pt_j4.c")
}

#[test]
fn enum_values_name_survives_an_unrelated_const() {
    let name = |source: &str| {
        let c = pair_c(source);
        let mut tables = c.lines().filter_map(|l| l.strip_prefix("static const onsa_enum_value "));
        let (name, _) = tables.next().unwrap().split_once('[').unwrap();
        assert!(tables.next().is_none());
        name.to_owned()
    };
    assert_eq!(name(PAIR), name(&format!("pub const UNRELATED: U32 = 1\n{PAIR}")));
}

/// S-1515 case P requires both the layout checks and the fence before reading through the internal type.
#[test]
fn grouped_knobs_check_each_offset_and_fence_params_at_entry() {
    let c = pair_c(PAIR);
    for leaf in ["eq[0].gain", "eq[0].mode", "eq[1].gain", "eq[1].mode"] {
        assert!(c.contains(&format!("_Static_assert(offsetof(pt_mix_params, {leaf}) == offsetof(")), "{leaf}");
    }
    let (_, process) = c.split_once("int pt_mix_process(").unwrap();
    let (entry, _) = process.split_once("if (").unwrap();
    assert!(entry.contains("ONSA__FENCE(params);"), "{entry}");
}

/// The host writes the public `Params` and calls `_process` at once, the values known to the C compiler. By hand, x = 0.5: the defaults 0.5 + 1 + 10 + 100; (2, 3, High) 0.5 + 2 + 30 + 300; (4, 3, Band) 0.5 + 4 + 30 + 200.
const MIX_MAIN: &str = r##"static _Alignas(PT_MIX_ALIGN) unsigned char mem[PT_MIX_SIZE];
int main(void) {
  pt_mix* s = (pt_mix*)mem;
  pt_mix_params p;
  float x = 0.5f, y = 0.0f;
  int st;
  if (pt_mix_init(s, NULL, 48000.0f) != 0) return 1;
  pt_mix_params_default(&p);
  st = pt_mix_process(s, &p, &x, &y, 1);
  printf("%d %g\n", st, (double)y);
  p.eq[0].gain = 2.0f;
  p.eq[1].gain = 3.0f;
  p.eq[1].mode = 2;
  st = pt_mix_process(s, &p, &x, &y, 1);
  printf("%d %g\n", st, (double)y);
  p.eq[0].gain = 4.0f;
  p.eq[1].mode = 1;
  st = pt_mix_process(s, &p, &x, &y, 1);
  printf("%d %g\n", st, (double)y);
  st = pt_mix_process(s, NULL, &x, &y, 1);
  printf("%d %g\n", st, (double)y);
  return 0;
}
"##;

/// S-1515 (the decision of 2026-12-31, case P: `_process` reads the public `<p>_params` through the pointer of the internal type; the values of the host's writes are asked at `-O2` with clang and gcc-15, in one
/// translation unit and across two with LTO), §14.2 (a NULL `params` is the values given before).
#[test]
fn the_writes_of_the_host_reach_process_in_one_translation_unit_and_with_lto() {
    let d = package("knob_alias", &manifest("j4", Some("pt_"), SRC_TARGET), &[("main.onsa", PAIR)]);
    built(&d, "src");
    let want = "0 111.5\n0 332.5\n0 234.5\n0 234.5\n";
    let head = "#include <stddef.h>\n#include <stdio.h>\n";
    let one = format!("{head}#include \"pt_j4.c\"\n{MIX_MAIN}");
    let two = format!("{head}#include \"pt_j4.h\"\n{MIX_MAIN}");
    let unit = d.path("target/src/pt_j4.c");
    for cc in ["clang", "gcc-15"] {
        assert_eq!(compile_and_run(&d, "src", cc, &["-O2"], &one), want, "{cc}, one unit");
        assert_eq!(compile_and_run(&d, "src", cc, &["-O2", "-flto", &unit], &two), want, "{cc}, LTO");
    }
}
