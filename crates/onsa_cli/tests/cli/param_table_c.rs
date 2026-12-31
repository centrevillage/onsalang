//! The tables of the C API of an exported flow: `<p>_param_info`, `<p>_param_index`, and the tables of the events and of `@host` that a flow with none has (W10-03 U2/t; spec §14.2 the table of the names, "表とマクロ
//! （… ）は全ての flow に置く", and `onsa_param_info`; §11.7 `@param` and the number of an `id`; S-87, S-104, S-112, S-587, R-99). By hand from the text; no golden. The numbers are FNV-1a of the `id`, low 30 bits
//! (§11.7). The rows are found by `_param_index` of their number, not by the place in the table (S-1388). Not written, because of other works: `process` (U1), the wrapper of an exported fn (U3), the events (W10-07), `@host`
//! (W10-08), the runtime (W10-04); the rules of `id` are in tests/spec/negative/param_id_rules.onsa.

use std::process::Command;

use crate::package_header_files::{SRC_TARGET, built, compiles_in_c99_and_cpp11, manifest, package};
use crate::test_support::{Dir, check, code_of};

/// Compiles `text` as C11 with `target/src/<stem>.c`, runs it (exit code 0) and gives what it printed.
fn run_c(d: &Dir, stem: &str, text: &str) -> String {
    let (src, exe, include) = (d.file("run.c", text), d.path("run"), d.path("target/src"));
    let unit = format!("{include}/{stem}.c");
    let cc = Command::new("clang")
        .args(["-std=c11", "-O1", "-I", &include, &src, &unit, "-o", &exe])
        .output()
        .unwrap_or_else(|e| panic!("the C compiler `clang` is needed: {e}"));
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the program");
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    String::from_utf8_lossy(&ran.stdout).trim().to_string()
}

/// `tone`: one `@param` of each type (§11.7), with the keys written (`cutoff`, `span`) and without `step`. `renamed`: `freq` keeps the `id` `cutoff`, and `amount` has the `id` `freq`.
const TABLE_SOURCE: &str = r##"@export
pub flow tone(
  x: F32 at sample,
  @param(min: 20.0, max: 20000.0, default: 1000.0, step: 0.1, unit: "Hz", label: "Cutoff", scale: "log")
  cutoff: F32 at param,
  @param(min: 0.0, max: 1.0, default: 0.5)
  mix: F32 at param,
  @param(min: 0.0, max: 1.0, default: 0.1)
  trim: F64 at param,
  @param(min: 0, max: 100, default: 3)
  steps: I8 at param,
  @param(min: -10, max: 100, default: -2)
  shift: I16 at param,
  @param(min: 0, max: 100, default: 4)
  count: I32 at param,
  @param(min: -10, max: 10, default: 2, step: 2)
  span: I32 at param,
  @param(min: 0, max: 100, default: 3)
  taps: U8 at param,
  @param(min: 0, max: 100, default: 7)
  bins: U16 at param,
  @param(min: 0, max: 20000000, default: 16777217)
  big: U32 at param,
  @param(default: true)
  on: Bool at param,
) -> F32 at sample {
  if on { x * mix * cutoff } else { x }
}

@export
pub flow renamed(
  x: F32 at sample,
  @param(min: 0.0, max: 1.0, default: 0.5, id: "cutoff")
  freq: F32 at param,
  @param(min: 0.0, max: 1.0, default: 0.5, id: "freq")
  amount: F32 at param,
) -> F32 at sample {
  x * freq * amount
}
"##;

/// The program of the host: each row (kind, values, text keys, number, offset), `_param_index`, a value written at the `offset`. An unwritten `unit` is `""` (§14.2) and the default `label` here is the input name (§11.7).
/// An unwritten `step` is 0 for floats and 1 for integers. It prints `ok`, or the rows and the fields that differ.
const TABLE_C: &str = r##"#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "pt_ptab.h"
#include "pt_ptab.h"

static int bad = 0;

static void need(int ok, const char* row, const char* what) {
  if (!ok) {
    printf("%s: %s\n", row, what);
    bad++;
  }
}

static int same(const char* a, const char* b) { return a != NULL && strcmp(a, b) == 0; }

/* The row of `index` (the result of `_param_index` of `number`), with its name, id and number checked; NULL if there is no such row. */
static const onsa_param_info* row(const onsa_param_info* info, int count, int index, const char* name, const char* id, uint32_t number) {
  if (index < 0 || index >= count) {
    need(0, name, "index");
    return NULL;
  }
  need(info[index].number == number && same(info[index].id, id) && same(info[index].name, name), name, "name, id or number");
  return &info[index];
}

static void floats(const onsa_param_info* p, const char* n, uint32_t kind, uint32_t scale, const char* unit, const char* label, double mn, double mx, double def, double step) {
  if (p == NULL) return;
  need(p->kind == kind && p->v.f.scale == scale, n, "kind or scale");
  need(same(p->unit, unit) && same(p->label, label), n, "unit or label");
  need(p->v.f.min == mn && p->v.f.max == mx && p->v.f.def == def && p->v.f.step == step, n, "min, max, def or step");
}

static void ints(const onsa_param_info* p, const char* n, uint32_t kind, int64_t mn, int64_t mx, int64_t def, int64_t step) {
  if (p == NULL) return;
  need(p->kind == kind && p->v.i.scale == ONSA_PARAM_LINEAR, n, "kind or scale");
  need(same(p->unit, "") && same(p->label, n), n, "unit or label");
  need(p->v.i.min == mn && p->v.i.max == mx && p->v.i.def == def && p->v.i.step == step, n, "min, max, def or step");
}

/* The row of the input `f` of `pt_tone` (its `id` is its name), found by its number, with the offset of its field. */
#define ROW(p, f, number) \
  do { \
    p = row(t, 11, pt_tone_param_index(number), #f, #f, number); \
    if (p != NULL) need(p->offset == (uint32_t)offsetof(pt_tone_params, f), #f, "offset"); \
  } while (0)

int main(void) {
  const onsa_param_info* t = pt_tone_param_info;
  const onsa_param_info* p;
  const onsa_param_info* mix;
  const onsa_param_info* r = pt_renamed_param_info;
  pt_tone_params params;
  float quarter = 0.25f;
  int i;
  need(PT_TONE_PARAM_COUNT == 11 && PT_RENAMED_PARAM_COUNT == 2, "tone", "count");
  if (PT_TONE_PARAM_COUNT != 11 || PT_RENAMED_PARAM_COUNT != 2) return 0;
  ROW(p, cutoff, 0x2b62f120u);
  floats(p, "cutoff", ONSA_PARAM_F32, ONSA_PARAM_LOG, "Hz", "Cutoff", 20.0, 20000.0, 1000.0, (double)0.1f);
  ROW(mix, mix, 0x178f5b61u);
  floats(mix, "mix", ONSA_PARAM_F32, ONSA_PARAM_LINEAR, "", "mix", 0.0, 1.0, 0.5, 0.0);
  ROW(p, trim, 0x35943bc9u);
  floats(p, "trim", ONSA_PARAM_F64, ONSA_PARAM_LINEAR, "", "trim", 0.0, 1.0, 0.1, 0.0);
  ROW(p, steps, 0x2c35b134u);
  ints(p, "steps", ONSA_PARAM_I8, 0, 100, 3, 1);
  ROW(p, shift, 0x14019347u);
  ints(p, "shift", ONSA_PARAM_I16, -10, 100, -2, 1);
  ROW(p, count, 0x39b1ddf4u);
  ints(p, "count", ONSA_PARAM_I32, 0, 100, 4, 1);
  ROW(p, span, 0x290182c1u);
  ints(p, "span", ONSA_PARAM_I32, -10, 10, 2, 2);
  ROW(p, taps, 0x344ac703u);
  ints(p, "taps", ONSA_PARAM_U8, 0, 100, 3, 1);
  ROW(p, bins, 0x3a534ab7u);
  ints(p, "bins", ONSA_PARAM_U16, 0, 100, 7, 1);
  ROW(p, big, 0x13cacdb9u);
  ints(p, "big", ONSA_PARAM_U32, 0, 20000000, 16777217, 1);
  ROW(p, on, 0x21342fd0u);
  if (p != NULL) need(p->kind == ONSA_PARAM_BOOL && p->v.b.def && same(p->unit, "") && same(p->label, "on"), "on", "kind, def, unit or label");
  /* Every row is found by its own number, and the numbers that no row has are -1. */
  for (i = 0; i < 11; i++) need(pt_tone_param_index(t[i].number) == i, "tone", "index of a row");
  need(pt_tone_param_index(0u) == -1 && pt_tone_param_index(0x7fffffffu) == -1 && pt_tone_param_index(0xffffffffu) == -1, "tone", "index of 0, 0x7fffffff, 0xffffffff");
  need(pt_tone_param_index(0x2b62f11fu) == -1 && pt_tone_param_index(0x2b62f121u) == -1, "tone", "index of a number next to cutoff");
  /* A value written at `offset` is the field. */
  memset(&params, 0, sizeof params);
  if (mix != NULL) memcpy((unsigned char*)&params + mix->offset, &quarter, sizeof quarter);
  need(params.mix == 0.25f, "mix", "write at offset");
  /* The number is of the `id`, not of the name: `freq` has the id of `cutoff`, and `amount` the id `freq`. */
  p = row(r, 2, pt_renamed_param_index(0x2b62f120u), "freq", "cutoff", 0x2b62f120u);
  if (p != NULL) need(p->offset == (uint32_t)offsetof(pt_renamed_params, freq), "freq", "offset");
  p = row(r, 2, pt_renamed_param_index(0x0db3dbf7u), "amount", "freq", 0x0db3dbf7u);
  if (p != NULL) need(p->offset == (uint32_t)offsetof(pt_renamed_params, amount), "amount", "offset");
  need(pt_renamed_param_index(0x3785ce49u) == -1, "renamed", "the number of the name amount");
  if (bad == 0) printf("ok\n");
  return 0;
}
"##;

/// §14.2, §11.7, S-87, S-104, S-587 (the `onsa_param_info` of the `@param` of each type, the number of an `id`, `_param_index`, the `offset` of the field of `Params`): the program of the host reads the tables of `tone`
/// and `renamed` and finds what the text says; the header is read by C99 and C++11 with `-pedantic -Werror`, and the program runs against the C of the package.
#[test]
fn the_table_of_params_has_the_values_the_numbers_and_the_offsets_of_the_inputs() {
    let d = package("param_table", &manifest("ptab", Some("pt_"), SRC_TARGET), &[("main.onsa", TABLE_SOURCE)]);
    built(&d, "src");
    compiles_in_c99_and_cpp11(&d, "src", TABLE_C);
    assert_eq!(run_c(&d, "pt_ptab", TABLE_C), "ok");
}

const EMPTY_SOURCE: &str = r##"@export
pub flow plain(x: F32 at sample) -> F32 at sample { x * 0.5 }

@export
pub flow levelled(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) level: F32 at param) -> F32 at sample { x * level }
"##;

const EMPTY_C: &str = r##"#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "pt_empty.h"
#include "pt_empty.h"

static int bad = 0;

static void need(int ok, const char* flow, const char* what) {
  if (!ok) {
    printf("%s: %s\n", flow, what);
    bad++;
  }
}

/* The tables of a flow with no events and no `@host` are of length 0 and are defined (they link), and `_latency` is 0 before `init` and after it. */
#define EMPTY_TABLES(P, p) \
  do { \
    static union { double d; void* q; unsigned char b[PT_##P##_SIZE + 1]; } mem; \
    pt_##p* s = (pt_##p*)mem.b; \
    const onsa_host_info* hosts = pt_##p##_host_info; \
    const onsa_event_in_info* events = pt_##p##_event_in_info; \
    const onsa_param_info* params = pt_##p##_param_info; \
    (void)hosts, (void)events, (void)params; \
    need(PT_##P##_HOST_COUNT == 0 && PT_##P##_EVENT_IN_COUNT == 0 && PT_##P##_OUT_EVENTS_PER_FRAME == 0, #p, "counts"); \
    need(PT_##P##_EVENT_OUT_KIND == ONSA_EVENT_NONE && ONSA_EVENT_NONE == 0, #p, "event out kind"); \
    need(pt_##p##_latency(s) == 0 && pt_##p##_init(s, 0, 48000.0f) == 0 && pt_##p##_latency(s) == 0, #p, "latency"); \
  } while (0)

int main(void) {
  EMPTY_TABLES(PLAIN, plain);
  EMPTY_TABLES(LEVELLED, levelled);
  /* A flow with no `@param` has a table of length 0 and no number; one with a `@param` finds its own number. */
  need(PT_PLAIN_PARAM_COUNT == 0 && pt_plain_param_index(0u) == -1 && pt_plain_param_index(0x1b99e7ddu) == -1, "plain", "param");
  need(PT_LEVELLED_PARAM_COUNT == 1 && pt_levelled_param_index(0x1b99e7ddu) == 0 && pt_levelled_param_index(0u) == -1, "levelled", "param");
  if (bad == 0) printf("ok\n");
  return 0;
}
"##;

/// §14.2 ("表とマクロ（`_param_info`（長さ 0）・`<P>_PARAM_COUNT`・`_param_index`（常に -1）、`_host_info`、イベントの表）は全ての flow に置く", "`@latency` が無ければ 0。未初期化なら 0"), S-112, S-580: a flow with no `@param`,
/// event or `@host` has the counts 0, `ONSA_EVENT_NONE` for the output of events, tables that link, `_param_index` of -1 and `_latency` 0; a flow with a `@param` and no event finds its own number.
#[test]
fn a_flow_with_no_param_event_or_host_has_the_tables_of_length_zero_and_a_latency_of_zero() {
    let d = package("param_empty", &manifest("empty", Some("pt_"), SRC_TARGET), &[("main.onsa", EMPTY_SOURCE)]);
    built(&d, "src");
    compiles_in_c99_and_cpp11(&d, "src", EMPTY_C);
    assert_eq!(run_c(&d, "pt_empty", EMPTY_C), "ok");
}

/// §11.7 ("`Bool` の入力に書けるのは `default`…、`unit`、`label`、`id` だけ"), §14.2 (`v.b.def`), R-99, S-87: the export of a flow with a `Bool` `@param` beside a number builds (E0200 until the table has a `Bool`),
/// and its header is read by C99 and C++11 with `-pedantic -Werror`.
#[test]
fn a_flow_with_a_bool_param_is_exported() {
    let source = "@export
pub flow mixed(
  x: F32 at sample,
  @param(min: 0.0, max: 1.0, default: 0.5)
  level: F32 at param,
  @param(default: false, unit: \"on/off\", label: \"Mute\", id: \"mute\")
  mute: Bool at param,
) -> F32 at sample {
  if mute { 0.0 } else { x * level }
}
";
    let d = package("param_bool", &manifest("bools", Some("pt_"), SRC_TARGET), &[("main.onsa", source)]);
    built(&d, "src");
    let program = "#include \"pt_bools.h\"
int main(void) {
  const onsa_param_info* mute = &pt_mixed_param_info[pt_mixed_param_index(0x16069f54u)];
  return mute->kind == ONSA_PARAM_BOOL && !mute->v.b.def ? 0 : 1;
}
";
    compiles_in_c99_and_cpp11(&d, "src", program);
}

/// The E0809 of two parameters whose numeric IDs collide has a note that points at the other
/// one (§11.7: the note tells to change `id`), which the case files cannot pin (the runner of
/// the cases does not compare notes). The input is the case file
/// `tests/spec/negative/param_id_rules.onsa` (read where it is); the test counts the notes and
/// does not read their words, which the spec does not fix (W10-03 U2/b, L1).
#[test]
fn a_collision_of_numeric_ids_has_a_note() {
    let path = format!("{}/../../tests/spec/negative/param_id_rules.onsa", env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(&path).expect("the case file");
    let heads =
        ["pub flow numbers_of_two_names(", "pub flow numbers_of_two_ids(", "pub flow number_of_a_name_and_an_id("];
    let lines: Vec<u64> =
        src.lines().zip(1u64..).filter(|(l, _)| heads.iter().any(|h| l.contains(h))).map(|(_, n)| n).collect();
    assert_eq!(lines.len(), heads.len(), "the three flows of a collision: {lines:?}");
    let diags: Vec<serde_json::Value> = check(&path).into_iter().filter(|d| code_of(d) == "E0809").collect();
    for line in lines {
        let d = diags
            .iter()
            .find(|d| d["span"]["line"].as_u64() == Some(line))
            .unwrap_or_else(|| panic!("no E0809 on line {line}: {diags:?}"));
        assert!(d["notes"].as_array().is_some_and(|n| !n.is_empty()), "the E0809 on line {line} has no note: {d}");
    }
}
