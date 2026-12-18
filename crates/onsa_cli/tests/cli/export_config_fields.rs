//! The C API of the `init` inputs of an exported flow and the names of the public fields (W10-02 U2b/t; spec §14.2, S-112, S-1386, R-140). By hand from the text. Not written, because they are of other works:
//! the arguments and tables of `process` (W10-03), the events (W10-07), `@host` (W10-08); and the words of the diagnostics.

use std::process::Command;

use serde_json::Value;

use crate::test_support::{Dir, check, code_of, edits_of, fixes_of, offset, run, span_of};

/// The package `name` with `prefix` and `source` as `main.onsa`, built for `src`: the C source for the host with `Alloc` (`_new`, `_free`) and a bulk region.
fn package(tag: &str, (name, prefix): (&str, &str), source: &str) -> Dir {
    let target = "[targets.src]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic = \"poison\"\nprovides = [\"Alloc\"]\n\n[targets.src.memory]\nbulk = true\n";
    let d = Dir::bare(tag);
    let manifest =
        format!("[package]\nname = \"{name}\"\nedition = \"2026\"\n\n[export]\nprefix = \"{prefix}\"\n\n{target}");
    d.write("onsa.toml", &manifest);
    d.write("main.onsa", source);
    let out = run(d.root(), &["build", "--target", "src"]);
    assert_eq!(out.code, 0, "build: {}{}", out.stdout, out.stderr);
    d
}

/// Whether `text` compiles (no link) with `compiler`, `std` and `-pedantic -Werror`, the build directory on the include path.
fn compiles(d: &Dir, (compiler, std, file): (&str, &str, &str), text: &str) -> bool {
    let (src, include) = (d.file(file, text), d.path("target/src"));
    let args = [std, "-pedantic", "-Werror", "-fsyntax-only", "-I", &include, &src];
    let out = Command::new(compiler).args(args).output().unwrap_or_else(|e| panic!("`{compiler}` is needed: {e}"));
    out.status.success()
}

fn compiles_in_c99_and_cpp11(d: &Dir, text: &str) {
    assert!(compiles(d, ("clang", "-std=c99", "use.c"), text), "the program does not compile as C99");
    assert!(compiles(d, ("clang++", "-std=c++11", "use.cpp"), text), "the program does not compile as C++11");
}

/// The program `text` with the call `from` written as `to` does not compile as C99: a form that the header does not allow.
fn rejected(d: &Dir, text: &str, from: &str, to: &str) {
    assert!(text.contains(from), "no `{from}` in the program");
    assert!(!compiles(d, ("clang", "-std=c99", "bad.c"), &text.replace(from, to)), "the call `{to}` compiled");
}

/// Compiles `text` as C11 with `target/src/<stem>.c`, runs it (exit code 0) and gives what it printed.
fn run_c(d: &Dir, stem: &str, text: &str) -> String {
    let (src, exe, include) = (d.file("run.c", text), d.path("run"), d.path("target/src"));
    let args = ["-std=c11", "-O1", "-I", &include, &src, &format!("{include}/{stem}.c"), "-o", &exe];
    let cc = Command::new("clang").args(args).output().unwrap_or_else(|e| panic!("`clang` is needed: {e}"));
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the program");
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    String::from_utf8_lossy(&ran.stdout).trim().to_string()
}

/// `init` inputs of different types between and after the other inputs (`mix`, `blend`), a bulk region (`tap`), a `block` input too (`amp`), and the names `s`, `bulk`, `cfg`, `main`, `onsa_gain` (`named`).
const TONE: &str = r#"@export
pub flow mix(k: F32 at init, x: F32 at sample, n: U32 at init) -> F32 at sample { x * k + F32.round_from(n) }

@export
pub flow tap(x: F32 at sample, g: F32 at init) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 2)
  d * g
}

@export
pub flow amp(@param(min: 0.0, max: 4.0, default: 1.0) a: F32 at block, x: F32 at sample, base: F32 at init) -> F32 at sample { x * a + base }

@export
pub flow blend(a: I32 at init, x: F32 at sample, b: F32 at init, c: U32 at init, d: F64 at init) -> F32 at sample {
  x * b + F32.round_from(a) * 1000.0 + F32.round_from(c) * 10.0 + F32.round_from(d)
}

@export
pub flow named(s: F32 at init, bulk: F32 at init, cfg: F32 at init, main: F32 at init, onsa_gain: F32 at init, x: F32 at sample) -> F32 at sample {
  x + s + bulk * 10.0 + cfg * 100.0 + main * 1000.0 + onsa_gain * 10000.0
}
"#;

const USE_CONFIG: &str = r#"#include <stdio.h>
#include "tn_tone.h"
#include "tn_tone.h"
#define MEM(n, size) static union { double d; void* p; unsigned char b[size]; } n
static void show(const float* v) { printf("%.2f %.2f %.2f %.2f\n", v[0], v[1], v[2], v[3]); }
int main(void) {
  MEM(m, TN_MIX_SIZE); MEM(a, TN_AMP_SIZE); MEM(b, TN_BLEND_SIZE); MEM(n, TN_NAMED_SIZE);
  float in[4] = {1.0f, 2.0f, -4.0f, 0.5f}, out[4];
  tn_mix_config c = { 2.5f, 7u }, d;
  const tn_mix_config* cp = &c;
  tn_amp_config ac = { 0.5f };
  tn_amp_params p;
  tn_blend_config bc;
  tn_named_config nc;
  tn_mix* h;
  d.n = 3u; d.k = 0.5f;
  if (tn_mix_init((tn_mix*)m.b, 0, cp, 48000.0f) != 0 || tn_mix_process((tn_mix*)m.b, in, out, 4) != 0) return 1;
  show(out);
  if ((h = tn_mix_new(&d, 48000.0f)) == 0 || tn_mix_process(h, in, out, 4) != 0) return 2;
  show(out);
  tn_mix_free(h);
  tn_amp_params_default(&p);
  p.a = 2.0f;
  if (tn_amp_init((tn_amp*)a.b, 0, &ac, 48000.0f) != 0 || tn_amp_process((tn_amp*)a.b, &p, in, out, 4) != 0) return 3;
  show(out);
  bc.d = 0.25; bc.c = 5u; bc.b = 0.5f; bc.a = -3;
  if (tn_blend_init((tn_blend*)b.b, 0, &bc, 48000.0f) != 0 || tn_blend_process((tn_blend*)b.b, in, out, 4) != 0) return 4;
  show(out);
  nc.s = 1.0f; nc.bulk = 2.0f; nc.cfg = 3.0f; nc.main = 4.0f; nc.onsa_gain = 5.0f;
  if (tn_named_init((tn_named*)n.b, 0, &nc, 48000.0f) != 0 || tn_named_process((tn_named*)n.b, in, out, 4) != 0) return 5;
  show(out);
  return 0;
}
"#;

/// §14.2 ("Config は `const <p>_config* cfg` で受け取る…ホストはフィールドを名前で設定する", "公開の struct … の欄の C の名前は、Onsa の入力の名前のまま"), S-112, S-1386: a field for each `init` input in the order of the
/// declaration (`{ 2.5f, 7u }`), `_init` and `_new` take `const <p>_config*`, the old forms do not compile. Printed: `x * k + n`, `x * a + base`, `x * 0.5 - 3000 + 50 + 0.25` (set by name), `x + 54321` (fields 1 to 5).
#[test]
fn the_init_inputs_are_the_fields_of_a_config_that_init_and_new_take_by_pointer() {
    let d = package("config_fields", ("tone", "tn_"), TONE);
    let header = std::fs::read_to_string(d.path("target/src/tn_tone.h")).expect("the header");
    assert!(
        ["mix", "tap", "amp", "blend", "named"].iter().all(|n| header.contains(&format!("tn_{n}_config"))),
        "{header}"
    );
    compiles_in_c99_and_cpp11(&d, USE_CONFIG);
    let init = "tn_mix_init((tn_mix*)m.b, 0, cp, 48000.0f)";
    rejected(&d, USE_CONFIG, init, "tn_mix_init((tn_mix*)m.b, 0, 2.5f, 7u, 48000.0f)");
    rejected(&d, USE_CONFIG, init, "tn_mix_init((tn_mix*)m.b, 0, c, 48000.0f)");
    rejected(&d, USE_CONFIG, "tn_mix_new(&d, 48000.0f)", "tn_mix_new(0.5f, 3u, 48000.0f)");
    let want = "9.50 12.00 -3.00 8.25\n3.50 4.00 1.00 3.25\n2.50 4.50 -7.50 1.50\n-2949.25 -2948.75 -2951.75 -2949.50\n54322.00 54323.00 54317.00 54321.50";
    assert_eq!(run_c(&d, "tn_tone", USE_CONFIG), want);
}

const USE_NULL: &str = r#"#include <stdio.h>
#include "tn_tone.h"
#define MEM(n, size) static union { double d; void* p; unsigned char b[size]; } n
int main(void) {
  MEM(t, TN_TAP_SIZE); MEM(tb, TN_TAP_BULK_SIZE); MEM(m, TN_MIX_SIZE);
  float in[4] = {1.0f, 2.0f, -4.0f, 0.5f}, out[4] = {7.0f, 7.0f, 7.0f, 7.0f};
  tn_tap_config c = { 2.0f };
  tn_mix_config mc = { 1.0f, 1u };
  tn_tap* s = (tn_tap*)t.b;
  tn_mix* h;
  size_t i, left = 0;
  int r1, r3, r4, r5, r6;
  for (i = 0; i < sizeof t.b; i++) t.b[i] = 0xAA;
  r1 = tn_tap_init(s, tb.b, NULL, 48000.0f);
  for (i = 0; i < sizeof t.b; i++) left += t.b[i] != 0;
  r3 = tn_tap_process(s, in, out, 4);
  printf("%d %d %d | %g %g %g %g\n", r1, (int)left, r3, out[0], out[1], out[2], out[3]);
  r4 = tn_tap_init(s, NULL, &c, 48000.0f);
  r5 = tn_tap_init(s, tb.b, &c, 48000.0f);
  r6 = tn_tap_process(s, in, out, 4);
  printf("%d %d %d | %g %g %g %g\n", r4, r5, r6, out[0], out[1], out[2], out[3]);
  h = tn_mix_new(&mc, 48000.0f);
  printf("%d %d %d %d\n", tn_mix_init((tn_mix*)m.b, NULL, NULL, 48000.0f), tn_mix_new(NULL, 48000.0f) == NULL, tn_tap_new(NULL, 48000.0f) == NULL, h != NULL);
  tn_mix_free(h);
  return 0;
}
"#;

/// §14.2 ("要るのに NULL なら `_init` は 2 を返し、状態をゼロで埋めて未初期化の印を付ける（`_new` は NULL を返す）", "未初期化のインスタンスに対する `process` は…1 を返し"): a NULL `cfg` gives 2, no byte of the 0xAA state is left,
/// `process` gives 1 and 0s; a NULL `bulk` gives 2; both given: 0, and 0 0 2 4 (1, 2, -4, 0.5 delayed by 2, doubled). `mix` (no bulk) with a NULL `cfg`: 2; `_new` of a NULL `cfg`: NULL.
#[test]
fn a_null_config_is_a_2_of_init_and_a_null_of_new_and_the_state_is_not_initialized() {
    let d = package("config_null", ("tone", "tn_"), TONE);
    assert_eq!(run_c(&d, "tn_tone", USE_NULL), "2 0 1 | 0 0 0 0\n2 0 0 | 0 0 2 4\n2 1 1 1");
}

const USE_PLAIN: &str = r#"#include "pl_plain.h"
int main(void) {
  static union { double d; unsigned char b[PL_GAIN_SIZE]; } g;
  pl_gain* h;
  if (pl_gain_init((pl_gain*)g.b, 0, 48000.0f) != 0) return 1;
  h = pl_gain_new(48000.0f);
  pl_gain_free(h);
  return 0;
}
"#;

/// §14.2 ("`init` の入力の無い flow は `_config` を持たず、`_init` と `_new` は `cfg` を取らない"), S-112: `gain` has no `<p>_config`, and `_init(s, bulk, sample_rate)` and `_new(sample_rate)` are called as before; a `cfg` is an error.
#[test]
fn a_flow_with_no_init_input_has_no_config_and_init_and_new_take_none() {
    let flow = "@export\npub flow gain(x: F32 at sample) -> F32 at sample { x * 0.5 }\n";
    let d = package("config_none", ("plain", "pl_"), flow);
    let header = std::fs::read_to_string(d.path("target/src/pl_plain.h")).expect("the header");
    assert!(!header.contains("pl_gain_config"), "a config in pl_plain.h:\n{header}");
    compiles_in_c99_and_cpp11(&d, USE_PLAIN);
    rejected(&d, USE_PLAIN, "pl_gain_init((pl_gain*)g.b, 0, 48000.0f)", "pl_gain_init((pl_gain*)g.b, 0, 0, 48000.0f)");
}

/// The words of C (C23) and of C++ (C++23) that are no keyword of Onsa (§2.2): the keywords of C, those of C++ only, and the alternative spellings.
const KEYWORDS: &str = "auto case char default do double float goto inline int long register restrict short signed sizeof switch typedef \
    union unsigned void volatile alignas alignof bool constexpr nullptr static_assert thread_local typeof \
    typeof_unqual asm catch char8_t char16_t char32_t class concept const_cast consteval constinit co_await \
    co_return co_yield decltype delete dynamic_cast explicit export friend mutable namespace new noexcept operator \
    private protected public reinterpret_cast requires static_cast template this throw try typeid typename using \
    virtual wchar_t and and_eq bitand bitor compl not not_eq or or_eq xor xor_eq";

/// §14.2 ("export する flow の入力の名前（種類と数によらない）と `sample` の出力の struct の欄の名前が、C（C23 まで）か C++（C++23 まで）のキーワードか代替の綴りに当たれば E0320"), §2.3 ("位置は入力の名前で、修正候補は
/// 末尾に `_` を足した名前。出力の struct の欄は、位置は flow に書いた出力の型で、候補を出さず、note で欄を示す"), S-1386: each of the `KEYWORDS` as the one `sample` input of an exported flow is an E0320 at the name with one
/// candidate (the name with a `_` at its end, at the declaration and at the use). The field `class` of the output `Wide` is one with no candidate and a note that names `class` (the position: `no_candidate`).
#[test]
fn each_keyword_of_c_and_cpp_as_a_name_of_an_input_or_a_field_of_the_output_is_an_e0320() {
    let words: Vec<&str> = KEYWORDS.split_whitespace().collect();
    let mut src = String::new();
    for (i, w) in words.iter().enumerate() {
        src += &format!("@export\npub flow f{i}({w}: F32 at sample) -> F32 at sample {{ {w} * 0.5 }}\n\n");
    }
    let d = Dir::pkg("export_keyword_table");
    d.write("main.onsa", &src);
    let diags: Vec<Value> = check(&d.arg()).into_iter().filter(|d| code_of(d) == "E0320").collect();
    assert_eq!(diags.len(), words.len(), "one E0320 for each keyword: {diags:?}");
    for (i, w) in words.iter().enumerate() {
        let (line, col) = (3 * i + 2, 9 + format!("f{i}").len() + 2);
        let found = diags.iter().find(|d| span_of(&d["span"]).line == line as u64);
        let found = found.unwrap_or_else(|| panic!("no E0320 at the line {line} for `{w}`: {diags:?}"));
        let s = span_of(&found["span"]);
        let named = &src[offset(&src, (line, col))..offset(&src, (s.end_line as usize, s.end_col as usize))];
        assert_eq!((s.col as usize, named), (col, *w), "{found}");
        let edits = edits_of(fixes_of(found)[0]);
        assert!(
            fixes_of(found).len() == 1 && edits.len() == 2 && edits.iter().all(|e| e.replace == format!("{w}_")),
            "{found}"
        );
    }
    let wide = "pub struct Wide {\n  class: F32,\n  y: F32,\n}\n\n@export\npub flow split(x: F32 at sample) -> Wide at sample { Wide { class: x, y: x } }\n";
    d.write("main.onsa", wide);
    let diags: Vec<Value> = check(&d.arg()).into_iter().filter(|d| code_of(d) == "E0320").collect();
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(fixes_of(&diags[0]).is_empty(), "no candidate for the field of an output: {}", diags[0]);
    let notes = diags[0]["notes"].as_array().expect("notes");
    assert!(notes.iter().any(|n| n["message"].as_str().is_some_and(|m| m.contains("class"))), "{}", diags[0]);
}
