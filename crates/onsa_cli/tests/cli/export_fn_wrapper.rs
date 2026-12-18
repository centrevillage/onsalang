//! The C wrapper of an exported function: it returns the status as an `int` and writes the result to the last `T* out` (spec §14.2 "export した関数は状態の `int`（0: ok、1: panic）を返し、返り値は最後の引数の
//! 出力ポインタに書く"; §9.2 "export された関数"; the closed list of names of §14.2; S-92, S-408, S-1386, R-89 (1), R-107, R-121, R-621; W10-03 U3/t). By hand from the text: the package `voice` with `prefix = "vc_"`
//! (§14.2, §15.3) has the function `util.version` of the example and the functions of `SHAPES`; a C host calls them through the generated C and prints the status and the result.
//! Not written, because the spec does not fix it: the spelling of the names of the parameters in the header (S-1392), the words of the comments, and the value of the `inout` arguments after a call that panicked (§9.2:
//! "約束しない"). The name `out` of the example is not read. A trap, a reset or a halt cannot be called with a panic on this machine, so only the calls that return are run for them.

use std::process::Command;

use crate::package_header_files::{built, compiles_in_c99_and_cpp11, manifest, package, read};
use crate::test_support::Dir;

/// The module `main`: scalars (`Bool`, `F64`), a `Span` beside a parameter that looks like its length (R-621), a parameter `out`, parameters `_`, the names of C and C++ (`register`, `class`, `uint32_t`, `int32_t`),
/// the name `in_` (its length is not `in__len`), `inout` scalars and `inout` `Span`s, a function with no result, a call of a generic function, a closure, a function of another module and a panic in it.
const MAIN: &str = r##"use util
@export
pub fn nothing() { }
@export
pub fn boom(x: U32) -> U32 { x + 4294967295 }
@export
pub fn is_big(x: F32) -> Bool { x > 1.0 }
@export
pub fn pick(flag: Bool, a: U32, b: U32) -> U32 { if flag { a } else { b } }
@export
pub fn mean(x: F32, y: F32) -> F64 { ((x + y) as F64) * 0.5 }
@export
pub fn f(x: Span[F32], x_len: U32) -> U32 { x.len() * 100 + x_len }
@export
pub fn echo(out: U32) -> U32 { out + 1 }
@export
pub fn last(out: Span[F32], out_len: U32) -> F32 { out[out_len - 1] }
@export
pub fn wild(_: F32, _: U32) -> U32 { 7 }
@export
pub fn wild_span(_: Span[F32], _: Span[F32]) -> U32 { 8 }

@export
pub fn kw(register: U32, class: U32, uint32_t: U32, int32_t: U32) -> U32 {
  register + class * 10 + uint32_t * 100 + int32_t * 1000
}
@export
pub fn kw_span(class: Span[F32], uint32_t: Span[F32]) -> F32 { class[0] + uint32_t[0] }
@export
pub fn under(in_: Span[F32]) -> F32 { in_[0] }

@export
pub fn bump(inout n: U32, by: U32) -> U32 {
  n = n + by
  n
}
@export
pub fn bump_only(inout n: U32) { n = n + 1 }

@export
pub fn scale(inout xs: Span[F32], k: F32) {
  for i in 0..<xs.len() { xs[i] = xs[i] * k }
}

@export
pub fn scale_sum(inout xs: Span[F32], k: F32) -> F32 {
  var s = 0.0
  for i in 0..<xs.len() {
    xs[i] = xs[i] * k
    s = s + xs[i]
  }
  s
}
@export
pub fn peek(xs: Span[F32], i: U32) -> F32 { xs[i] }

fn first_of[T: Copy](xs: Span[T]) -> T { xs[0] }

fn apply(h: fn!(U32) -> U32, x: U32) -> U32 { h.(x) }

fn halve_all(inout xs: Span[F32]) {
  for i in 0..<xs.len() { xs[i] = xs[i] * 0.5 }
}
@export
pub fn head(xs: Span[F32]) -> F32 { first_of(xs) }

@export
pub fn shifted(x: U32, by: U32) -> U32 {
  apply(fn(a: U32) -> U32 { a + by }, x)
}
@export
pub fn doubled(x: U32) -> U32 { util.double(x) }

@export
pub fn halve(inout xs: Span[F32]) -> U32 {
  halve_all(inout xs)
  xs.len()
}
"##;

/// The module `util`: the function of the example of §14.2 (the C name `vc_version`) and a function of the module that a function of `main` calls.
const UTIL: &str = "@export\npub fn version() -> U32 { 2 }\n\npub fn double(x: U32) -> U32 { x * 2 }\n";

/// The exported functions with the number of the parameters of the C function and the type of the last one (§14.2: a `Span` is a pointer and a length, an `inout` scalar is a pointer, the pointer `out` of the
/// type of the result is last when there is a result; `-` is no type). The C name is `vc_` and the name.
const SHAPES: &str = "version 1 uint32_t*, nothing 0 -, boom 2 uint32_t*, is_big 2 bool*, pick 4 uint32_t*, mean 3 double*, f 4 uint32_t*,
    echo 2 uint32_t*, last 4 float*, wild 3 uint32_t*, wild_span 5 uint32_t*, kw 5 uint32_t*, kw_span 5 float*, under 3 float*, bump 3 uint32_t*,
    bump_only 1 uint32_t*, scale 3 float, scale_sum 4 float*, peek 4 float*, head 3 float*, shifted 3 uint32_t*, doubled 2 uint32_t*, halve 3 uint32_t*";

/// The rows of `SHAPES`: the name, the number of parameters and the type of the last one.
fn shapes() -> Vec<(&'static str, usize, &'static str)> {
    let row = |r: &'static str| {
        let w: Vec<&str> = r.split_whitespace().collect();
        (w[0], w[1].parse().unwrap(), if w[2] == "-" { "" } else { w[2] })
    };
    SHAPES.split(',').map(row).collect()
}

/// The host, as far as the calls that return (the macros `U`, `F`, `D` and `B` start the result at a value the call would change, call and print `name status result`; a call that panics leaves it).
/// It is a program of C99 and C++11 (`-pedantic -Werror`), and a program of C11 when it is linked with the generated C.
const HOST_RETURNS: &str = r##"#include <stdio.h>
#include <stdbool.h>
#include "vc_voice.h"
#define U(name, call) do { uint32_t r = 7777u; int st = call; printf("%s %d %u\n", name, st, (unsigned)r); } while (0)
#define F(name, call) do { float r = 99.0f; int st = call; printf("%s %d %g\n", name, st, (double)r); } while (0)
#define D(name, call) do { double r = 99.0; int st = call; printf("%s %d %g\n", name, st, r); } while (0)
#define B(name, init, call) do { bool r = init; int st = call; printf("%s %d %d\n", name, st, r ? 1 : 0); } while (0)
int main(void) {
  float xs[4] = {1.0f, 2.0f, 3.0f, 4.0f};
  float ys[2] = {1.5f, 2.5f};
  uint32_t n = 10u;
  int st;
  U("version", vc_version(&r));
  st = vc_nothing();
  printf("nothing %d\n", st);
  B("is_big_hi", false, vc_is_big(2.0f, &r));
  B("is_big_lo", true, vc_is_big(0.5f, &r));
  U("pick_true", vc_pick(true, 5u, 6u, &r));
  U("pick_false", vc_pick(false, 5u, 6u, &r));
  D("mean", vc_mean(1.0f, 2.0f, &r));
  U("f", vc_f(xs, 3u, 9u, &r));
  U("echo", vc_echo(41u, &r));
  F("last", vc_last(xs, 4u, 2u, &r));
  U("wild", vc_wild(1.5f, 3u, &r));
  U("wild_span", vc_wild_span(xs, 4u, ys, 2u, &r));
  U("kw", vc_kw(1u, 2u, 3u, 4u, &r));
  F("kw_span", vc_kw_span(ys, 2u, ys + 1, 1u, &r));
  F("under", vc_under(xs, 4u, &r));
  U("bump", vc_bump(&n, 5u, &r));
  printf("n %u\n", (unsigned)n);
  st = vc_bump_only(&n);
  printf("bump_only %d %u\n", st, (unsigned)n);
  st = vc_scale(xs, 4u, 2.0f);
  printf("scale %d %g %g %g %g\n", st, (double)xs[0], (double)xs[1], (double)xs[2], (double)xs[3]);
  F("scale_sum", vc_scale_sum(xs, 4u, 0.5f, &r));
  printf("xs %g %g %g %g\n", (double)xs[0], (double)xs[1], (double)xs[2], (double)xs[3]);
  F("peek", vc_peek(xs, 4u, 2u, &r));
  F("head", vc_head(xs, 4u, &r));
  U("shifted", vc_shifted(10u, 5u, &r));
  U("doubled", vc_doubled(21u, &r));
  U("halve", vc_halve(xs, 4u, &r));
  printf("xs %g %g %g %g\n", (double)xs[0], (double)xs[1], (double)xs[2], (double)xs[3]);
  U("boom_ok", vc_boom(0u, &r));
"##;

/// The calls that panic (§9.2): an index out of range, the `+` of `boom` and the `*` of a function of another module that `doubled` calls.
const HOST_PANICS: &str = r##"  F("peek_out_of_range", vc_peek(xs, 4u, 9u, &r));
  U("boom", vc_boom(1u, &r));
  U("doubled_overflow", vc_doubled(3000000000u, &r));
"##;

/// A call after the panics: a function has no state to poison (§9.2, §14.2).
const HOST_END: &str = r##"  U("version_last", vc_version(&r));
  return 0;
}
"##;

/// What `HOST_RETURNS` prints: the status 0 and the result.
const PRINTED_RETURNS: &str = "version 0 2
nothing 0
is_big_hi 0 1
is_big_lo 0 0
pick_true 0 5
pick_false 0 6
mean 0 1.5
f 0 309
echo 0 42
last 0 2
wild 0 7
wild_span 0 8
kw 0 4321
kw_span 0 4
under 0 1
bump 0 15
n 15
bump_only 0 16
scale 0 2 4 6 8
scale_sum 0 10
xs 1 2 3 4
peek 0 3
head 0 1
shifted 0 15
doubled 0 42
halve 0 4
xs 0.5 1 1.5 2
boom_ok 0 4294967295
";

/// What `HOST_PANICS` prints: the status 1 and the result as it was before the call (`99` and `7777`: a call that panicked does not write it, §9.2).
const PRINTED_PANICS: &str = "peek_out_of_range 1 99
boom 1 7777
doubled_overflow 1 7777
";

const PRINTED_END: &str = "version_last 0 2\n";

/// The target `t` of the host with the `panic` setting.
fn target(panic: &str) -> String {
    format!("\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic = \"{panic}\"\n")
}

/// The package `voice` built for the target `t` with the `panic` setting.
fn voice_functions(tag: &str, panic: &str) -> Dir {
    let files = [("main.onsa", MAIN), ("util.onsa", UTIL)];
    let d = package(tag, &manifest("voice", Some("vc_"), &target(panic)), &files);
    built(&d, "t");
    d
}

/// The host text with or without the calls that panic, and what it prints.
fn host(with_panics: bool) -> (String, String) {
    let (mut text, mut printed) = (HOST_RETURNS.to_string(), PRINTED_RETURNS.to_string());
    if with_panics {
        text += HOST_PANICS;
        printed += PRINTED_PANICS;
    }
    (text + HOST_END, printed + PRINTED_END)
}

/// Compiles `text` with the generated C of `d` (C11, linked) and runs it: what it printed.
fn run_host(d: &Dir, text: &str) -> String {
    run_c(d, text, &[d.path("target/t/vc_voice.c")])
}

fn run_c(d: &Dir, text: &str, extra: &[String]) -> String {
    let (src, exe, dir) = (d.file("host.c", text), d.path("host"), d.path("target/t"));
    let args = ["-std=c11", "-O1", "-I", &dir, &src, "-o", &exe];
    let cc = Command::new("clang").args(args).args(extra).output().unwrap_or_else(|e| panic!("clang is needed: {e}"));
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the host program");
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    String::from_utf8_lossy(&ran.stdout).into_owned()
}

/// The declaration of the function `name` in the header with the white space collapsed: the words before its name on the line, and the text from its name to the `;` (a space before a `*` is dropped). The first
/// place where the name follows the type `int` is the declaration (a comment may say the name).
fn declaration(header: &str, name: &str) -> (String, String) {
    let squeezed = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ").replace(" *", "*");
    header
        .match_indices(&format!("vc_{name}("))
        .map(|(at, _)| {
            (
                squeezed(header[..at].rsplit('\n').next().unwrap_or("")),
                squeezed(header[at..].split(';').next().unwrap_or("")),
            )
        })
        .find(|(before, _)| before == "int")
        .unwrap_or_else(|| panic!("vc_voice.h declares no `int vc_{name}(…)`:\n{header}"))
}

/// The parameters of a collapsed declaration: the number of them and the type of the last one (its name, when it has one, is dropped).
fn parameters(decl: &str) -> (usize, String) {
    let inside =
        decl.split_once('(').and_then(|(_, rest)| rest.rsplit_once(')')).map_or("", |(inside, _)| inside).trim();
    if inside.is_empty() || inside == "void" {
        return (0, String::new());
    }
    let all: Vec<&str> = inside.split(',').collect();
    let last = all[all.len() - 1].trim();
    let ty = match last.rfind('*') {
        Some(i) => &last[..=i],
        None => last.rsplit_once(' ').map_or(last, |(ty, _)| ty),
    };
    (all.len(), ty.trim().to_string())
}

/// §14.2 (the type of the function is `int`; the last parameter of a function with a result is the pointer `T* out` of the type of the result and a function with no result takes none): the header declares
/// every function of `SHAPES` as `int vc_<name>(…)`, with the number of parameters and the type of the last one of the table.
fn assert_declarations(header: &str) {
    for (name, count, last) in shapes() {
        let (_, decl) = declaration(header, name);
        assert_eq!(parameters(&decl), (count, last.to_string()), "the parameters of vc_{name}: {decl}");
    }
}

/// §14.2 (the example `int vc_version(uint32_t* out)`), §9.2 (`panic = "poison"`: the call that panics returns 1 and writes no result; a function has no state, so the next call is as the first), S-92, S-408, R-89 (1), R-621:
/// a C99 and a C++11 program with the calls of `SHAPES` compiles with the header, and the C11 program with the generated C prints the status 0 and the result of each call that returns and the status 1 and no result for the
/// calls that panic (a `Span` index out of range, an overflow in the function itself, an overflow in a function of another module).
#[test]
fn the_exported_functions_return_the_status_and_write_the_result_to_the_out_pointer() {
    let d = voice_functions("fn_out_poison", "poison");
    let header = read(&d, "t", "vc_voice.h");
    assert_declarations(&header);
    let before = header.split_once("int vc_").unwrap().0;
    let comment = before.trim_end().strip_suffix("*/").unwrap().rsplit_once("/*").unwrap().1;
    assert!(comment.contains("ok") && comment.contains("panic"), "{comment}");
    let (text, printed) = host(true);
    compiles_in_c99_and_cpp11(&d, "t", &text);
    assert_eq!(run_host(&d, &text), printed);
}

/// §14.2, S-1386, S-1392: the names that can stay take precedence over renamings.
#[test]
fn header_parameters_avoid_reserved_names_and_keep_user_suffixes() {
    let source = "@export
pub fn f(uint32_t: U32, uint32_t_1: U32, class: U32, class_1: U32) -> U32 {
  uint32_t + uint32_t_1 + class + class_1
}
@export
pub fn macros(math_errhandling: U32, errno: U32) -> U32 { math_errhandling * 10 + errno }
@export
pub fn prefixes(onsa_x: U32, gonsa_x: U32, onsa: Span[F32]) -> U32 { onsa_x + gonsa_x + onsa.len() }
";
    let d = package("fn_reserved", &manifest("voice", Some("vc_"), &target("poison")), &[("main.onsa", source)]);
    built(&d, "t");
    let header = read(&d, "t", "vc_voice.h");
    let (_, f) = declaration(&header, "f");
    let args: Vec<_> = f.split(',').map(str::trim).collect();
    assert_eq!(args[1], "uint32_t uint32_t_1");
    assert_eq!(args[3], "uint32_t class_1");
    let (_, prefixes) = declaration(&header, "prefixes");
    assert!(!prefixes.contains(" onsa_") && !prefixes.contains(" ONSA_"), "{prefixes}");
    let host = r#"#include <errno.h>
#include <stdio.h>
#include "vc_voice.h"
int main(void) {
  uint32_t r = 0;
  int st = vc_macros(4, 2, &r);
  printf("%d %u\n", st, (unsigned)r);
  return 0;
}
"#;
    assert_eq!(run_host(&d, host), "0 42\n");
}

/// §9.2, S-26: each nested wrapper must restore the outer panic destination.
#[test]
fn nested_exports_restore_the_outer_panic_destination() {
    let source = "@export
pub fn id(x: U32) -> U32 { x }
@export
pub fn boom(x: U32) -> U32 { x + 4294967295 }
@export
pub flow inc(x: I32 at sample) -> I32 at sample { x + 1 }
";
    let d = package("fn_nested", &manifest("voice", Some("vc_"), &target("poison")), &[("main.onsa", source)]);
    built(&d, "t");
    // Include the unit so we can stop before a failed restoration jumps into a dead frame.
    let host = r#"#define ONSA_PANIC_HANDLER host_panic
#include "vc_voice.c"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int calls;
void host_panic(const char* msg, const char* file, uint32_t line) {
  if (++calls != 1) return;
  jmp_buf* outer = onsa__current_jmp;
  uint32_t r_in = 0, q = 5;
  int st = vc_id(41, &r_in);
  if (memcmp(&outer, &onsa__current_jmp, sizeof outer)) exit(11);
  printf("inner st=%d r_in=%u\n", st, (unsigned)r_in);
  st = vc_boom(1, &q);
  if (memcmp(&outer, &onsa__current_jmp, sizeof outer)) exit(12);
  printf("nested boom st=%d q=%u\n", st, (unsigned)q);
  vc_inc state;
  int32_t x = 8, y = 0;
  if (vc_inc_init(&state, NULL, 48000.0f)) exit(13);
  if (memcmp(&outer, &onsa__current_jmp, sizeof outer)) exit(14);
  st = vc_inc_process(&state, &x, &y, 1);
  if (memcmp(&outer, &onsa__current_jmp, sizeof outer)) exit(15);
  printf("flow st=%d y=%d\n", st, (int)y);
}
int main(void) {
  uint32_t r = 77;
  int st = vc_boom(2, &r);
  printf("outer st=%d r=%u calls=%d\n", st, (unsigned)r, calls);
  st = vc_id(9, &r);
  printf("after st=%d r=%u\n", st, (unsigned)r);
  return 0;
}
"#;
    assert_eq!(
        run_c(&d, host, &[]),
        "inner st=0 r_in=41
nested boom st=1 q=5
flow st=0 y=9
outer st=1 r=77 calls=2
after st=0 r=9
"
    );
}

/// §14.2 ("形はターゲットの `panic` 設定に依らない（`"trap"` などでは panic した呼び出しは戻らないので、常に 0 を返す）"): with `panic = "trap"` the header declares each function as it does with `panic = "poison"`
/// (the same words from the name to the `;`), the calls that return are compiled in C99 and C++11 (`-pedantic -Werror`) and in C11 with the generated C, and print the status 0 and the same results as for poison.
#[test]
fn a_trap_target_declares_the_functions_as_a_poison_target_does() {
    let poison = voice_functions("fn_out_same_poison", "poison");
    let d = voice_functions("fn_out_trap", "trap");
    let (poison_header, header) = (read(&poison, "t", "vc_voice.h"), read(&d, "t", "vc_voice.h"));
    let decls = |h: &str| shapes().iter().map(|(name, _, _)| declaration(h, name)).collect::<Vec<_>>();
    assert_eq!(decls(&poison_header), decls(&header), "panic = \"trap\":\n{header}");
    let (text, printed) = host(false);
    compiles_in_c99_and_cpp11(&d, "t", &text);
    assert_eq!(run_host(&d, &text), printed);
}

/// §14.2 ("これで全てである（閉じた一覧）"; the table has no `take_panic`), S-92 ("`<prefix>take_panic()` と、panic の印のスレッドごとの変数を消す"), R-121: with each `panic` setting (poison, trap, reset, halt) the header has no name
/// that starts with `vc_` other than the functions of `SHAPES` (the package has no flow), and neither the header, `onsa.h` nor the generated C of the package says `take_panic`.
#[test]
fn no_panic_setting_declares_take_panic() {
    for panic in ["poison", "trap", "reset", "halt"] {
        let d = voice_functions(&format!("fn_out_closed_{panic}"), panic);
        let header = read(&d, "t", "vc_voice.h");
        for word in header.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(|w| w.starts_with("vc_")) {
            let listed = word == "vc_voice" || shapes().iter().any(|(name, _, _)| word == format!("vc_{name}"));
            assert!(listed, "panic = \"{panic}\": {word} is not in the table of §14.2:\n{header}");
        }
        for file in ["vc_voice.h", "onsa.h", "vc_voice.c"] {
            assert!(!read(&d, "t", file).contains("take_panic"), "panic = \"{panic}\": {file} says take_panic");
        }
    }
}

/// §14.2 ("`Span[T]` は `const T* name, uint32_t name_len`"; the names of the example are what the host reads, S-1386 "引数の名前は規則の外で、包みが予約の名前・重なり・ヘッダが型に使う名前を避けた名前を選ぶ（`__` と
/// 頭の `_` を含まない）"), R-621: no parameter of a declaration of `SHAPES` in the header has a name with `__` or a name that starts with `_` (the `_` parameters and `in_` of `under` give the names of the wrapper).
#[test]
fn the_parameters_of_an_exported_function_have_no_double_underscore_in_the_header() {
    let d = voice_functions("fn_out_names", "poison");
    let header = read(&d, "t", "vc_voice.h");
    for (name, _, _) in shapes() {
        let (_, decl) = declaration(&header, name);
        for word in decl.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(|w| !w.is_empty()) {
            assert!(!word.contains("__") && !word.starts_with('_'), "vc_{name}: `{word}` in {decl}");
        }
    }
}
