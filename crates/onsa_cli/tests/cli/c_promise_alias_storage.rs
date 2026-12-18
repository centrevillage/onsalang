//! The promises of the generated C on the storage of a state (spec §13.4 "警告なしの約束", "状態と bulk 領域を、別名を許す型で読み書きする"; §14.2 "SIZE と ALIGN を満たす記憶域なら、何でも状態に使える"; §17.5;
//! S-94 (1), S-167, R-109; W10-04 U2/t). By hand from the text: `acc` (`s = prev~(^s) + x`) on 1 2 3 4, 5 6 7 8 gives 1 3 6 10, 15 21 28 36; `echo` adds `delay~(x, 2)` (0 0, then the input 2 samples back): 1 3 7 12, 18 25 33 42; `pair` is two `echo~` (a nested state with a bulk
//! region in it) added: twice that. After `reset` on 1 1 1 1: 1 2 3 4, 1 2 4 5, 2 4 8 10; after a second `init` on 1 1: 1 2, 1 2, 2 4. Not written, because the spec does not fix it: the form of the attribute (the check below takes the word
//! `__may_alias__` and the macros that a directive defines with it), the C name of the bulk type, and `-Wcast-qual` (outside the promise).

use std::process::Command;

use crate::package_header_files::{built, manifest, package, read};
use crate::test_support::Dir;

/// §13.4: the flags the generated C needs, and every warning of `-Wall -Wextra -pedantic` an error.
const FLAGS: [&str; 7] =
    ["-std=c11", "-ffp-contract=off", "-fno-fast-math", "-Wall", "-Wextra", "-pedantic", "-Werror"];

/// `host` compiled by `cc` with the flags of the promise, `extra` and the build directory of `target` on the include path, run: what it printed. A warning, or a run that does not end with 0, fails.
pub fn compile_and_run(d: &Dir, target: &str, cc: &str, extra: &[&str], host: &str) -> String {
    let tag = format!("{target}_{cc}");
    let (src, exe, dir) =
        (d.file(&format!("host_{tag}.c"), host), d.path(&format!("host_{tag}")), d.path(&format!("target/{target}")));
    let out = Command::new(cc).args(FLAGS).args(extra).args(["-I", &dir, &src, "-o", &exe]).output();
    let out = out.unwrap_or_else(|e| panic!("the C compiler `{cc}` is needed: {e}"));
    assert!(
        out.status.success(),
        "{cc} {extra:?} ({target}):\n{}",
        String::from_utf8_lossy(&out.stderr).chars().take(1500).collect::<String>()
    );
    let ran = Command::new(&exe).output().expect("run the host program");
    assert_eq!(ran.status.code(), Some(0), "{cc} ({target}): {ran:?}");
    String::from_utf8_lossy(&ran.stdout).into_owned()
}

const TARGETS: &str = "\n[targets.plain]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n\n\
[targets.bulk]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n\n[targets.bulk.memory]\nbulk = true\n";
const FLOWS: &str = "@export
pub flow acc(x: F32 at sample) -> F32 at sample {\n  let s = prev~(^s) + x\n  s\n}

@export
pub flow echo(x: F32 at sample) -> F32 at sample {\n  let s = prev~(^s) + x\n  @mem(bulk) let d = delay~(x, 2)\n  s + d\n}\n\n@export\npub flow pair(x: F32 at sample) -> F32 at sample {\n  let a = echo~(x)\n  let b = echo~(x)\n  a + b\n}\n";

/// Both states in `uint8_t` arrays (the bulk array has a byte more: no zero-sized array where `BULK_SIZE` is 0), filled with 0xAA before each `init`.
const HOST: &str = r#"#include <stdio.h>
#include <string.h>
#include "al_pkg.c"
static _Alignas(AL_ACC_ALIGN) uint8_t acc_mem[AL_ACC_SIZE];
static _Alignas(AL_ECHO_ALIGN) uint8_t echo_mem[AL_ECHO_SIZE];
static _Alignas(AL_ECHO_BULK_ALIGN) uint8_t echo_bulk[AL_ECHO_BULK_SIZE + 1];
static _Alignas(AL_PAIR_ALIGN) uint8_t pair_mem[AL_PAIR_SIZE];
static _Alignas(AL_PAIR_BULK_ALIGN) uint8_t pair_bulk[AL_PAIR_BULK_SIZE + 1];
static float y[4];
static al_acc* acc = (al_acc*)acc_mem;
static al_echo* echo = (al_echo*)echo_mem;
static al_pair* pair = (al_pair*)pair_mem;
#define RUN(p, in, n) do { \
  int st = al_##p##_process(p, in, y, n); \
  printf(#p " %d:", st); \
  for (uint32_t i = 0; i < n; i++) printf(" %g", (double)y[i]); \
  printf("\n"); \
} while (0)
static void start(void) {
  memset(acc_mem, 0xAA, sizeof acc_mem);
  memset(echo_mem, 0xAA, sizeof echo_mem);
  memset(echo_bulk, 0xAA, sizeof echo_bulk);
  memset(pair_mem, 0xAA, sizeof pair_mem);
  memset(pair_bulk, 0xAA, sizeof pair_bulk);
  printf("init %d %d %d\n", al_acc_init(acc, NULL, 48000.0f), al_echo_init(echo, echo_bulk, 48000.0f),
         al_pair_init(pair, pair_bulk, 48000.0f));
}
int main(void) {
  const float a[4] = {1, 2, 3, 4}, b[4] = {5, 6, 7, 8}, c[4] = {1, 1, 1, 1};
  start();
  RUN(acc, a, 4); RUN(echo, a, 4); RUN(pair, a, 4); RUN(acc, b, 4); RUN(echo, b, 4); RUN(pair, b, 4);
  al_acc_reset(acc); al_echo_reset(echo); al_pair_reset(pair);
  RUN(acc, c, 4); RUN(echo, c, 4); RUN(pair, c, 4);
  start();
  RUN(acc, c, 2); RUN(echo, c, 2); RUN(pair, c, 2);
  return 0;
}
"#;
const WANT: &str = "init 0 0 0\nacc 0: 1 3 6 10\necho 0: 1 3 7 12\npair 0: 2 6 14 24\nacc 0: 15 21 28 36\necho 0: 18 25 33 42\n\
pair 0: 36 50 66 84\nacc 0: 1 2 3 4\necho 0: 1 2 4 5\npair 0: 2 4 8 10\ninit 0 0 0\nacc 0: 1 2\necho 0: 1 2\npair 0: 2 4\n";

fn alias_package(tag: &str) -> Dir {
    package(tag, &manifest("pkg", Some("al_"), TARGETS), &[("main.onsa", FLOWS)])
}

/// §13.4, §14.2, §17.5, R-109: a host with the states in `uint8_t` arrays, in a target with no bulk region (`echo` holds its delay) and in one with (`echo` splits it into the bulk array, `acc` has none),
/// runs `init`, `process`, `reset` and a second `init` at `-O2` with the values above, and the generated C and the host have no warning (clang, gcc-15).
#[test]
fn a_state_in_a_uint8_array_runs_with_and_without_a_bulk_region_at_o2() {
    let d = alias_package("alias_storage");
    for target in ["plain", "bulk"] {
        built(&d, target);
        for cc in ["clang", "gcc-15"] {
            assert_eq!(compile_and_run(&d, target, cc, &["-O2"], HOST), WANT, "{cc} ({target})");
        }
    }
}

/// `struct <tag> { … };` in `text`: from the `struct` before the tag to the `;` after its `}` (an attribute stands before the tag or after the brace).
fn definition<'a>(text: &'a str, tag: &str) -> &'a str {
    let at =
        text.find(&format!("{tag} {{")).unwrap_or_else(|| panic!("no `struct {tag} {{` in the generated C:\n{text}"));
    let close = at + text[at..].find('}').expect("a } after the tag");
    &text[text[..at].rfind("struct").expect("a struct before the tag")..close + text[close..].find(';').expect("a ;")]
}

fn check_alias(text: &str, target: &str, tag: &str) {
    let word = |c: char| !(c.is_alphanumeric() || c == '_');
    let mut names = vec!["__may_alias__".to_string()];
    let defined =
        text.lines().filter_map(|l| l.trim_start().strip_prefix("#define ").filter(|r| r.contains("__may_alias__")));
    names.extend(defined.filter_map(|r| r.split(word).next().map(str::to_string)));
    let def = definition(text, tag);
    assert!(
        def.split(word).any(|w| names.iter().any(|n| n == w)),
        "{target}: no aliasing attribute {names:?} in:\n{def}"
    );
}

/// §13.4, §14.2, S-94 (1), R-109: both regions of each split flow can live in byte arrays.
#[test]
fn split_flows_have_the_aliasing_attribute_on_state_and_bulk() {
    let d = alias_package("alias_split");
    built(&d, "bulk");
    let text = ["al_pkg.c", "al_pkg.h", "onsa__runtime.h", "onsa.h"].map(|f| read(&d, "bulk", f)).join("\n");
    for state in ["al_echo", "al_pair"] {
        check_alias(&text, "bulk", state);
        // The first member points to the bulk struct (§12.4). Its tag is private.
        let (_, fields) = definition(&text, state).split_once('{').unwrap();
        let (bulk, _) = fields.split_once('*').expect("a bulk pointer");
        check_alias(&text, "bulk", bulk.trim());
    }
}

/// §13.4 ("GCC / Clang は `__may_alias__`"), §14.2, S-94 (1), R-109: in every target the definition of the state of each flow, `al_acc` and `al_echo`, has the attribute of the aliasing types:
/// the word `__may_alias__` or a macro that a directive defines with it.
#[test]
#[ignore = "W10-12 (d): the aliasing attribute on the state of every flow (S-94 (1)); for now only the flows with a bulk region have it (W9-05 U3)"]
fn the_state_of_every_flow_has_the_attribute_of_the_aliasing_types() {
    let d = alias_package("alias_attribute");
    for target in ["plain", "bulk"] {
        built(&d, target);
        let text = ["al_pkg.c", "al_pkg.h", "onsa__runtime.h", "onsa.h"].map(|f| read(&d, target, f)).join("\n");
        for tag in ["al_acc", "al_echo", "al_pair"] {
            check_alias(&text, target, tag);
        }
    }
}
