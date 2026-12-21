//! Long strings in the generated C (spec §13.4 "-Wall -Wextra -pedantic で警告を出さない"; §14.2 `onsa_param_info` (`label`), `ONSA_PANIC_HANDLER`; §9.2 `panic_messages`; R-614; W10-04 U2/t). By hand from the text.
//! The text of the checks is made of the letters a to z in turn (`pattern`), so that the host builds it without a literal that is long itself. The three functions have an `assert` of an expression of 4,095, 4,096
//! and 6,000 chars (`NAME == 1 || …` with a name of 100 chars, and one longer to fill up); with (1, 1) they return 0 and the result 1, with (0, 0) they return 1 and call the handler once. `boom`: 0 for 0, and
//! 1 with one call for 1. The boundary cases compare the entire panic message and the two parameter tables against the input strings.

use crate::c_promise_alias_storage::compile_and_run;
use crate::package_header_files::{built, manifest, package};

fn pattern(n: usize) -> String {
    (0..n).map(|i| char::from(b'a' + (i % 26) as u8)).collect()
}

/// `expr == 1 || …` of exactly `len` chars: `k` terms of a name `a` of 100 chars, the first with a name `b` that is as many chars longer as are left over. (The expression, the two names.)
fn chain(len: usize) -> (String, String, String) {
    let (k, m) = ((len + 4) / 109, 100);
    let (a, b) = (format!("p{}", "q".repeat(m - 1)), format!("r{}", "s".repeat(m - 1 + len + 4 - 109 * k)));
    let terms: Vec<String> = (0..k).map(|i| format!("{} == 1", if i == 0 { &b } else { &a })).collect();
    (terms.join(" || "), a, b)
}

fn source() -> String {
    let mut s = String::new();
    for n in [4095, 4096, 6000] {
        let (expr, a, b) = chain(n);
        assert_eq!(expr.len(), n);
        s += &format!("@export\npub fn f{n}({a}: U32, {b}: U32) -> U32 {{\n  assert {expr}\n  {a}\n}}\n\n");
    }
    let label = format!("@param(min: 0.0, max: 1.0, default: 0.5, label: \"{}\")", pattern(5000));
    s += &format!(
        "@export\npub flow lab(x: F32 at sample, {label} amount: F32 at param) -> F32 at sample {{ x * amount }}\n\n"
    );
    s + &format!(
        "@export\npub fn boom(x: U32) -> U32 {{\n  if x > 0 {{ panic(\"{}\") }} else {{ x }}\n}}\n",
        pattern(5000)
    )
}

const HOST: &str = r#"#include <stdio.h>
#include <string.h>
#include "ls_pkg.h"
static char want[5001];
static int calls, found;
void host_panic(const char* msg, const char* file, uint32_t line) {
  size_t n = strlen(msg);
  calls++;
  (void)file; (void)line;
  for (size_t i = 0; i + 5000 <= n; i++) found |= memcmp(msg + i, want, 5000) == 0;
}
#define ASSERT(name) do { \
  uint32_t out = 7; int ok = ls_##name(1, 1, &out); \
  calls = 0; int bad = ls_##name(0, 0, &out); \
  printf(#name " %d %u %d %d\n", ok, (unsigned)out, bad, calls); \
} while (0)
int main(void) {
  uint32_t out = 7;
  int ok, bad, calls_ok;
  for (int i = 0; i < 5000; i++) want[i] = (char)('a' + i % 26);
  ASSERT(f4095); ASSERT(f4096); ASSERT(f6000);
  printf("label %d %d\n", (int)strlen(ls_lab_param_info[0].label), memcmp(ls_lab_param_info[0].label, want, 5000));
  calls = 0;
  ok = ls_boom(0, &out);
  calls_ok = calls;
  bad = ls_boom(1, &out);
  printf("boom %d %u %d | %d %d %d\n", ok, (unsigned)out, calls_ok, bad, calls - calls_ok, found);
  return 0;
}
"#;

/// §13.4, §14.2, §9.2, R-614: a package (`panic_messages = true`) with the three functions, a flow whose `@param` has a `label` of 5,000 chars, and a function that `panic`s with 5,000 chars builds, and the generated C
/// and a host that reads `label` (`strlen`, `memcmp`) and defines `ONSA_PANIC_HANDLER` have no warning in clang and gcc-15; the table has the label as it is, and the handler is given the text of the panic.
#[test]
fn strings_over_4095_chars_compile_without_a_warning_and_keep_their_text() {
    let want = "f4095 0 1 1 1\nf4096 0 1 1 1\nf6000 0 1 1 1\nlabel 5000 0\nboom 0 0 0 | 1 1 1\n";
    check_host("long_strings", &source(), HOST, want);
}

fn check_host(tag: &str, src: &str, host: &str, want: &str) {
    let target = "\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic_messages = true\n";
    let d = package(tag, &manifest("pkg", Some("ls_"), target), &[("main.onsa", src)]);
    built(&d, "t");
    let c = d.path("target/t/ls_pkg.c");
    for cc in ["clang", "gcc-15"] {
        assert_eq!(compile_and_run(&d, "t", cc, &["-O1", "-DONSA_PANIC_HANDLER=host_panic", &c], host), want, "{cc}");
    }
}

const PRINT_HOST: &str = r#"#include <stdio.h>
#include "ls_pkg.h"
void host_panic(const char* msg, const char* file, uint32_t line) {
  (void)file; (void)line;
  puts(msg);
}
"#;

/// §9.2, §13.4, §14.2, R-614: the handler receives the entire panic literal, including
/// a UTF-8 character starting at byte 4,095 and ending beyond the C literal limit.
#[test]
fn panic_messages_across_the_4095_byte_limit() {
    let messages =
        [pattern(4094), pattern(4095), pattern(4096), pattern(4097), pattern(4094) + "あ", pattern(4094) + "😀"];
    let mut src = String::new();
    let mut host = String::from(PRINT_HOST) + "int main(void) {\n  uint32_t out = 7;\n";
    for (i, msg) in messages.iter().enumerate() {
        src += &format!(
            "@export\npub fn boom{i}(x: U32) -> U32 {{\n  if x > 0 {{ panic(\"{msg}\") }} else {{ x }}\n}}\n\n"
        );
        host += &format!("  if (ls_boom{i}(0, &out) != 0 || out != 0 || ls_boom{i}(1, &out) != 1) return 1;\n");
    }
    host += "  return 0;\n}\n";
    check_host("panic_limit", &src, &host, &(messages.join("\n") + "\n"));
}

/// §13.4, §14.2, R-614: both flows' tables retain all four strings, even when they share the same text.
#[test]
fn long_param_strings_in_two_flows() {
    let name = pattern(4100);
    let id = format!("i{}", "0_.".repeat(1700));
    let unit = "あ".repeat(1400);
    let label = pattern(5000);
    let mut src = String::new();
    for flow in ["lab", "lab2"] {
        src += &format!(
            r#"@export
pub flow {flow}(x: F32 at sample,
  @param(min: 0.0, max: 1.0, default: 0.5, id: "{id}", unit: "{unit}", label: "{label}")
  {name}: F32 at param) -> F32 at sample {{ x * {name} }}

"#
        );
    }
    let host = String::from(PRINT_HOST)
        + r#"
static void show(const onsa_param_info* p) {
  puts(p->name); puts(p->id); puts(p->unit); puts(p->label);
}
int main(void) {
  show(&ls_lab_param_info[0]);
  show(&ls_lab2_param_info[0]);
  return 0;
}
"#;
    check_host("param_strings", &src, &host, &format!("{name}\n{id}\n{unit}\n{label}\n").repeat(2));
}
