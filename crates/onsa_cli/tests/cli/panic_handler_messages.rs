//! What the host's panic handler is given when the panic messages are on or off (spec §9.2 "panic_messages = false"; §14.2 table "ONSA_PANIC_HANDLER"; §15.3; S-92, R-107; W10-03 U4/t). By hand from the text.
//! Not written, because the spec does not fix it: the words of a message, the file name, and the line when the messages are on. The host passes `-DONSA_PANIC_HANDLER=host_panic` when it compiles the generated C;
//! the panic of the host is the default one (poison), so a panic ends the call of `process` with 1.

use std::process::Command;

use crate::package_header_files::{built, manifest, package, read};
use crate::test_support::Dir;

/// A panic in each flow: the `+` of `U8`, an index out of range, `panic` with a message, the `+` of a function that a flow calls and of a flow that another flow instantiates.
const SOURCE: &str = "const TABLE: [F32; 3] = [1.0, 2.0, 3.0]

rt fn bump(x: U8) -> U8 {
  x + 250 // at bump
}

@export
pub flow add(x: U8 at sample) -> U8 at sample {
  x + 250 // at add
}

@export
pub flow pick(i: U32 at sample) -> F32 at sample {
  TABLE[i] // at pick
}

@export
pub flow bail(x: F32 at sample) -> F32 at sample {
  if x > 0.5 { panic(\"unique-panic-text\") } else { x } // at bail
}

@export
pub flow viafn(x: U8 at sample) -> U8 at sample {
  bump(x)
}

@export
pub flow viaflow(x: U8 at sample) -> U8 at sample {
  add~(x)
}
";

/// The flow of each case and the comment on the line of its panic (a called function or flow has the line of its own body).
const CASES: [(&str, &str); 5] =
    [("add", "at add"), ("pick", "at pick"), ("bail", "at bail"), ("viafn", "at bump"), ("viaflow", "at add")];

/// The host: `host_panic` keeps what it was given; a case runs one frame of a flow with an input that panics and prints
/// `name status calls msg_is_null_or_file_is_null msg_is_empty file_is_empty line`.
const HOST: &str = r#"#include <stdio.h>
#include <string.h>
#include "pm_pm.h"
static int calls, bad, no_msg, no_file; static unsigned at_line;
void host_panic(const char* msg, const char* file, uint32_t line) {
  calls++; bad = msg == 0 || file == 0; at_line = line;
  no_msg = !bad && strlen(msg) == 0; no_file = !bad && strlen(file) == 0;
}
#define CASE(lo, up, T, U, arg) do { \
  static union { double d; void* p; unsigned char b[PM_##up##_SIZE]; } m; \
  T in[1] = { arg }; U out[1] = { 0 }; int st; \
  calls = 0; pm_##lo##_init((pm_##lo*)m.b, 0, 48000.0f); \
  st = pm_##lo##_process((pm_##lo*)m.b, in, out, 1); \
  printf("%s %d %d %d %d %d %u\n", #lo, st, calls, bad, no_msg, no_file, at_line); \
} while (0)
int main(void) {
  CASE(add, ADD, unsigned char, unsigned char, 10);
  CASE(pick, PICK, unsigned, float, 7);
  CASE(bail, BAIL, float, float, 1.0f);
  CASE(viafn, VIAFN, unsigned char, unsigned char, 10);
  CASE(viaflow, VIAFLOW, unsigned char, unsigned char, 10);
  return 0;
}
"#;

/// The package `pm` (prefix `pm_`) built for the host with `extra` in the table of the target; `HOST` compiled with its C, run: what it printed.
fn printed(tag: &str, extra: &str) -> (Dir, String) {
    let target = format!("\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n{extra}");
    let d = package(tag, &manifest("pm", Some("pm_"), &target), &[("main.onsa", SOURCE)]);
    built(&d, "t");
    let (src, exe, dir) = (d.file("host.c", HOST), d.path("host"), d.path("target/t"));
    let args =
        ["-std=c11", "-O1", "-DONSA_PANIC_HANDLER=host_panic", "-I", &dir, &src, &format!("{dir}/pm_pm.c"), "-o", &exe];
    let cc = Command::new("clang").args(args).output().unwrap_or_else(|e| panic!("clang is needed: {e}"));
    assert!(cc.status.success(), "clang: {}", String::from_utf8_lossy(&cc.stderr));
    let ran = Command::new(&exe).output().expect("run the host program");
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    (d, String::from_utf8_lossy(&ran.stdout).into_owned())
}

/// §9.2, §14.2 table: with the default `panic_messages` the handler is called once for each panic, with a message that is not empty and not NULL.
#[test]
fn with_panic_messages_on_the_handler_gets_a_message() {
    let (_d, out) = printed("panic_loud", "");
    assert_eq!(out.lines().count(), CASES.len(), "{out}");
    for (line, (name, _)) in out.lines().zip(CASES) {
        assert!(line.starts_with(&format!("{name} 1 1 0 0 ")), "{line}");
    }
}

/// §9.2 ("panic_messages = false で、メッセージとファイル名の文字列を、生成した C とランタイムの補助関数のどちらからも除く（行番号は残す）"), §14.2 table ("msg と file は空の文字列（NULL ではない）"), R-107, S-92: the handler
/// is called once for each panic with "" and "" and the line of the panic, from the helpers of the runtime (`+`, the index) and from the generated call (`panic`); the generated C holds no message.
#[test]
fn with_panic_messages_off_the_handler_gets_empty_strings_and_the_line_of_the_panic() {
    let (d, out) = printed("panic_quiet", "panic_messages = false\n");
    let line_of = |at: &str| SOURCE.lines().position(|l| l.ends_with(at)).expect("a marked line") + 1;
    let want: String = CASES.iter().map(|(name, at)| format!("{name} 1 1 0 1 1 {}\n", line_of(at))).collect();
    assert_eq!(out, want);
    assert!(!read(&d, "t", "pm_pm.c").contains("unique-panic-text"), "the message of panic is in the generated C");
}
