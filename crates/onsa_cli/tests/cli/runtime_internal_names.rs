//! The names the runtime keeps for itself in the files `onsa build` writes (spec §14.2 "ランタイムは `onsa_` と `ONSA_` で始まる名前を全て持つ（公開の名前は `onsa.h` の型と列挙子、`ONSA_ABI_VERSION`、下の表、§14.4 の panic の記録。
//! 内部の記号は `onsa__` / `ONSA__` で始まる）" and its table of what the host defines; S-95, S-1398; W10-04 U1/t). By hand from the text: the public set is written below from §14.2, not copied from a build.
//! A word is a maximal run of letters, digits and `_` (code, comments, strings alike); one with a single `_` after `onsa` / `ONSA` (the sixth character is not `_`; a bare `onsa_` of a token paste counts) must be public.
//! Not written, because the spec does not fix it: which internal symbols there are and their spelling after `onsa__` / `ONSA__`; `onsa_build.json` (an internal output, S-168).
//! The macros of the host are covered elsewhere: `ONSA_PANIC_HANDLER` by `panic_handler_messages.rs`, `export_fn_wrapper.rs`, `linked_packages_and_reset.rs`; `ONSA_FP_CONTRACT_OFF` and `ONSA_ALLOW_INEXACT_FP`
//! by `crates/onsa_tests/tests/c_fp_flags.rs`; `ONSA_NO_TLS` is tried below (`no_tls_reset_hook_layout.rs` reads only the flag that the build writes).

use std::collections::BTreeSet;
use std::process::Command;
use std::sync::OnceLock;

use crate::package_header_files::{SRC_TARGET, built, manifest, package, read};

/// What `onsa.h` declares (§14.2: the C text of the enumerations and structs, `ONSA_ABI_VERSION`, the hook of the firmware).
const DECLARED: &str = "onsa_param_kind onsa_param_scale onsa_enum_value onsa_param_info onsa_event_kind onsa_host_kind onsa_event_in_info onsa_host_info
    ONSA_ABI_VERSION onsa_reset_hook ONSA_PARAM_F32 ONSA_PARAM_F64 ONSA_PARAM_I8 ONSA_PARAM_I16 ONSA_PARAM_I32 ONSA_PARAM_U8 ONSA_PARAM_U16 ONSA_PARAM_U32
    ONSA_PARAM_BOOL ONSA_PARAM_LINEAR ONSA_PARAM_LOG ONSA_EVENT_NONE ONSA_EVENT_F32 ONSA_EVENT_F64 ONSA_EVENT_I8 ONSA_EVENT_I16 ONSA_EVENT_I32 ONSA_EVENT_U8
    ONSA_EVENT_U16 ONSA_EVENT_U32 ONSA_EVENT_BOOL ONSA_EVENT_UNIT ONSA_EVENT_MIDI_MESSAGE ONSA_EVENT_TRANSPORT_EVENT ONSA_HOST_TEMPO ONSA_HOST_BEAT
    onsa_transport_kind ONSA_TRANSPORT_STOP ONSA_TRANSPORT_START ONSA_TRANSPORT_CONTINUE
    ONSA_HOST_BAR_START ONSA_HOST_SIG_NUM ONSA_HOST_SIG_DEN";
/// The macros that the host defines (the table of §14.2) and the guard of `onsa.h` (S-1398: the spelling stays, the word counts as public).
const HOST_AND_GUARD: &str = "ONSA_PANIC_HANDLER ONSA_NO_TLS ONSA_FP_CONTRACT_OFF ONSA_ALLOW_INEXACT_FP ONSA_H";

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(|w| !w.is_empty())
}

/// The words with a single `_` after `onsa` / `ONSA` that are not public.
fn outside(text: &str) -> BTreeSet<&str> {
    let public = |w: &&str| DECLARED.split_whitespace().chain(HOST_AND_GUARD.split_whitespace()).any(|p| p == *w);
    let single = |w: &&str| (w.starts_with("onsa_") || w.starts_with("ONSA_")) && w.as_bytes().get(5) != Some(&b'_');
    words(text).filter(single).filter(|w| !public(w)).collect()
}

/// Every kind of panic (overflow, index, `panic` with a short and a long message), a bulk delay, a `@param` with every text, an exported function.
fn source() -> String {
    let long = "m".repeat(4100);
    format!(
        "const TABLE: [F32; 3] = [1.0, 2.0, 3.0]\n@export\npub fn bump(x: U8) -> U8 {{ x + 1 }}\n@export
pub flow pick(i: U32 at sample) -> F32 at sample {{ TABLE[i] }}\n@export
pub flow tone(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5, unit: \"dB\", label: \"Level\", id: \"tone.level\") a: F32 at param) -> F32 at sample {{ x * a }}
@export\npub flow tap(x: F32 at sample) -> F32 at sample {{\n  @mem(bulk) let d = delay~(x, 2)\n  d\n}}\n@export
pub flow bail(x: F32 at sample) -> F32 at sample {{ if x > 0.5 {{ panic(\"a panic text\") }} else {{ x }} }}\n@export
pub flow loud(x: F32 at sample) -> F32 at sample {{ if x > 0.5 {{ panic(\"{long}\") }} else {{ x }} }}\n"
    )
}

/// The four values of `panic` (§9.2), `panic_messages = false`, a target with a bulk area (§12.4).
const CONFIGS: [(&str, &str); 4] = [
    ("poison with bulk", "panic = \"poison\"\n\n[targets.t.memory]\nbulk = true\n"),
    ("trap", "panic = \"trap\"\n"),
    ("reset", "panic = \"reset\"\n"),
    ("halt without messages", "panic = \"halt\"\npanic_messages = false\n"),
];
const FILES: [&str; 4] = ["onsa.h", "onsa__runtime.h", "in_inner.h", "in_inner.c"];

/// The files of one build (`kind = "source"`, package `inner`, `prefix = "in_"`), built once for all the tests (the four builds run side by side).
struct Built(&'static str, Vec<(&'static str, String)>);

fn build_config(config: &'static str, extra: &str) -> Built {
    let target = format!("\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n{extra}");
    let d = package("inner_names", &manifest("inner", Some("in_"), &target), &[("main.onsa", &source())]);
    built(&d, "t");
    Built(config, FILES.iter().map(|&f| (f, read(&d, "t", f))).collect())
}

fn builds() -> &'static [Built] {
    static BUILDS: OnceLock<Vec<Built>> = OnceLock::new();
    BUILDS.get_or_init(|| {
        std::thread::scope(|scope| {
            let spawned: Vec<_> =
                CONFIGS.iter().map(|&(c, extra)| scope.spawn(move || build_config(c, extra))).collect();
            spawned.into_iter().map(|h| h.join().expect("a build")).collect()
        })
    })
}

fn text<'a>(b: &'a Built, name: &str) -> &'a str {
    &b.1.iter().find(|(n, _)| *n == name).unwrap_or_else(|| panic!("no {name}")).1
}

/// `<config> <file>: <count> words, <the first twelve>` for each of `names` that has words outside the public set.
fn strays(names: [&str; 2]) -> Vec<String> {
    let mut found = Vec::new();
    for (b, name) in builds().iter().flat_map(|b| names.map(move |n| (b, n))) {
        assert!(!text(b, name).is_empty(), "{}: {name} is empty", b.0);
        let out: Vec<&str> = outside(text(b, name)).into_iter().collect();
        if !out.is_empty() {
            found.push(format!("{} {name}: {} words, {}", b.0, out.len(), out[..out.len().min(12)].join(" ")));
        }
    }
    found
}

/// §14.2 ("公開の名前は `onsa.h` の型と列挙子、`ONSA_ABI_VERSION`、下の表"; "`onsa.h` に入るのは、ホストが使う型と、ホストやファームウェアが用意する関数の宣言だけ"; "公開ヘッダに現れない"): `onsa.h` declares every
/// type, enumerator, the version and the hook of the firmware, and neither `onsa.h` nor the package header has another word with a single `_` after `onsa` / `ONSA`.
#[test]
fn onsa_h_declares_the_public_names_and_the_headers_hold_no_other() {
    let found = strays(["onsa.h", "in_inner.h"]);
    assert!(found.is_empty(), "{found:#?}");
    for b in builds() {
        let onsa_h = text(b, "onsa.h");
        assert!(
            DECLARED.split_whitespace().all(|d| words(onsa_h).any(|w| w == d)),
            "{}: a public name is missing",
            b.0
        );
    }
}

/// §14.2 ("ランタイムは `onsa_` と `ONSA_` で始まる名前を全て持つ ... 内部の記号は `onsa__` / `ONSA__` で始まる"), S-95: in the runtime header and in the generated C of every configuration, a word with a single `_` after
/// `onsa` / `ONSA` is a public name (the helpers, macros and made names are internal); the runtime header has internal names.
#[test]
fn the_runtime_header_and_the_generated_c_use_only_public_words_with_a_single_underscore() {
    let found = strays(["onsa__runtime.h", "in_inner.c"]);
    assert!(found.is_empty(), "{found:#?}");
    for b in builds() {
        let internal = |w: &str| w.starts_with("onsa__") || w.starts_with("ONSA__");
        assert!(words(text(b, "onsa__runtime.h")).any(internal), "{}: no internal name", b.0);
    }
}

fn clang(args: &[&str]) {
    let out = Command::new("clang").args(["-std=c11", "-O1"]).args(args).output().expect("clang is needed");
    assert!(out.status.success(), "clang {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

/// §14.2 (the table: `ONSA_NO_TLS` "panic の飛び先をスレッドごとの記憶域ではなく静的な変数に置く"; the user defines it to compile `kind = "source"` by hand): the C compiled without it needs the thread-local storage (on
/// macOS a pthread key, R-646), with `-DONSA_NO_TLS` it does not, and then a call that panics returns 1 and one that does not returns 0 and its result.
#[cfg(target_os = "macos")]
#[test]
fn defining_onsa_no_tls_moves_the_jump_target_out_of_the_thread_local_storage() {
    let source = "@export\npub fn bump(x: U8) -> U8 { x + 1 }\n";
    let d = package("no_tls_effect", &manifest("nt", Some("nt_"), SRC_TARGET), &[("main.onsa", source)]);
    built(&d, "src");
    let (dir, c) = (format!("-I{}", d.path("target/src")), d.path("target/src/nt_nt.c"));
    for (define, tls) in [("-DUNRELATED=1", true), ("-DONSA_NO_TLS", false)] {
        let object = d.path(if tls { "with_tls.o" } else { "no_tls.o" });
        clang(&[&dir, define, "-c", &c, "-o", &object]);
        let nm = Command::new("nm").args(["-u", &object]).output().expect("nm");
        let symbols = String::from_utf8_lossy(&nm.stdout);
        assert!(!symbols.contains("tlv_bootstrap"), "{define}: {symbols}");
        assert_eq!(symbols.contains("pthread_key_create"), tls, "{define}: {symbols}");
    }
    let main = "#include <stdio.h>\n#include \"nt_nt.h\"\nint main(void) {\n  uint8_t r = 0;\n  int ok = nt_bump(1, &r), result = r, bad = nt_bump(255, &r);\n  printf(\"%d %d %d\\n\", ok, result, bad);\n  return 0;\n}\n";
    let (host, exe) = (d.file("host.c", main), d.path("host"));
    clang(&[&dir, "-DONSA_NO_TLS", &host, &c, "-o", &exe]);
    let ran = Command::new(&exe).output().expect("run the host program");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "0 2 1\n", "{ran:?}");
}
