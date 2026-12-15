//! The commands that read the package end with E0419 for the initializer of a `const` that
//! panics, though nothing reads the `const` (spec §6.6, §18.2; R-155, R-165, S-237).
//!
//! The compile-time evaluation runs for every `const` of the package, so the commands that give a
//! result about the package (`interface`, `dump --core`, `build`) stop with the diagnostic and the exit
//! code 1 (§18.2: a problem found) and give no result: no interface, no Core, no files of the
//! build. That the initializer is not read anywhere is the point: it is the case that no run of a
//! test or of the build would find. `onsa test` and the depth of the calls in `onsa test` and `build`
//! are in `deep_recursion.rs`; the cases of `tests/spec/negative/const_*.onsa` have the diagnostics
//! per form.
//!
//! Tests that the implementation does not pass yet carry `#[ignore = "<work>"]` naming the work
//! that fixes their cause.

use crate::test_support::{Dir, run, run_limited};

const MANIFEST: &str = "[package]
name = \"unused\"
edition = \"2026\"

[export]
prefix = \"un_\"

[targets.host]
kind = \"source\"
lang = \"c\"
platform = \"host\"
panic = \"trap\"
provides = []
";

/// The initializer of `BAD` divides by zero and nothing reads `BAD`.
const DIVIDES: &str = "const ZERO: U32 = 0

const BAD: U32 = 1 / ZERO

@export
pub fn read() -> U32 {
  7
}
";

/// The initializer of `FOREVER` does not stop and nothing reads it.
const NEVER_STOPS: &str = "fn forever() -> U32 {
  var n: U64 = 0
  while true {
    n = n + 1
  }
}

const FOREVER: U32 = forever()

@export
pub fn read() -> U32 {
  7
}
";

/// The commands that give a result about the package, each with the arguments after `onsa`.
fn commands(pkg: &str, out_dir: &str) -> Vec<Vec<String>> {
    let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    let mut interface = s(&["interface"]);
    interface.push(pkg.to_string());
    let mut dump = s(&["dump", "--core"]);
    dump.push(pkg.to_string());
    let mut build = s(&["build", "--target", "host", "--out"]);
    build.extend([out_dir.to_string(), pkg.to_string()]);
    vec![interface, dump, build]
}

fn package(tag: &str, body: &str) -> Dir {
    let d = Dir::bare(tag);
    d.write("onsa.toml", MANIFEST);
    d.write("m.onsa", body);
    d
}

/// Spec §6.6, §18.2: each command ends with exit code 1 and the E0419 at the initializer (the
/// line of `BAD`), and gives no result of its own (nothing built, no interface, no Core).
#[test]
fn an_unread_const_that_panics_stops_the_commands_with_e0419() {
    let d = package("unread_panics", DIVIDES);
    let pkg = d.arg();
    let out_dir = d.path("out");
    for args in commands(&pkg, &out_dir) {
        let refs: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
        let out = run(d.root(), &refs);
        let text = format!("{}{}", out.stdout, out.stderr);
        assert_eq!(out.code, 1, "onsa {refs:?}:\n{text}");
        assert!(text.contains("E0419"), "onsa {refs:?} reports the E0419:\n{text}");
        assert!(text.contains("m.onsa:3:"), "onsa {refs:?} at the initializer of BAD:\n{text}");
        assert!(!text.contains("pub fn read"), "onsa {refs:?} gives no result:\n{text}");
    }
    assert!(!d.root().join("out").exists(), "the build made no output directory");
}

/// Spec §12.5, §6.6, R-165: an initializer that does not stop ends each command with the E0419 of
/// the limit of the steps, and not by the time (the run is killed by `run_limited` after 120 s).
#[test]
fn an_unread_const_that_does_not_stop_ends_the_commands_with_e0419() {
    let d = package("unread_forever", NEVER_STOPS);
    let pkg = d.arg();
    let out_dir = d.path("out");
    for args in commands(&pkg, &out_dir).into_iter().chain([vec!["check".to_string(), pkg.clone()]]) {
        let refs: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
        let out = run_limited(d.root(), &refs, 120);
        let text = format!("{}{}", out.stdout, out.stderr);
        assert_eq!(out.code, 1, "onsa {refs:?}:\n{text}");
        assert!(text.contains("E0419"), "onsa {refs:?} reports the E0419:\n{text}");
    }
}
