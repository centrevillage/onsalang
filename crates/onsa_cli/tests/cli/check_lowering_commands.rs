//! The commands that lower a package give one judgment, whatever another unit of the package has (spec §18.1, §18.2, §4.5; S-1362; R-606, R-608;
//! W9-12 B4b-1/t).
//!
//! What the spec fixes, and so what is checked here:
//! - §18.1: "Core への降下とビルド…の診断は、検査を全て通った単位にだけ出る。検査の誤りから連鎖しないので、単位で絞らず全て報告し": a unit that passes the checks has
//!   the diagnostics of its lowering (a `Str` is an E0200, a `const` that reads itself through a function is an E0312 of the compile-time evaluation, §6.6) whether another
//!   unit has a mistake of the checks or not, and the unit that has the mistake has none of its own (S-1362: a unit that has a mistake, and a unit that reads it, is not lowered);
//! - S-1362 (the supplement of the user's agreement): the commands that go on to the lowering (`check`, `test`, `build`, `interface`, and `dump --core` of the development)
//!   give the same diagnostics for one input. `onsa test` gives the mistakes of the checks and the diagnostics of the lowering as one step, as `check` does, and stops there:
//!   no test runs (§18.2: "検査の誤りと Core への降下の診断（§18.1）…の順に調べ、誤りがあればそこで止まる"), and the `tests` of `--json` is an empty array (§18.1: "誤りでテストを
//!   走らせなかったときも、`tests` は空の配列として出す"). `interface` leaves the E0200 of the lowering to the line of the item it is in (S-1338), so what it prints here is checked
//!   on diagnostics that are no E0200 of the lowering;
//! - §18.1 (the row of the manifest): `build` looks for the `prefix` ("`prefix` が要るか…は、`build` がソースの検査を通った後に調べる（検査の誤りがあれば調べない）") after the
//!   source passes the checks, so a mistake of the checks hides the E1104 of the manifest;
//! - S-1362 (the user's answer): `onsa graph` does not lower. It looks at the mistakes of the checks only: it stops at one, and it draws the graph of a flow whose package has the
//!   E0200 of an unrelated function (the exit code 0), and it prints no diagnostic of the lowering (the E0312 of the input of the first test is not printed).
//!
//! - R-609 (W9-12 B4b-2b; §18.1: "単位で絞らず全て報告し", §6.6: the E0419 of an initializer that panics is reported without a condition): a unit that fails to lower (the E0200 of a `Str`)
//!   beside an independent unit whose compile-time evaluation panics (an E0419) gives both, in the commands that lower, in the order of §18.1 (the line). `interface` leaves out the E0200
//!   of the lowering (S-1338) and prints the E0419 alone, with the exit code 1; no test runs after them, and `test --json` has the `tests` array empty.
//!
//! Not written here: the E0200 of a unit that reads a unit whose lowering failed, and the instances that only a unit that fails to lower reads (S-1363 for the limits of the instances, S-1365 and
//! S-1366, the details with a provisional reading). The cases of `tests/spec` have the shapes of the units (negative/eval_diagnostics_beside_lowering_failure.onsa,
//! negative/eval_diagnostics_beside_e0903.onsa, negative/generic_instance_read_by_failed_unit.onsa).

use crate::test_support::*;
use serde_json::Value;

/// `A` reads itself through `f` (E0312 at line 1, §6.6), `bad` has a mistake of the checks (E0401 at line 8), and nothing reads the other: two independent units.
const UNREL: &str =
    "const A: U32 = f()\n\nfn f() -> U32 {\n  A\n}\n\nfn bad() -> U32 {\n  true\n}\n\ntest \"t\" {\n  assert true\n}\n";

/// A function that has a `Str` (an E0200 of the lowering, line 1) and a constant that underflows (an E0419 of the evaluation, line 5), which read nothing of each other: two independent units.
const LOWERING_BESIDE_EVALUATION: &str =
    "pub fn n(s: Str) -> U32 {\n  s.len()\n}\n\nconst UNDER: U32 = 0 - 1\n\ntest \"t\" {\n  assert true\n}\n";

/// A flow, so that `graph` has something to draw.
const THRU: &str = "\npub flow thru(x: F32 at sample) -> F32 at sample {\n  let y = x * 0.5\n  y\n}\n";

/// A function that has a `Str`, which this version does not lower (E0200).
const STR_FN: &str = "pub fn n(s: Str) -> U32 {\n  s.len()\n}\n";

/// A function that has a mistake of the checks (E0401, line 2).
const CHECK_ERROR_FN: &str = "pub fn a(x: U32) -> U32 {\n  -x\n}\n";

/// A manifest of one target and no `[export]`: the `prefix` is missing when a unit has `@export` (§14.2, §18.1).
const NO_PREFIX_MANIFEST: &str = "[package]\nname = \"demo\"\nedition = \"2026\"\n\n[targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nprovides = []\n";

const EXPORTED: &str = "\n@export\npub fn go() -> U32 {\n  1\n}\n";

/// The (code, line) of the diagnostics of a document of `--json`, in its order.
fn coded(doc: &Value) -> Vec<(String, u64)> {
    diagnostics(doc).iter().map(|d| (code_of(d).to_string(), span_of(&d["span"]).line)).collect()
}

/// The (code, line) of the diagnostics of a text output (`file:line:col: error[code]: message`, `spec/tools.md` §4), in the order printed.
fn printed(text: &str) -> Vec<(String, u64)> {
    text.lines()
        .filter(|l| !l.starts_with(' '))
        .filter_map(|l| {
            let i = l.find(": error[")?;
            let code = l[i + ": error[".len()..].split(']').next()?;
            let line = l[..i].rsplit(':').nth(1)?.parse::<u64>().ok()?;
            Some((code.to_string(), line))
        })
        .collect()
}

fn want(items: &[(&str, u64)]) -> Vec<(String, u64)> {
    items.iter().map(|(c, l)| (c.to_string(), *l)).collect()
}

/// S-1362, §18.1, §18.2, §4.5: `check`, `test`, `dump --core` and `interface` give the E0312 of the unit that passes the checks and the E0401 of the other, in one run, in the
/// order of §18.1 (the line); `test` runs nothing and has the `tests` array empty, in the text and in the `--json` output.
#[test]
fn the_commands_that_lower_give_the_mistake_of_the_check_and_the_diagnostic_of_the_lowering() {
    let d = Dir::bare("unrel");
    let path = d.file("unrel.onsa", UNREL);
    let both = want(&[("E0312", 1), ("E0401", 8)]);
    let tmp = std::env::temp_dir();

    let out = run(&tmp, &["check", "--json", &path]);
    assert_eq!(out.code, 1, "check --json: {}{}", out.stdout, out.stderr);
    let doc = doc_of(&out);
    assert_eq!(coded(&doc), both, "check --json: {doc}");

    let (out, tdoc) = test_json(&tmp, &[&path]);
    assert_eq!(out.code, 1, "test --json: {}{}", out.stdout, out.stderr);
    assert_eq!(diagnostics(&tdoc), diagnostics(&doc), "test and check report one set of diagnostics");
    assert!(tests_of(&tdoc).is_empty(), "no test runs after a mistake: {tdoc}");

    let text = run(&tmp, &["test", &path]);
    assert_eq!(text.code, 1, "test: {}{}", text.stdout, text.stderr);
    assert_eq!(printed(&text.stdout), both, "test (text): {}", text.stdout);
    assert!(result_lines(&text).is_empty(), "no test result line: {}", text.stdout);

    let dumped = run(&tmp, &["dump", "--core", &path]);
    assert_eq!(dumped.code, 1, "dump --core: {}{}", dumped.stdout, dumped.stderr);
    assert_eq!(printed(&dumped.stdout), both, "dump --core: {}", dumped.stdout);

    // `interface` leaves out only the E0200 of the lowering (S-1338): the E0312 of the evaluation stays.
    let iface = run(&tmp, &["interface", &path]);
    assert_eq!(iface.code, 1, "interface: {}{}", iface.stdout, iface.stderr);
    assert_eq!(printed(&iface.stdout), both, "interface: {}", iface.stdout);
}

/// §18.1, §18.2 (the row of `check`), S-1362: an instance of a generic function of one file whose body has a `Str` is made by the call of another file, and a third file has a
/// mistake of the checks; the E0200 is at the source of its cause (in `b.onsa`), as it is without the mistake, and the mistake is printed too.
#[test]
fn an_e0200_of_an_instance_is_printed_beside_a_mistake_of_the_check_in_a_third_file() {
    let p = Dir::pkg("instance_beside");
    p.write("a.onsa", "use b.{gen}\n\npub fn f() -> U32 {\n  gen(1)\n}\n");
    p.write("b.onsa", "pub fn gen[T: Copy](x: T) -> T {\n  let _ = \"hi\"\n  x\n}\n");
    p.write("c.onsa", CHECK_ERROR_FN);
    let out = run(&std::env::temp_dir(), &["check", "--json", &p.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let doc = doc_of(&out);
    let files: Vec<(String, String)> =
        diagnostics(&doc).iter().map(|d| (code_of(d).to_string(), span_of(&d["span"]).file)).collect();
    assert_eq!(
        files,
        vec![("E0200".to_string(), "b.onsa".to_string()), ("E0401".to_string(), "c.onsa".to_string())],
        "{doc}"
    );
}

/// §18.1 (the row of the manifest), S-1362: `build` gives the same diagnostics as `check` and does not look for the `prefix` after a mistake of the checks (no E1104, and the exit
/// code is 1 of the diagnostics of the source); the same package with no mistake and no diagnostic of the lowering has the E1104 of the missing `prefix` (the exit code 2 of the
/// manifest, §18.2), so the first run is not quiet because the package has none.
#[test]
fn build_gives_the_same_diagnostics_and_looks_for_the_prefix_only_after_the_checks_pass() {
    let tmp = std::env::temp_dir();
    let d = Dir::bare("build_prefix");
    d.write("onsa.toml", NO_PREFIX_MANIFEST);
    d.write("main.onsa", &format!("{UNREL}{EXPORTED}"));
    let out = run(&tmp, &["build", "--target", "host", &d.arg()]);
    assert_eq!(out.code, 1, "build: {}{}", out.stdout, out.stderr);
    assert_eq!(printed(&out.stdout), want(&[("E0312", 1), ("E0401", 8)]), "build: {}", out.stdout);
    assert!(
        !out.stdout.contains("E1104") && !out.stderr.contains("E1104"),
        "no prefix is looked for: {}{}",
        out.stdout,
        out.stderr
    );

    let fine = Dir::bare("build_prefix_fine");
    fine.write("onsa.toml", NO_PREFIX_MANIFEST);
    fine.write("main.onsa", EXPORTED.trim_start());
    let out = run(&tmp, &["build", "--target", "host", &fine.arg()]);
    assert_eq!(out.code, 2, "build of a package that has no mistake: {}{}", out.stdout, out.stderr);
    assert_eq!(
        printed(&out.stdout).iter().map(|(c, _)| c.as_str()).collect::<Vec<_>>(),
        vec!["E1104"],
        "{}",
        out.stdout
    );
}

/// S-1362 (the user's answer for `onsa graph`; §18.2, `spec/tools.md` §1): `graph` does not lower, so it draws a flow of a package whose `check` has an E0200 (the exit code 0),
/// it stops at a mistake of the checks (the exit code 1, the mistake alone), and it prints no diagnostic of the lowering beside it: the E0312 that `check` prints for the same file
/// is not printed.
#[test]
fn graph_stays_as_it_was_it_does_not_lower() {
    let tmp = std::env::temp_dir();

    let d = Dir::bare("graph_e0200");
    let path = d.file("g.onsa", &format!("{STR_FN}{THRU}"));
    let out = run(&tmp, &["graph", "thru", &path]);
    assert_eq!(out.code, 0, "graph of a flow beside an E0200 of another unit: {}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("digraph") && out.stdout.contains("_out"), "the graph is drawn: {}", out.stdout);

    let e = Dir::bare("graph_mistake");
    let path = e.file("g.onsa", &format!("{UNREL}{THRU}"));
    let out = run(&tmp, &["graph", "thru", &path]);
    assert_eq!(out.code, 1, "graph stops at a mistake of the checks: {}{}", out.stdout, out.stderr);
    assert_eq!(printed(&out.stdout), want(&[("E0401", 8)]), "the mistake alone: {}", out.stdout);
}

/// R-609, S-1362, §18.1, §6.6 (W9-12 B4b-2b): `check`, `test`, `dump --core` and `build` give the E0200 of the unit that fails to lower and the E0419 of the independent constant, in one run, in the order
/// of §18.1 (the line); `interface` keeps leaving out the E0200 of the lowering (S-1338) and gives the E0419 alone; `test` runs nothing and has the `tests` array empty, in the text and in the `--json`
/// output.
#[test]
fn the_commands_that_lower_give_the_e0419_of_the_evaluation_beside_the_e0200_of_a_unit_that_fails_to_lower() {
    let tmp = std::env::temp_dir();
    let d = Dir::bare("lowering_beside_evaluation");
    let path = d.file("lowering.onsa", LOWERING_BESIDE_EVALUATION);
    let both = want(&[("E0200", 1), ("E0419", 5)]);

    let out = run(&tmp, &["check", "--json", &path]);
    assert_eq!(out.code, 1, "check --json: {}{}", out.stdout, out.stderr);
    let doc = doc_of(&out);
    assert_eq!(coded(&doc), both, "check --json: {doc}");

    let (out, tdoc) = test_json(&tmp, &[&path]);
    assert_eq!(out.code, 1, "test --json: {}{}", out.stdout, out.stderr);
    assert_eq!(diagnostics(&tdoc), diagnostics(&doc), "test and check report one set of diagnostics");
    assert!(tests_of(&tdoc).is_empty(), "no test runs after a diagnostic: {tdoc}");

    let text = run(&tmp, &["test", &path]);
    assert_eq!(text.code, 1, "test: {}{}", text.stdout, text.stderr);
    assert_eq!(printed(&text.stdout), both, "test (text): {}", text.stdout);
    assert!(result_lines(&text).is_empty(), "no test result line: {}", text.stdout);

    let dumped = run(&tmp, &["dump", "--core", &path]);
    assert_eq!(dumped.code, 1, "dump --core: {}{}", dumped.stdout, dumped.stderr);
    assert_eq!(printed(&dumped.stdout), both, "dump --core: {}", dumped.stdout);

    // `interface` leaves out the E0200 of the lowering (S-1338): the E0419 of the evaluation stays.
    let iface = run(&tmp, &["interface", &path]);
    assert_eq!(iface.code, 1, "interface: {}{}", iface.stdout, iface.stderr);
    assert_eq!(printed(&iface.stdout), want(&[("E0419", 5)]), "interface: {}", iface.stdout);

    let b = Dir::bare("lowering_beside_evaluation_build");
    b.write("onsa.toml", NO_PREFIX_MANIFEST);
    b.write("main.onsa", LOWERING_BESIDE_EVALUATION);
    let built = run(&tmp, &["build", "--target", "host", &b.arg()]);
    assert_eq!(built.code, 1, "build: {}{}", built.stdout, built.stderr);
    assert_eq!(printed(&built.stdout), both, "build: {}", built.stdout);
}

/// §11.3, §12.5: (4, 9) precedes (5, 8). Only the expression inside
/// the sample computation has replicas, the entire constant par has none.
#[test]
fn e0419_names_only_the_first_failing_replica() {
    let d = Dir::bare("replica_note");
    let path = d.file(
        "replica_note.onsa",
        "const T: [F32; 2] = [1.0, 2.0]
pub flow f(x: F32 at sample) -> F32 at sample {
  let a = par i in 4 ..= 5 { par j in 7 ..= 9 { x * T[i + j - 11] } }
  let w = par k in 4 ..= 5 { T[k] }
  a[0][0] + w[0]
}
",
    );
    let out = run(&std::env::temp_dir(), &["check", &path]);
    assert_eq!(out.code, 1, "{}", out.stderr);
    assert_eq!(printed(&out.stdout), want(&[("E0419", 3), ("E0419", 4)]), "{}", out.stdout);
    let notes: Vec<_> = out.stdout.lines().filter(|l| l.contains("replica:")).collect();
    assert_eq!(notes, ["  note: replica: i = 4, j = 9"], "{}", out.stdout);
}
