//! Names of the package tree compared as bytes (spec §15.1; S-638; W10-06 U1): `onsa.toml`, `tests`, `target` and
//! the end `.onsa`, whether the file system tells the cases apart or not. No test makes two names that differ in case only.

use crate::test_support;

use serde_json::Value;
use test_support::*;

const MANIFEST: &str = "[package]\nname = \"demo\"\nedition = \"2026\"\n";
const OK_TEST: &str = "pub fn f() -> I32 {\n  1\n}\n\ntest \"t\" {\n  assert f() == 1\n}\n";
const BAD: &str = "pub fn f() -> I32 {\n  zzz\n}\n";

fn pairs(doc: &Value) -> Vec<(String, String)> {
    let mut v: Vec<(String, String)> =
        diagnostics(doc).iter().map(|d| (code_of(d).to_string(), span_of(&d["span"]).file)).collect();
    v.sort();
    v
}

fn pair(code: &str, file: &str) -> (String, String) {
    (code.to_string(), file.to_string())
}

fn modules(d: &Dir) -> Vec<String> {
    let (out, doc) = test_json(d.root(), &[]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    identities(&doc).into_iter().map(|(m, _)| m).collect()
}

/// §15.1: a directory that has only `Onsa.toml` has no manifest: it is a usage error as a directory argument, with no
/// path, and the name as a path; a file in it is a package of its own, named as passed (`y.onsa`, not `sub/y.onsa`).
#[test]
fn a_directory_with_a_manifest_spelled_otherwise_has_no_manifest() {
    for spelling in ["Onsa.toml", "ONSA.TOML"] {
        let d = Dir::bare("name_bytes_root");
        d.write(spelling, MANIFEST);
        d.write("x.onsa", BAD);
        d.write("sub/y.onsa", BAD);
        let abs = d.arg();
        for args in [
            vec!["check", "."],
            vec!["test", "."],
            vec!["interface", abs.as_str()],
            vec!["check"],
            vec!["check", spelling],
        ] {
            let out = run(d.root(), &args);
            assert!(out.code == 2 && !out.stderr.is_empty(), "{spelling} {args:?}: {}{}", out.stdout, out.stderr);
        }
        let out = run(&d.root().join("sub"), &["check", "--json", "y.onsa"]);
        assert_eq!((out.code, pairs(&doc_of(&out))), (1, vec![pair("E0302", "y.onsa")]), "{spelling}: {}", out.stdout);
    }
}

/// §15.1: such a file in a child directory is no nested package (`n1/d.onsa` is the module `n1.d`; `n3/onsa.toml`
/// makes one), and the search upwards from a file passes it and finds the manifest above (`sub/x.onsa`).
#[test]
fn a_manifest_spelled_otherwise_in_a_child_directory_is_no_nested_package_and_is_not_found_upwards() {
    let d = Dir::pkg("name_bytes_child");
    d.write("a.onsa", OK_TEST);
    d.write("n1/Onsa.toml", MANIFEST);
    d.write("n1/d.onsa", OK_TEST);
    d.write("n2/ONSA.TOML", MANIFEST);
    d.write("n2/e.onsa", OK_TEST);
    d.write("n3/onsa.toml", MANIFEST);
    d.write("n3/g.onsa", OK_TEST);
    assert_eq!(modules(&d), ["a", "n1.d", "n2.e"]);
    let up = Dir::pkg("name_bytes_up");
    up.write("sub/ONSA.TOML", MANIFEST);
    up.write("sub/x.onsa", BAD);
    let out = run(&up.root().join("sub"), &["check", "--json", "x.onsa"]);
    assert_eq!((out.code, pairs(&doc_of(&out))), (1, vec![pair("E0302", "sub/x.onsa")]), "{}", out.stdout);
}

/// §15.1: `Tests/` and `Target/` at the root are not `tests/` and `target/`: E0320 for the names, no E0200, no usage error.
#[test]
fn tests_and_target_spelled_otherwise_at_the_root_are_ordinary_directories() {
    let d = Dir::pkg("name_bytes_dirs");
    d.write("a.onsa", OK_TEST);
    d.write("Tests/a.onsa", OK_TEST);
    d.write("Target/b.onsa", OK_TEST);
    let out = run(d.root(), &["check", "--json"]);
    assert_eq!(
        (out.code, pairs(&doc_of(&out))),
        (1, vec![pair("E0320", "Target/b.onsa"), pair("E0320", "Tests/a.onsa")]),
        "{}",
        out.stdout
    );
    for file in ["Tests/a.onsa", "Target/b.onsa"] {
        let out = run(d.root(), &["check", "--json", file]);
        assert_eq!(
            (out.code, pairs(&doc_of(&out))),
            (1, vec![pair("E0320", file)]),
            "{file}: {}{}",
            out.stdout,
            out.stderr
        );
    }
}

/// §15.1: `b.ONSA` is not a `.onsa` file: not read, and a usage error as a path.
#[test]
fn a_file_name_that_ends_in_the_other_case_is_not_a_module_file() {
    let d = Dir::pkg("name_bytes_ext");
    d.write("a.onsa", OK_TEST);
    for name in ["b.ONSA", "c.Onsa", "sub/d.ONSA"] {
        d.write(name, BAD);
    }
    assert_eq!(modules(&d), ["a"]);
    let out = run(d.root(), &["check", "sub/d.ONSA"]);
    assert!(out.code == 2 && !out.stderr.is_empty(), "{}{}", out.stdout, out.stderr);
}
