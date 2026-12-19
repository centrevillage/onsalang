//! What the commands that read a package print when a file of it is given (spec §15.1, §18.2; S-636, S-645, S-647,
//! S-657, S-658; W10-06 U1): the line of `check <file>` on the standard error for the errors it left out (its text is
//! not fixed), the stopping diagnostics of `interface` and `graph`, and the paths that `graph <flow>` lists.

use crate::test_support;

use serde_json::Value;
use test_support::*;

fn bad_fn(name: &str, ident: &str) -> String {
    format!("pub fn {name}() -> I32 {{\n  {ident}\n}}\n")
}

fn flow(name: &str) -> String {
    format!("pub flow {name}(x: F32 at sample) -> F32 at sample {{\n  let node_{name} = x * 2.0\n  node_{name}\n}}\n")
}

/// `(code, file)` of every diagnostic of a document.
fn pairs(doc: &Value) -> Vec<(String, String)> {
    diagnostics(doc).iter().map(|d| (code_of(d).to_string(), span_of(&d["span"]).file)).collect()
}

fn pair(code: &str, file: &str) -> (String, String) {
    (code.to_string(), file.to_string())
}

fn check_json(d: &Dir, args: &[&str]) -> (Out, Value) {
    let out = run(d.root(), &[&["check", "--json"][..], args].concat());
    let doc = doc_of(&out);
    (out, doc)
}

/// The one line of the notice on the standard error, and the numbers in it.
fn notice(out: &Out, what: &str) -> Vec<String> {
    let lines: Vec<&str> = out.stderr.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines.len(), 1, "{what}: one line on the standard error: {:?}", out.stderr);
    lines[0].split(|c: char| !c.is_ascii_digit()).filter(|r| !r.is_empty()).map(str::to_string).collect()
}

/// §15.1, S-647: the errors of the other files are not printed; the line has their number (2 + 3 errors: 5, 3, 2).
#[test]
fn a_narrowed_check_tells_how_many_errors_of_other_files_it_left_out() {
    let d = Dir::pkg("notice_count");
    d.write("a.onsa", "pub fn fa() -> I32 {\n  1\n}\n");
    d.write("b.onsa", &format!("{}\n{}", bad_fn("b1", "zzz"), bad_fn("b2", "yyy")));
    d.write("c.onsa", &format!("{}\n{}\n{}", bad_fn("c1", "xxx"), bad_fn("c2", "www"), bad_fn("c3", "vvv")));
    for (file, own, left) in [("a.onsa", 0, "5"), ("b.onsa", 2, "3"), ("c.onsa", 3, "2")] {
        let (out, doc) = check_json(&d, &[file]);
        assert_eq!(out.code, i32::from(own > 0), "{file} --json: {}{}", out.stdout, out.stderr);
        assert_eq!(diagnostics(&doc).len(), own, "{file} --json: {doc}");
        assert!(pairs(&doc).iter().all(|(_, f)| f == file), "{file} --json: only its own: {doc}");
        assert!(notice(&out, file).contains(&left.to_string()), "{file} --json: {left} is left out");
        let out = run(d.root(), &["check", file]);
        assert_eq!(out.code, i32::from(own > 0), "{file}: {}{}", out.stdout, out.stderr);
        assert_eq!(out.stdout.lines().filter(|l| l.contains(": error[")).count(), own, "{file}: {}", out.stdout);
        assert!(notice(&out, file).contains(&left.to_string()), "{file}: {left} is left out");
    }
}

/// §15.1: with nothing left out there is no line (the package, a package of clean files, a file with no package).
#[test]
fn a_check_that_left_nothing_out_prints_nothing_on_the_standard_error() {
    let d = Dir::pkg("notice_none");
    d.write("a.onsa", &bad_fn("a1", "zzz"));
    d.write("b.onsa", &bad_fn("b1", "yyy"));
    let abs = d.arg();
    for args in [vec![], vec!["."], vec!["onsa.toml"], vec![abs.as_str()]] {
        let out = run(d.root(), &[&["check"][..], &args[..]].concat());
        assert_eq!((out.code, out.stderr.as_str()), (1, ""), "check {args:?}: {}", out.stdout);
    }
    let clean = Dir::pkg("notice_clean");
    clean.write("a.onsa", "pub fn fa() -> I32 {\n  1\n}\n");
    clean.write("b.onsa", "pub fn fb() -> I32 {\n  2\n}\n");
    let solo = Dir::bare("notice_solo");
    solo.write("x.onsa", &bad_fn("x1", "zzz"));
    for (dir, file, code) in [(&clean, "a.onsa", 0), (&solo, "x.onsa", 1)] {
        let out = run(dir.root(), &["check", file]);
        assert_eq!((out.code, out.stderr.as_str()), (code, ""), "check {file}: {}", out.stdout);
    }
}

/// §15.1, S-645: an error printed at one file for the whole (E0310, E0320) is left out for the others: 0 and the line.
#[test]
fn an_error_printed_at_another_file_is_a_left_out_error() {
    let cyc = Dir::pkg("notice_cycle");
    cyc.write("a.onsa", "use b.{g}\n\npub fn f() -> I32 {\n  g()\n}\n");
    cyc.write("b.onsa", "use a.{f}\n\npub fn g() -> I32 {\n  f()\n}\n");
    let dir = Dir::pkg("notice_dir");
    dir.write("Bad-Dir/a.onsa", "pub fn fa() -> I32 {\n  1\n}\n");
    dir.write("Bad-Dir/b.onsa", "pub fn fb() -> I32 {\n  1\n}\n");
    for (d, first, other, code) in
        [(&cyc, "a.onsa", "b.onsa", "E0310"), (&dir, "Bad-Dir/a.onsa", "Bad-Dir/b.onsa", "E0320")]
    {
        let (out, doc) = check_json(d, &[other]);
        assert_eq!(out.code, 0, "{other}: {}{}", out.stdout, out.stderr);
        assert!(diagnostics(&doc).is_empty(), "{other}: {doc}");
        notice(&out, other);
        let (out, doc) = check_json(d, &[first]);
        assert_eq!((out.code, out.stderr.as_str()), (1, ""), "{first}: {}", out.stdout);
        assert_eq!(pairs(&doc), [pair(code, first)], "{first}: {doc}");
    }
}

/// §15.1, S-657: an E0302 of `alpha` stops `interface` and `graph` of the clean `beta` (1); its E0200 of lowering does not.
#[test]
fn interface_and_graph_of_a_file_print_every_stopping_error_and_not_the_lowering_e0200() {
    let beta = |used: &str| format!("use alpha.{{{used}}}\n\npub fn fb() -> I32 {{\n  1\n}}\n\n{}", flow("tone"));
    let stop = Dir::pkg("scope_stop");
    stop.write("alpha.onsa", &format!("pub fn ga() -> I32 {{\n  1\n}}\n\n{}", bad_fn("bad", "zzz")));
    stop.write("sub/beta.onsa", &beta("ga"));
    assert_eq!(run(stop.root(), &["check", "sub/beta.onsa"]).code, 0);
    for args in [vec!["interface", "sub/beta.onsa"], vec!["graph", "tone", "sub/beta.onsa"]] {
        let out = run(stop.root(), &args);
        assert_eq!(out.code, 1, "{args:?}: {}{}", out.stdout, out.stderr);
        let errors: Vec<&str> = out.stdout.lines().filter(|l| l.contains(": error[")).collect();
        assert!(
            errors.len() == 1 && errors[0].starts_with("alpha.onsa:") && errors[0].contains("[E0302]"),
            "{args:?}: {}",
            out.stdout
        );
        assert!(
            !out.stdout.contains("digraph") && !out.stdout.contains("sub.beta"),
            "{args:?}: no result: {}",
            out.stdout
        );
    }
    let lower = Dir::pkg("scope_lower");
    lower.write("alpha.onsa", "pub fn text(s: Str) -> Str {\n  s\n}\n");
    lower.write("sub/beta.onsa", &beta("text"));
    assert_eq!(run(lower.root(), &["check"]).code, 1, "the package has the E0200 of lowering");
    for args in [vec!["interface", "sub/beta.onsa"], vec!["graph", "tone", "sub/beta.onsa"]] {
        let out = run(lower.root(), &args);
        assert!(
            out.code == 0 && !out.stdout.contains("E0200") && out.stdout.contains("tone"),
            "{args:?}: {}{}",
            out.stdout,
            out.stderr
        );
    }
}

fn usage_error(d: &Dir, args: &[&str]) -> String {
    let out = run(d.root(), args);
    assert_eq!((out.code, out.stdout.as_str()), (2, ""), "{args:?}: {}", out.stderr);
    out.stderr
}

/// §18.2, S-658: all the flows of that name in other modules are listed (a `use` or a `fn` of it in the range is no
/// flow); none for a name that is nowhere or a `fn` only, and none for a name with a path.
#[test]
fn graph_lists_the_paths_of_the_flows_of_that_name_in_the_other_modules() {
    let d = Dir::pkg("graph_paths");
    d.write("m1.onsa", &flow("shared"));
    d.write("sub/m2.onsa", &format!("{}\n{}", flow("shared"), flow("bothname")));
    let m3 = "use m1.{shared}\n\npub fn bothname() -> I32 {\n  1\n}\n\npub fn plain() -> I32 {\n  2\n}\n";
    d.write("m3.onsa", &format!("{m3}\n{}", flow("own")));
    let all = ["m1.shared", "sub.m2.shared", "sub.m2.bothname"];
    for (name, listed) in [
        ("shared", vec!["m1.shared", "sub.m2.shared"]),
        ("bothname", vec!["sub.m2.bothname"]),
        ("plain", vec![]),
        ("nosuch", vec![]),
    ] {
        let err = usage_error(&d, &["graph", name, "m3.onsa"]);
        for p in all {
            assert_eq!(err.contains(p), listed.contains(&p), "graph {name} m3.onsa: {p} in {err:?}");
        }
    }
    for (args, absent) in [
        (vec!["graph", "sub.m2.shared", "m3.onsa"], "m1.shared"),
        (vec!["graph", "m1.own", "m1.onsa"], "m3.own"),
        (vec!["graph", "m1.own"], "m3.own"),
    ] {
        let err = usage_error(&d, &args);
        assert!(!err.contains(absent), "{args:?}: no candidate: {err:?}");
    }
}
