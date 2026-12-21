//! The keys and values of the packages' table `[[plugin]]` that do not depend on the format (CLAP,
//! VST3, AU), and the E0320 of the names a `[[plugin]]` points at (spec §14.3, §15.3, §18.1, §2.3;
//! S-580, S-597, S-718, S-99, S-827; W4-02 U4).
//!
//! The cases in `tests/spec/manifest/` check which line carries which code (`e1104_plugin_*`,
//! `e1103_plugin_*`, `e0320_plugin_flow_*`). What a marker cannot check is here:
//!
//! - a missing key is one E1104 at the heading of its table, with no fix candidate (no value is
//!   known), and a wrong value is an E1103 at the value, with none either (S-597); the cases of
//!   `tests/spec/manifest/` hold the same lines, here one manifest holds a table for each form and
//!   the whole set of keys and values is swept in one run;
//! - the errors of one table are independent of each other (§18.1), and of the E1102 of a key the
//!   table does not list;
//! - the manifest's errors stop every command before the source is read, with exit code 2;
//! - what this version does not check: `au` of the plugin and the limit of 255 for the parts of
//!   `version` (an AU target exists, S-841, S-826): `check` exits 0;
//! - S-641: a `flow` that is not the path of an `@export` flow of the package (a path of no flow, the
//!   name of the flow without its module, a flow with no `@export`, a function) is an E1103 at the
//!   value, reported by every command that reads the manifest once the source check is passed (exit
//!   code 2, no candidate), not at all when the source has an error, and in one `build` with the
//!   E1104 of a missing `prefix`;
//! - S-842, S-843: no number of `version` has an extra zero at the start, and an `id` has ASCII
//!   letters, digits, `.`, `-` and `_` only (E1103 at the value);
//! - S-718: the E0320 of a flow a `[[plugin]]` names has no fix candidate and a note whose position
//!   is in `onsa.toml`, at the `flow` value; the E0320 of a flow that is not named keeps its one
//!   candidate; so does the E0320 of every flow when the `flow` names nothing; the module in the path
//!   (the file's name, the directory's name) has none.
//!
//! The path of a `flow` is the module's path and the flow's name (`m.voice`, §15.1). The position of the E1103 of a repeated
//! `id` (the value of the table written later) is a detail the spec leaves open; it is the form of
//! the design memo of W4-02, and the notes are not checked.
//!
//! Tests that the implementation does not pass yet carry `#[ignore = "<work>"]` naming the work that
//! fixes their cause.

use crate::test_support;

use serde_json::Value;
use test_support::*;

const FLOW_SOURCE: &str = "@export\npub flow voice(x: F32 at sample) -> F32 at sample { x }\n";

/// The flow of `FLOW_SOURCE` and a type error (E0401), so that a command that reads the source would
/// report the E0401, and the manifest's error must come first.
const ERROR_SOURCE: &str =
    "@export\npub flow voice(x: F32 at sample) -> F32 at sample { x }\n\npub fn f() -> I32 {\n  true\n}\n";

type Table = Vec<(String, String)>;

/// The six keys of a `[[plugin]]`, in the order of the spec's table, with a good value; the `id` is
/// the argument.
fn good(id: &str) -> Table {
    [
        ("flow", "\"m.voice\"".to_string()),
        ("id", format!("\"{id}\"")),
        ("name", "\"Voice\"".to_string()),
        ("vendor", "\"Example\"".to_string()),
        ("version", "\"1.0.0\"".to_string()),
        ("category", "\"effect\"".to_string()),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_string(), v))
    .collect()
}

/// `good(id)` with the value of `key` replaced.
fn with(id: &str, key: &str, value: &str) -> Table {
    good(id).into_iter().map(|(k, v)| if k == key { (k, value.to_string()) } else { (k, v) }).collect()
}

/// `good(id)` without `key`.
fn without(id: &str, key: &str) -> Table {
    good(id).into_iter().filter(|(k, _)| k != key).collect()
}

/// A manifest of a package `demo` with these tables, and `tail` (more tables) after them. The lines
/// of the tables are known: `headings[i]` is the line of the heading of the table `i` (from 1), and
/// `at(i, key)` the line of its key.
struct Built {
    text: String,
    headings: Vec<u64>,
    keys: Vec<Vec<(String, u64)>>,
}

impl Built {
    fn at(&self, table: usize, key: &str) -> u64 {
        self.keys[table].iter().find(|(k, _)| k == key).unwrap_or_else(|| panic!("no key `{key}` in table {table}")).1
    }
}

fn build(tables: &[Table], tail: &str) -> Built {
    let mut lines: Vec<String> = vec!["[package]".into(), "name = \"demo\"".into(), "edition = \"2026\"".into()];
    let mut headings = Vec::new();
    let mut keys = Vec::new();
    for t in tables {
        lines.push(String::new());
        lines.push("[[plugin]]".into());
        headings.push(lines.len() as u64);
        let mut ks = Vec::new();
        for (k, v) in t {
            lines.push(format!("{k} = {v}"));
            ks.push((k.clone(), lines.len() as u64));
        }
        keys.push(ks);
    }
    Built { text: lines.join("\n") + "\n" + tail, headings, keys }
}

/// A package with that manifest and these files, written to a scratch directory.
fn package(tag: &str, manifest: &str, files: &[(&str, &str)]) -> Dir {
    let d = Dir::bare(tag);
    d.write("onsa.toml", manifest);
    for (path, text) in files {
        d.write(path, text);
    }
    d
}

/// One diagnostic of `check --json`: code, file, line, the number of fix candidates, and the object.
struct Found {
    code: String,
    file: String,
    line: u64,
    fixes: usize,
    json: Value,
}

/// `onsa check --json` of the package: the exit code and the diagnostics in the order of the
/// document.
fn check(d: &Dir) -> (i32, Vec<Found>) {
    let out = run(d.root(), &["check", "--json", &d.arg()]);
    let doc = doc_of(&out);
    let found = diagnostics(&doc)
        .iter()
        .map(|e| Found {
            code: str_of(e, "code").to_string(),
            file: str_of(&e["span"], "file").to_string(),
            line: int_of(&e["span"], "line"),
            fixes: array_of(e, "fixes").len(),
            json: e.clone(),
        })
        .collect();
    (out.code, found)
}

/// `(code, line)` of the diagnostics in `onsa.toml`, sorted.
fn manifest_places(found: &[Found]) -> Vec<(String, u64)> {
    let mut v: Vec<(String, u64)> =
        found.iter().filter(|f| f.file == "onsa.toml").map(|f| (f.code.clone(), f.line)).collect();
    v.sort();
    v
}

fn place(code: &str, line: u64) -> (String, u64) {
    (code.to_string(), line)
}

fn sorted(mut v: Vec<(String, u64)>) -> Vec<(String, u64)> {
    v.sort();
    v
}

/// The diagnostics are all in the manifest, and none has a fix candidate (S-597: no value is known).
fn only_manifest_without_candidates(found: &[Found], what: &str) {
    for f in found {
        assert_eq!(f.file, "onsa.toml", "{what}: a diagnostic outside the manifest: {} {}:{}", f.code, f.file, f.line);
        assert_eq!(f.fixes, 0, "{what}: {} at line {} has a fix candidate: {}", f.code, f.line, f.json);
    }
}

/// §15.3 `[[plugin]]` rows, §14.3 "全て必須", §18.1: a missing key is an E1104 at the heading of the
/// table that should hold it, one for each missing key, and the other tables are not reported. No
/// candidate, because no value is known for any of the keys. One manifest holds a table for each key
/// that is missing, a complete one, a table that lacks two, and a table with no key.
#[test]
fn a_missing_key_is_an_e1104_at_the_heading_without_a_candidate() {
    let keys = ["flow", "id", "name", "vendor", "version", "category"];
    let mut tables: Vec<Table> = keys.iter().map(|k| without(&format!("com.example.{k}"), k)).collect();
    tables.push(good("com.example.complete"));
    tables.push(without("com.example.two", "vendor").into_iter().filter(|(k, _)| k != "version").collect());
    tables.push(Vec::new());
    let b = build(&tables, "");
    let d = package("plugin_e1104_keys", &b.text, &[("m.onsa", FLOW_SOURCE)]);
    let (code, found) = check(&d);
    assert_eq!(code, 2, "{:?}", found.iter().map(|f| &f.json).collect::<Vec<_>>());
    let mut want: Vec<(String, u64)> = (0..6).map(|i| place("E1104", b.headings[i])).collect();
    want.extend(std::iter::repeat_with(|| place("E1104", b.headings[7])).take(2));
    want.extend(std::iter::repeat_with(|| place("E1104", b.headings[8])).take(6));
    assert_eq!(manifest_places(&found), sorted(want));
    only_manifest_without_candidates(&found, "missing keys");
    assert_eq!(found.len(), 6 + 2 + 6, "nothing but the E1104");
}

/// One table of `[[plugin]]` for each wrong `(key, TOML text of the value)`: every one is an E1103 at its value, with no
/// candidate, and nothing else is reported (exit code 2).
fn every_wrong_value_is_an_e1103_at_the_value(tag: &str, wrong: &[(&str, &str)]) {
    let tables: Vec<Table> =
        wrong.iter().enumerate().map(|(i, (k, v))| with(&format!("com.example.t{i}"), k, v)).collect();
    let b = build(&tables, "");
    let d = package(tag, &b.text, &[("m.onsa", FLOW_SOURCE)]);
    let (code, found) = check(&d);
    assert_eq!(code, 2);
    let want: Vec<(String, u64)> = wrong.iter().enumerate().map(|(i, (k, _))| place("E1103", b.at(i, k))).collect();
    assert_eq!(manifest_places(&found), sorted(want), "{:?}", wrong);
    only_manifest_without_candidates(&found, "wrong values");
    assert_eq!(found.len(), wrong.len(), "nothing but the E1103 (no E1104 for a key that is there)");
}

/// §15.3 `[[plugin]]` rows, §18.1: a value that is not a string, a `version` that is not
/// `major.minor.patch` and a `category` that is not one of the three are an E1103 at the value, with
/// no candidate. A key with a value of the wrong type is present, so it is not an E1104 as well. Each
/// wrong value is in a table of its own.
#[test]
fn a_wrong_value_is_an_e1103_at_the_value_without_a_candidate() {
    let wrong: [(&str, &str); 22] = [
        ("flow", "true"),
        ("flow", "1"),
        ("id", "1"),
        ("id", "[\"a\"]"),
        ("name", "1"),
        ("name", "2.5"),
        ("vendor", "true"),
        ("vendor", "{ a = 1 }"),
        ("version", "1"),
        ("category", "1"),
        ("version", "\"1.2\""),
        ("version", "\"1.2.3.4\""),
        ("version", "\"a.b.c\""),
        ("version", "\"1.0.0-beta\""),
        ("version", "\"\""),
        ("version", "\"1.2.x\""),
        ("category", "\"synth\""),
        ("category", "\"Effect\""),
        ("category", "\"note_effect\""),
        ("category", "\"\""),
        ("category", "\"instrument \""),
        ("category", "[\"effect\"]"),
    ];
    every_wrong_value_is_an_e1103_at_the_value("plugin_e1103_values", &wrong);
}

/// §15.3 `version` and `id` rows, S-842, S-843: a number of `version` with an extra zero at the start (`01.0.0`, `1.02.3`,
/// `1.0.00`, `00.0.0`) and an `id` with a character other than ASCII letters, digits, `.`, `-` and `_` (a space inside, at
/// the start and at the end, a line feed, Japanese letters, `/`, `:`) are an E1103 at the value, with no candidate.
#[test]
fn an_extra_zero_in_a_version_and_a_wrong_character_in_an_id_are_an_e1103() {
    let wrong: [(&str, &str); 11] = [
        ("version", "\"01.0.0\""),
        ("version", "\"1.02.3\""),
        ("version", "\"1.0.00\""),
        ("version", "\"00.0.0\""),
        ("id", "\"a b\""),
        ("id", "\" a\""),
        ("id", "\"a \""),
        ("id", "\"a\\nb\""),
        ("id", "\"音色\""),
        ("id", "\"a/b\""),
        ("id", "\"a:b\""),
    ];
    every_wrong_value_is_an_e1103_at_the_value("plugin_e1103_zero_and_id", &wrong);
}

/// §15.3 `version` and `category` rows: the values that are right are not reported. The limit of 255
/// for each part is AU's alone and this version does not check it (S-841, S-826); a zero is a number
/// and a number has any number of digits (S-842: `0.0.0`, `10.200.3000`, `99999999999.0.0`).
#[test]
fn the_right_versions_and_categories_are_not_reported() {
    let mut tables: Vec<Table> = Vec::new();
    for (i, v) in [
        "0.1.0",
        "1.0.0",
        "10.20.30",
        "1.2.300",
        "255.255.255",
        "256.1.1",
        "0.0.0",
        "10.200.3000",
        "99999999999.0.0",
        "0.10.0",
    ]
    .iter()
    .enumerate()
    {
        tables.push(with(&format!("com.example.v{i}"), "version", &format!("\"{v}\"")));
    }
    for (i, c) in ["instrument", "effect", "note-effect"].iter().enumerate() {
        tables.push(with(&format!("com.example.c{i}"), "category", &format!("\"{c}\"")));
    }
    let b = build(&tables, "");
    let d = package("plugin_right_values", &b.text, &[("m.onsa", FLOW_SOURCE)]);
    let (code, found) = check(&d);
    assert_eq!(code, 0, "{:?}", found.iter().map(|f| &f.json).collect::<Vec<_>>());
}

/// §15.3 `id` row, §14.3 ("同じ `id` の重複は誤り"), §18.1: a repeated `id` is an E1103 at the `id` value of the
/// table written later (one for each table after the first that has it); the first is not reported.
/// The position is a detail of the design memo of W4-02. Three groups: an `id` three times in a row,
/// an `id` twice with another between, and `id` that differ.
#[test]
fn a_repeated_id_is_an_e1103_at_the_later_tables() {
    let tables = vec![
        good("com.example.same"),
        good("com.example.same"),
        good("com.example.same"),
        good("com.example.x"),
        good("com.example.y"),
        good("com.example.x"),
        good("com.example.p"),
        good("com.example.q"),
    ];
    let b = build(&tables, "");
    let d = package("plugin_e1103_ids", &b.text, &[("m.onsa", FLOW_SOURCE)]);
    let (code, found) = check(&d);
    assert_eq!(code, 2);
    let want = vec![place("E1103", b.at(1, "id")), place("E1103", b.at(2, "id")), place("E1103", b.at(5, "id"))];
    assert_eq!(manifest_places(&found), sorted(want));
    only_manifest_without_candidates(&found, "repeated id");
}

/// §18.1 "互いに独立に全て": the errors of one table are independent of each other and of the E1102
/// of a key the table does not list, which does not stop the values from being read.
#[test]
fn the_errors_of_one_table_are_independent() {
    let mut t = with("com.example.voice", "name", "1");
    t = t.into_iter().map(|(k, v)| if k == "version" { (k, "\"1.2\"".to_string()) } else { (k, v) }).collect();
    t.retain(|(k, _)| k != "vendor");
    t.push(("colour".to_string(), "1".to_string()));
    // The second table repeats the `id` of the first.
    let b = build(&[t, good("com.example.voice")], "");
    let d = package("plugin_independent", &b.text, &[("m.onsa", FLOW_SOURCE)]);
    let (code, found) = check(&d);
    assert_eq!(code, 2);
    let want = vec![
        place("E1104", b.headings[0]),
        place("E1103", b.at(0, "name")),
        place("E1103", b.at(0, "version")),
        place("E1102", b.at(0, "colour")),
        place("E1103", b.at(1, "id")),
    ];
    assert_eq!(manifest_places(&found), sorted(want));
}

/// §18.1, §18.2: the other commands that read the manifest stop at the errors of `[[plugin]]` too, with
/// exit code 2, and report them only: the E0401 of the source is not reached. A missing key (E1104) and
/// a wrong value (E1103) are both there.
#[test]
fn every_command_stops_on_a_plugin_error_before_the_source() {
    let tail = "\n[targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nprovides = []\n";
    let b = build(&[without("com.example.voice", "vendor"), with("com.example.other", "version", "\"1.2\"")], tail);
    let d = package("plugin_commands", &b.text, &[("m.onsa", ERROR_SOURCE)]);
    let dir = d.arg();
    let commands: [&[&str]; 5] = [
        &["check", &dir],
        &["test", &dir],
        &["interface", &dir],
        &["graph", "voice", &dir],
        &["build", "--target", "host", &dir],
    ];
    for args in commands {
        let out = run(d.root(), args);
        assert_eq!(out.code, 2, "onsa {args:?}: {}{}", out.stdout, out.stderr);
        let mut found: Vec<&str> = out
            .stdout
            .lines()
            .filter_map(|l| l.split_once(": error[").and_then(|(_, r)| r.split_once(']')).map(|(c, _)| c))
            .collect();
        found.sort();
        assert_eq!(found, vec!["E1103", "E1104"], "onsa {args:?}: {}{}", out.stdout, out.stderr);
    }
    // The document: both in `onsa.toml`, at the heading and at the value, and no candidate.
    let (code, found) = check(&d);
    assert_eq!(code, 2);
    assert_eq!(
        manifest_places(&found),
        sorted(vec![place("E1104", b.headings[0]), place("E1103", b.at(1, "version"))])
    );
    only_manifest_without_candidates(&found, "the document");
}

/// §15.3 `au` row and S-841, S-826: this version checks neither that `au` is there for an AU target,
/// nor the limit of 255 for each part of `version`, nor the value of `au`. `check` and `test` exit 0.
/// One table for each: no `au`, `version = "1.2.300"`, and `au = { subtype = 1 }`.
#[test]
fn the_rules_for_au_alone_are_not_checked() {
    let mut with_au = good("com.example.c");
    with_au.push(("au".to_string(), "{ subtype = 1 }".to_string()));
    let tables = vec![good("com.example.a"), with("com.example.b", "version", "\"1.2.300\""), with_au];
    let tail = "\n[export]\nprefix = \"p_\"\n\n[targets.t]\nkind = \"au\"\nplatform = \"host\"\n";
    let b = build(&tables, tail);
    let d = package("plugin_au_alone", &b.text, &[("m.onsa", FLOW_SOURCE)]);
    for cmd in ["check", "test"] {
        let out = run(d.root(), &[cmd, &d.arg()]);
        assert_eq!(out.code, 0, "onsa {cmd}: {}{}", out.stdout, out.stderr);
    }
}

/// §15.3 `id` row, S-843: an `id` of ASCII letters, digits, `.`, `-` and `_` is right, however short; two `id` that
/// differ only in the case are two (the comparison tells the case apart). `name` and `vendor` are as before: Japanese
/// letters and a space alone are right (S-1414, S-1420).
#[test]
fn the_right_ids_are_not_reported() {
    let ids = ["a", "A", "0", "-", ".", "_", "com.Example-Voice_2", "com.example.voice", "Com.Example.Voice"];
    let mut tables: Vec<Table> = ids.iter().map(|id| good(id)).collect();
    let mut text = good("com.example.text");
    for (k, v) in text.iter_mut() {
        if k.as_str() == "name" {
            *v = "\"音色 プラグイン\"".to_string();
        }
        if k.as_str() == "vendor" {
            *v = "\" \"".to_string();
        }
    }
    tables.push(text);
    let b = build(&tables, "");
    let d = package("plugin_right_ids", &b.text, &[("m.onsa", FLOW_SOURCE)]);
    let (code, found) = check(&d);
    assert_eq!(code, 0, "{:?}", found.iter().map(|f| &f.json).collect::<Vec<_>>());
}

// ---- S-641: the E1103 of a `flow` that is not an `@export` flow of the package -------------------

/// A module with a flow that has `@export`, a `pub` flow with none, a flow with no `pub` and none, and a function
/// with `@export`.
const FLOW_FORMS_SOURCE: &str = "@export\npub flow voice(x: F32 at sample) -> F32 at sample { x }\n\npub flow plain(x: F32 at sample) -> F32 at sample { x }\n\nflow hidden(x: F32 at sample) -> F32 at sample { x }\n\n@export\npub fn helper(x: F32) -> F32 { x }\n";

/// The module `a.b` (the file `a/b.onsa`): a flow with `@export` in a module of a directory.
const DEEP_SOURCE: &str = "@export\npub flow deep(x: F32 at sample) -> F32 at sample { x }\n";

/// The values of `flow` that are not the path of an `@export` flow of `FLOW_FORMS_SOURCE` and `DEEP_SOURCE`.
const WRONG_FLOWS: [&str; 15] = [
    "nowhere.nothing", // no module of that path
    "m.nothing",       // the module, and no such flow
    "a.b.nothing",     // the module of a directory, and no such flow
    "voice",           // the flow without its module
    "m",               // the module without a flow
    "a.b",
    "",
    " m.voice", // a space at the start and at the end: the value is not trimmed
    "m.voice ",
    "m..voice", // two dots in a row, at the start, at the end
    "..voice",
    "m.voice.",
    "m.plain",  // a flow with no `@export`
    "m.hidden", // a flow with no `pub` and no `@export`
    "m.helper", // a function with `@export`
];

/// The codes of the diagnostics in the text of a command's output, in order.
fn codes_in(out: &Out) -> Vec<&str> {
    out.stdout
        .lines()
        .filter_map(|l| l.split_once(": error[").and_then(|(_, r)| r.split_once(']')).map(|(c, _)| c))
        .collect()
}

/// §14.3, §15.3 `flow` row, §18.1, S-641: a `flow` that is not the path of an `@export` flow of the package is an
/// E1103 at the value (at its first quote: column 8 of `flow = "…"`), one for each such table and none for the
/// right ones, with no fix candidate, and the message shows the value with its quotes. Exit code 2: the E1103 is in
/// `onsa.toml`. The package is right, so the report is made after the source check.
#[test]
fn a_flow_that_is_no_export_flow_of_the_package_is_an_e1103_at_the_value() {
    let mut tables =
        vec![with("com.example.good0", "flow", "\"m.voice\""), with("com.example.good1", "flow", "\"a.b.deep\"")];
    for (i, v) in WRONG_FLOWS.iter().enumerate() {
        tables.push(with(&format!("com.example.w{i}"), "flow", &format!("\"{v}\"")));
    }
    let b = build(&tables, "");
    let d = package("plugin_flow_wrong", &b.text, &[("m.onsa", FLOW_FORMS_SOURCE), ("a/b.onsa", DEEP_SOURCE)]);
    let (code, found) = check(&d);
    assert_eq!(code, 2, "{:?}", found.iter().map(|f| &f.json).collect::<Vec<_>>());
    let want: Vec<(String, u64)> = (0..WRONG_FLOWS.len()).map(|i| place("E1103", b.at(i + 2, "flow"))).collect();
    assert_eq!(manifest_places(&found), sorted(want));
    assert_eq!(found.len(), WRONG_FLOWS.len(), "nothing but the E1103 of the wrong values");
    only_manifest_without_candidates(&found, "wrong flows");
    for (i, v) in WRONG_FLOWS.iter().enumerate() {
        let line = b.at(i + 2, "flow");
        let f = found.iter().find(|f| f.line == line).unwrap_or_else(|| panic!("no diagnostic at line {line}"));
        assert_eq!(int_of(&f.json["span"], "col"), 8, "at the value, its first quote: {v:?}");
        let message = str_of(&f.json, "message");
        assert!(message.contains(&format!("\"{v}\"")), "the message shows the value with its quotes: {v:?}: {message}");
    }
}

/// §18.1, §18.2, S-641: every command that reads the manifest reports the E1103 of a `flow` once the source check is
/// passed, with exit code 2 and no other diagnostic: `check`, `test`, `interface`, `graph`, and the `build` and the
/// `test --target` of a `source` target. The same package with the right `flow` has none, so the E1103 is the
/// `flow`'s.
#[test]
fn every_command_reports_the_e1103_of_a_flow_after_the_source_check() {
    let tail = "\n[export]\nprefix = \"d_\"\n\n[targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nprovides = []\n";
    let b = build(&[with("com.example.voice", "flow", "\"m.nothing\"")], tail);
    let d = package("plugin_flow_commands", &b.text, &[("m.onsa", FLOW_SOURCE)]);
    let dir = d.arg();
    let commands: [&[&str]; 6] = [
        &["check", &dir],
        &["test", &dir],
        &["test", "--target", "host", &dir],
        &["interface", &dir],
        &["graph", "voice", &dir],
        &["build", "--target", "host", &dir],
    ];
    for args in commands {
        let out = run(d.root(), args);
        assert_eq!(out.code, 2, "onsa {args:?}: {}{}", out.stdout, out.stderr);
        assert_eq!(codes_in(&out), vec!["E1103"], "onsa {args:?}: {}{}", out.stdout, out.stderr);
        let at = format!("onsa.toml:{}:8:", b.at(0, "flow"));
        assert!(out.stdout.contains(&at), "onsa {args:?} at {at}: {}", out.stdout);
    }
    let right = build(&[good("com.example.voice")], tail);
    let d = package("plugin_flow_commands_ok", &right.text, &[("m.onsa", FLOW_SOURCE)]);
    for cmd in ["check", "test", "interface"] {
        let out = run(d.root(), &[cmd, &d.arg()]);
        assert_eq!(out.code, 0, "onsa {cmd}: {}{}", out.stdout, out.stderr);
    }
}

/// §18.1, S-641: when the source has an error, that error is the only report (exit code 1): the E1103 of a `flow`
/// that names nothing and of a flow with no `@export` is not reported, by `check` and by `test`.
#[test]
fn the_e1103_of_a_flow_is_not_reported_when_the_source_has_an_error() {
    let tables =
        vec![with("com.example.a", "flow", "\"nowhere.nothing\""), with("com.example.b", "flow", "\"m.plain\"")];
    let b = build(&tables, "");
    let source = "pub flow plain(x: F32 at sample) -> F32 at sample { x }\n\npub fn f() -> I32 {\n  true\n}\n";
    let d = package("plugin_flow_source_error", &b.text, &[("m.onsa", source)]);
    let (code, found) = check(&d);
    assert_eq!(code, 1);
    assert_eq!(found.iter().map(|f| f.code.as_str()).collect::<Vec<_>>(), vec!["E0401"]);
    let out = run(d.root(), &["test", &d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert_eq!(codes_in(&out), vec!["E0401"], "{}{}", out.stdout, out.stderr);
}

/// §18.1, S-641, S-832: the E1103 of a `flow` and the E1104 of a missing `prefix` are reported by one `build`
/// (exit code 2), the `prefix` is not asked of `check`, which reports the E1103 alone.
#[test]
fn the_e1103_of_a_flow_and_the_e1104_of_the_prefix_are_reported_by_one_build() {
    let tail = "\n[targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nprovides = []\n";
    let b = build(&[with("com.example.voice", "flow", "\"m.nothing\"")], tail);
    let d = package("plugin_flow_and_prefix", &b.text, &[("m.onsa", FLOW_SOURCE)]);
    let out = run(d.root(), &["build", "--target", "host", &d.arg()]);
    assert_eq!(out.code, 2, "{}{}", out.stdout, out.stderr);
    let mut codes = codes_in(&out);
    codes.sort();
    assert_eq!(codes, vec!["E1103", "E1104"], "{}{}", out.stdout, out.stderr);
    let (code, found) = check(&d);
    assert_eq!(code, 2);
    assert_eq!(found.iter().map(|f| f.code.as_str()).collect::<Vec<_>>(), vec!["E1103"]);
}

// ---- S-718: the E0320 of the names a `[[plugin]]` points at ------------------------------------

/// Two flows with a name that breaks §2.3, and a flow that uses both; the line of each name.
const BAD_NAME_LINE: u64 = 2;
const BAD_OTHER_LINE: u64 = 5;
const E0320_SOURCE: &str = "@export\npub flow BadName(x: F32 at sample) -> F32 at sample { x }\n\n@export\npub flow BadOther(x: F32 at sample) -> F32 at sample { x }\n\npub flow uses_both(x: F32 at sample) -> F32 at sample {\n  BadName~(x) + BadOther~(x)\n}\n";

fn e0320_in<'a>(found: &'a [Found], file: &str, line: u64) -> &'a Found {
    found.iter().find(|f| f.code == "E0320" && f.file == file && f.line == line).unwrap_or_else(|| {
        panic!("no E0320 at {file}:{line}: {:?}", found.iter().map(|f| (&f.code, &f.file, f.line)).collect::<Vec<_>>())
    })
}

/// §2.3 ("マニフェストが経路で名指す名前"), §15.3 `flow` row, S-718: the E0320 of the flow a `[[plugin]]`
/// names has no fix candidate, although other flows use the name; the E0320 of the flow that is not
/// named keeps its one candidate. The exit code is 1: the E0320 is in the source and the manifest is
/// right.
#[test]
fn the_e0320_of_a_named_flow_has_no_candidate_and_the_other_keeps_it() {
    let b = build(&[with("com.example.voice", "flow", "\"m.BadName\"")], "");
    let d = package("plugin_e0320_named", &b.text, &[("m.onsa", E0320_SOURCE)]);
    let (code, found) = check(&d);
    assert_eq!(code, 1);
    assert_eq!(
        found.len(),
        2,
        "the two E0320 and nothing else: {:?}",
        found.iter().map(|f| (&f.code, f.line)).collect::<Vec<_>>()
    );
    assert_eq!(e0320_in(&found, "m.onsa", BAD_NAME_LINE).fixes, 0, "the named flow: no candidate (S-718)");
    assert_eq!(e0320_in(&found, "m.onsa", BAD_OTHER_LINE).fixes, 1, "the flow that is not named keeps its candidate");
}

/// §2.3, §15.3 `flow` row, S-718: the E0320 of the named flow has a note that shows the place in the
/// manifest, the `flow` value: the note's `span` is in `onsa.toml`, at the line of the key. The wording
/// is not fixed. The flow that is not named has no note in the manifest.
#[test]
fn the_e0320_of_a_named_flow_has_a_note_that_points_at_the_manifest() {
    let b = build(&[with("com.example.voice", "flow", "\"m.BadName\"")], "");
    let d = package("plugin_e0320_note", &b.text, &[("m.onsa", E0320_SOURCE)]);
    let (_, found) = check(&d);
    let in_manifest = |f: &Found| -> Vec<u64> {
        array_of(&f.json, "notes")
            .iter()
            .filter(|n| n.get("span").is_some_and(|s| str_of(s, "file") == "onsa.toml"))
            .map(|n| int_of(&n["span"], "line"))
            .collect()
    };
    assert_eq!(
        in_manifest(e0320_in(&found, "m.onsa", BAD_NAME_LINE)),
        vec![b.at(0, "flow")],
        "one note, at the `flow` line"
    );
    assert!(in_manifest(e0320_in(&found, "m.onsa", BAD_OTHER_LINE)).is_empty(), "the flow that is not named");
}

/// S-718: a `flow` that names nothing (no module of that path, a name that is spelt otherwise) does not
/// take the candidate away from any E0320. Three tables, each names nothing.
#[test]
fn a_flow_that_names_nothing_leaves_every_e0320_as_it_is() {
    let tables = vec![
        with("com.example.a", "flow", "\"m.nothing\""),
        with("com.example.b", "flow", "\"other.BadName\""),
        with("com.example.c", "flow", "\"m.badname\""),
    ];
    let b = build(&tables, "");
    let d = package("plugin_e0320_nothing", &b.text, &[("m.onsa", E0320_SOURCE)]);
    let (code, found) = check(&d);
    assert_eq!(code, 1);
    assert_eq!(found.len(), 2, "{:?}", found.iter().map(|f| (&f.code, f.line)).collect::<Vec<_>>());
    assert_eq!(e0320_in(&found, "m.onsa", BAD_NAME_LINE).fixes, 1);
    assert_eq!(e0320_in(&found, "m.onsa", BAD_OTHER_LINE).fixes, 1);
}

/// S-718: the path decides, not the name: `m.BadName` is named, and a flow of the same name in
/// another module is not, so it keeps its candidate. The same for `Match`, whose corrected name is a
/// reserved word: the named one has no `match_` (§2.3 "下の予約語の候補も出さない"), the other has.
#[test]
fn the_path_decides_which_flow_is_named() {
    let tables = vec![with("com.example.a", "flow", "\"m.BadName\""), with("com.example.b", "flow", "\"m.Match\"")];
    let b = build(&tables, "");
    let m = "@export\npub flow BadName(x: F32 at sample) -> F32 at sample { x }\n\n@export\npub flow Match(x: F32 at sample) -> F32 at sample { x }\n";
    let other = "pub flow BadName(x: F32 at sample) -> F32 at sample { x }\n\npub flow Match(x: F32 at sample) -> F32 at sample { x }\n";
    let d = package("plugin_e0320_same_name", &b.text, &[("m.onsa", m), ("other.onsa", other)]);
    let (code, found) = check(&d);
    assert_eq!(code, 1);
    assert_eq!(e0320_in(&found, "m.onsa", 2).fixes, 0, "m.BadName is named");
    assert_eq!(e0320_in(&found, "m.onsa", 5).fixes, 0, "m.Match is named: no `match_` either");
    assert_eq!(e0320_in(&found, "other.onsa", 1).fixes, 1, "other.BadName is not named");
    assert_eq!(e0320_in(&found, "other.onsa", 3).fixes, 1, "other.Match is not named: the candidate `match_`");
}

/// §2.3, §15.1: the module in the path of a named flow (the file's name, the directory's name) has an
/// E0320 with no candidate, as it has without a `[[plugin]]`, and the other flows' E0320 are not
/// changed. The note that shows the manifest's place is the next test.
#[test]
fn the_e0320_of_a_module_in_the_path_has_no_candidate() {
    let voice = "@export\npub flow voice(x: F32 at sample) -> F32 at sample { x }\n";
    let tables = vec![
        with("com.example.a", "flow", "\"BadMod.voice\""),
        with("com.example.b", "flow", "\"BadDir.synth.voice\""),
    ];
    let b = build(&tables, "");
    let d = package(
        "plugin_e0320_modules",
        &b.text,
        &[("m.onsa", E0320_SOURCE), ("BadMod.onsa", voice), ("BadDir/synth.onsa", voice)],
    );
    let (code, found) = check(&d);
    assert_eq!(code, 1);
    for file in ["BadMod.onsa", "BadDir/synth.onsa"] {
        let on_module: Vec<&Found> = found.iter().filter(|f| f.code == "E0320" && f.file == file).collect();
        assert_eq!(on_module.len(), 1, "{file}: one E0320 at the module");
        assert_eq!(on_module[0].fixes, 0, "{file}");
    }
    // The flows of m.onsa are not named: they keep their candidates.
    assert_eq!(e0320_in(&found, "m.onsa", BAD_NAME_LINE).fixes, 1);
    assert_eq!(e0320_in(&found, "m.onsa", BAD_OTHER_LINE).fixes, 1);
}

/// §2.3 line "マニフェストが経路で名指す名前（`flow` が指す flow と、その経路の途中のモジュール）": the E0320 of the
/// module in the path also has a note that shows the manifest's place, at the `flow` value. (The task
/// asked for the flow's note; the spec's sentence and the decision S-718 name the module too.)
#[test]
fn the_e0320_of_a_module_in_the_path_has_a_note_that_points_at_the_manifest() {
    let voice = "@export\npub flow voice(x: F32 at sample) -> F32 at sample { x }\n";
    let tables = vec![
        with("com.example.a", "flow", "\"BadMod.voice\""),
        with("com.example.b", "flow", "\"BadDir.synth.voice\""),
    ];
    let b = build(&tables, "");
    let d = package(
        "plugin_e0320_module_notes",
        &b.text,
        &[("m.onsa", "pub fn f() -> I32 {\n  1\n}\n"), ("BadMod.onsa", voice), ("BadDir/synth.onsa", voice)],
    );
    let (_, found) = check(&d);
    for (file, table) in [("BadMod.onsa", 0), ("BadDir/synth.onsa", 1)] {
        let e =
            found.iter().find(|f| f.code == "E0320" && f.file == file).unwrap_or_else(|| panic!("no E0320 at {file}"));
        let lines: Vec<u64> = array_of(&e.json, "notes")
            .iter()
            .filter(|n| n.get("span").is_some_and(|s| str_of(s, "file") == "onsa.toml"))
            .map(|n| int_of(&n["span"], "line"))
            .collect();
        assert_eq!(lines, vec![b.at(table, "flow")], "{file}: one note, at the `flow` line");
    }
}
