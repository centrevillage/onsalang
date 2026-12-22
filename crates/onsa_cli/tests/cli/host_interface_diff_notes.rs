//! `@host` in `onsa interface`, `onsa diff --ast` and the notes of its errors (W10-08 U1/t; spec §18.2 "`@host` … `@export`（書いたキーと項だけを…）", §11.7 "二つ目の入力で。note で一つ目を指す", §6.5 and spec/tools.md §3.5 (the
//! attributes of one place are a set); S-575, S-588, S-632; W10-08 D3: the JSON has `"host": "<kind>"`; D6: an overlap of `@param` and `@host` is E0809 at the later attribute, with a note at the earlier). By hand (not asked: the other lines of the interface, the words of a note, the columns).

use std::process::Command;

use crate::test_support::{Dir, ONSA, check, code_of};
use serde_json::Value;

const SOURCE: &str = "pub flow beats(x: F64 at sample, @param(min: 0.0, max: 1.0, default: 0.25) level: F32 at param, @host(tempo) bpm: F64 at param, @host(beat) pos: F64 at param, @host(bar_start) bar: F64 at param, @host(sig_num) num: U16 at param, @host(sig_den) den: U16 at param) -> F64 at sample { x * bpm + pos - bar }\n";

/// The name, the type and the kind of each `@host` input of `SOURCE`, in the order of the inputs.
const HOSTS: [(&str, &str, &str); 5] = [
    ("bpm", "F64", "tempo"),
    ("pos", "F64", "beat"),
    ("bar", "F64", "bar_start"),
    ("num", "U16", "sig_num"),
    ("den", "U16", "sig_den"),
];

/// §18.2: the `@host` of an input is shown with the kind that was written, as the `@param` is (the line above the input), in the order of the inputs; the `@param` is as before.
#[test]
fn the_interface_shows_the_kind_of_each_host_input_above_the_input() {
    let d = Dir::bare("host_interface");
    let out = Command::new(ONSA).arg("interface").arg(d.file("m.onsa", SOURCE)).output().expect("run onsa");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = text.lines().map(str::trim).collect();
    let got: Vec<String> = (0..lines.len())
        .filter(|&i| lines[i].starts_with("@host("))
        .flat_map(|i| [lines[i].to_string(), lines[i + 1].to_string()])
        .collect();
    let want: Vec<String> =
        HOSTS.iter().flat_map(|(n, t, k)| [format!("@host({k})"), format!("{n}: {t} at param,")]).collect();
    assert_eq!(got, want, "{text}");
    assert!(lines.contains(&"@param(min: 0.0, max: 1.0, default: 0.25)"), "{text}");
}

/// D3: the `--json` input of a `@host` has `"host": "<kind>"` and no `param`; the one of a `@param` has `param` and no `host`; the signal has neither.
#[test]
fn the_json_has_the_kind_of_a_host_input_and_not_the_param() {
    let d = Dir::bare("host_json");
    let out = Command::new(ONSA).args(["interface", "--json", &d.file("m.onsa", SOURCE)]).output().expect("run onsa");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap();
    let inputs = doc["modules"][0]["items"][0]["inputs"].as_array().unwrap_or_else(|| panic!("no inputs: {doc}"));
    let input = |n: &str| inputs.iter().find(|i| i["name"] == n).unwrap_or_else(|| panic!("no input {n}: {doc}"));
    for (name, _, kind) in HOSTS {
        assert_eq!(
            (input(name)["host"].as_str(), input(name).get("param").is_none()),
            (Some(kind), true),
            "{name}: {}",
            input(name)
        );
    }
    assert!(input("level").get("host").is_none() && input("level").get("param").is_some(), "{}", input("level"));
    assert!(input("x").get("host").is_none() && input("x").get("param").is_none(), "{}", input("x"));
}

/// The flow `f` with `attrs` before its input `bpm`.
fn flow(attrs: &str) -> String {
    format!("pub flow f(x: F64 at sample, {attrs} bpm: F64 at param) -> F64 at sample {{ x * bpm }}\n")
}

/// spec/tools.md §3.5, §6.5: another kind, and a `@host` that the other file does not have, are differences (the exit code 1 and `~ flow f`); the order of a `@param` and a `@host` on one input is none (both ways round).
/// The pairs need not pass the check of the meaning (`diff --ast` reads the syntax only).
#[test]
fn diff_ast_reports_another_kind_and_a_missing_host_and_not_the_order_of_attributes() {
    let pairs = [
        ("kind", flow("@host(tempo)"), flow("@host(beat)"), 1),
        ("missing", flow("@host(tempo)"), flow(""), 1),
        ("same", flow("@host(tempo)"), flow("@host(tempo)"), 0),
        (
            "order",
            flow("@param(min: 0.0, max: 1.0, default: 0.5) @host(tempo)"),
            flow("@host(tempo) @param(min: 0.0, max: 1.0, default: 0.5)"),
            0,
        ),
    ];
    for (name, old, new, code) in pairs {
        for (way, (a, b)) in [("", (&old, &new)), ("_back", (&new, &old))] {
            let d = Dir::bare(&format!("host_diff_{name}{way}"));
            let out = Command::new(ONSA)
                .args(["diff", "--ast", &d.file("old.onsa", a), &d.file("new.onsa", b)])
                .output()
                .expect("run onsa");
            let text = String::from_utf8(out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(code), "{name}{way}: {text}");
            assert_eq!(text.lines().any(|l| l.starts_with("~ flow f")), code == 1, "{name}{way}: {text}");
        }
    }
}

/// §11.7 (a second `@host` of a kind: E0809 at the second input, note at the first), D6: `twice` has its E0809 on line 5 with the note at the first (its attribute on line 3 or its input on line 4), `overlap` on line 11 with
/// the note at the `@param` of line 10. Exactly these two E0809.
#[test]
fn a_second_host_of_a_kind_and_an_overlap_have_a_note_at_the_first() {
    let source = "pub flow twice(\n  x: F64 at sample,\n  @host(tempo)\n  a: F64 at param,\n  @host(tempo) b: F64 at param,\n) -> F64 at sample { x * a * b }\n\npub flow overlap(\n  x: F64 at sample,\n  @param(min: 0.0, max: 1.0, default: 0.5)\n  @host(tempo) bpm: F64 at param,\n) -> F64 at sample { x * bpm }\n";
    let d = Dir::bare("host_notes");
    let diags: Vec<Value> = check(&d.file("m.onsa", source)).into_iter().filter(|d| code_of(d) == "E0809").collect();
    assert_eq!(diags.len(), 2, "{diags:?}");
    let notes = |line: u64| -> Vec<u64> {
        let d = diags
            .iter()
            .find(|d| d["span"]["line"].as_u64() == Some(line))
            .unwrap_or_else(|| panic!("no E0809 on line {line}: {diags:?}"));
        d["notes"].as_array().map_or(vec![], |n| n.iter().filter_map(|x| x["span"]["line"].as_u64()).collect())
    };
    assert!(notes(5).iter().any(|l| (3..=4).contains(l)), "twice: {diags:?}");
    assert!(notes(11).contains(&10), "overlap: {diags:?}");
}
