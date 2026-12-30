//! `@fp(relaxed)` in `onsa interface` (M11-04 U2/t; spec §18.2 "属性の `@fp`・`@param`・`@host`・`@latency`・`@export`",
//! §6.5; S-1545 (3), S-1600), and `onsa test --backends all` on the case of the reach of the permission (spec §13.4,
//! §15.5; S-1545 (2), R-688). Written from the text only. A marked `fn`, `flow` or method of an `impl` has the line
//! `@fp(relaxed)`; the lines of one item are in the order of the list of §6.5 (`@fp`, `@latency`, `@export`),
//! however they are written; an item without the attribute has none, and neither has a member that the compiler
//! makes for a marked flow. With `--json` the object of a marked item has `"fp": "relaxed"` and no other object has
//! a field `fp` (the order of the lines and the field are the provisional reading of S-1600). Not asked: the other
//! lines and fields.

use std::process::Command;

use crate::test_support::{Dir, ONSA, doc_of, run};
use serde_json::Value;

const SOURCE: &str = "pub struct Acc {
  v: F32,
}

impl Acc {
  @fp(relaxed)
  pub fn scaled(self, x: F32) -> F32 { self.v * x }

  pub fn plain(self) -> F32 { self.v }

  @fp(relaxed)
  fn bare_method(self) -> F32 { self.v }
}

@export
@fp(relaxed)
pub fn marked_export(x: F32) -> F32 { x * x }

@fp(relaxed)
pub rt fn marked_generic[T: Float](a: T, b: T) -> T { a * b }

@fp(relaxed)
fn marked_bare(x: F32) -> F32 { x * x }

pub fn unmarked(x: F32) -> F32 { x }

@export
@latency(samples: 8)
@fp(relaxed)
pub flow late(x: F32 at sample) -> F32 at sample { x }

@fp(relaxed)
pub flow relaxed_flow(x: F32 at sample) -> F32 at sample { x }

pub flow strict_flow(x: F32 at sample) -> F32 at sample { x }
";

/// The attribute lines directly above the only line that starts with `head`.
fn attributes<'a>(lines: &[&'a str], head: &str) -> Vec<&'a str> {
    let at: Vec<usize> = (0..lines.len()).filter(|&i| lines[i].starts_with(head)).collect();
    assert_eq!(at.len(), 1, "one line starts with '{head}': {lines:#?}");
    let mut found: Vec<&str> = lines[..at[0]].iter().rev().take_while(|l| l.starts_with('@')).copied().collect();
    found.reverse();
    found
}

#[test]
fn a_marked_fn_flow_and_method_show_the_attribute_in_the_order_of_the_list() {
    let d = Dir::bare("interface_fp");
    let out = Command::new(ONSA).arg("interface").arg(d.file("m.onsa", SOURCE)).output().expect("run onsa");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = text.lines().map(str::trim).collect();

    let fp: &[&str] = &["@fp(relaxed)"];
    let want: [(&str, &[&str]); 10] = [
        ("pub fn scaled(", fp),
        ("pub fn plain(", &[]),
        ("fn bare_method(", fp),
        ("pub fn marked_export(", &["@fp(relaxed)", "@export"]),
        ("pub rt fn marked_generic[", fp),
        ("fn marked_bare(", fp),
        ("pub fn unmarked(", &[]),
        ("pub flow late(", &["@fp(relaxed)", "@latency(samples: 8)", "@export"]),
        ("pub flow relaxed_flow(", fp),
        ("pub flow strict_flow(", &[]),
    ];
    for (head, attrs) in want {
        assert_eq!(attributes(&lines, head), attrs, "{head}: {text}");
    }
    // Seven items are marked: no other line has the attribute (the generated members of a marked flow do not).
    assert_eq!(lines.iter().filter(|l| l.contains("@fp")).count(), 7, "{text}");
}

/// Every object of the document, in the order of the document.
fn objects<'a>(v: &'a Value, out: &mut Vec<&'a Value>) {
    match v {
        Value::Object(m) => {
            out.push(v);
            m.values().for_each(|x| objects(x, out));
        }
        Value::Array(xs) => xs.iter().for_each(|x| objects(x, out)),
        _ => {}
    }
}

#[test]
fn the_json_has_the_field_on_a_marked_fn_flow_and_method_and_on_nothing_else() {
    let d = Dir::bare("interface_fp_json");
    d.write("m.onsa", SOURCE);
    let out = run(d.root(), &["interface", "--json", "m.onsa"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let doc = doc_of(&out);
    let mut all = Vec::new();
    objects(&doc, &mut all);

    let want = [
        ("scaled", true),
        ("plain", false),
        ("bare_method", true),
        ("marked_export", true),
        ("marked_generic", true),
        ("marked_bare", true),
        ("unmarked", false),
        ("late", true),
        ("relaxed_flow", true),
        ("strict_flow", false),
    ];
    let relaxed = Value::from("relaxed");
    for (name, marked) in want {
        let items: Vec<&&Value> = all.iter().filter(|o| o["name"] == name).collect();
        assert_eq!(items.len(), 1, "one object is named '{name}': {doc}");
        assert_eq!(items[0].get("fp"), marked.then_some(&relaxed), "{name}: {}", items[0]);
    }
    // Seven items are marked: no other object has the field (the generated members of a marked flow do not).
    assert_eq!(all.iter().filter(|o| o.get("fp").is_some()).count(), 7, "{doc}");
}

/// §13.4: the strict flow of the case agrees bit for bit, and the relaxed flow is finite where the interpreter is, in C
/// and in WASM.
#[test]
fn the_case_of_the_reach_of_the_permission_passes_with_every_backend() {
    let case = format!("{}/../../tests/spec/semantics/fp_relaxed_callees.onsa", env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(ONSA).args(["test", "--backends", "all", &case]).output().expect("run onsa");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(text.lines().last(), Some("3 passed, 0 failed, 3 compared"), "{text}");
}
