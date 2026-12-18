//! Doc comments, "@export" and the numbers of the event inputs in "onsa interface" (W10-01 U6/t; spec §2.1, §14.2, §18.2; R-63, S-639), from the spec, not from the output.
//! Not read, as the spec does not fix them: the indentation, the place of a doc among the attributes, where a number stands (it is read from the lines that name one event
//! input), and the columns of "--json" (a fact there is a value of the object of the item). An "@export" flow with an event is E0200 until W10-07, so it is not here.

use crate::test_support::{Dir, doc_of, run};
use serde_json::Value;
use std::sync::OnceLock;

const A: &str = "//! Module A first line.\n//! Module A second line.\n// A plain comment is not a doc.\n//// Four slashes are not a doc.\n/// Limit doc.\npub const A_LIMIT: U32 = 16
/// Pair doc one.\n/// Pair doc two.\npub struct Pair {\n  /// Left field doc.\n  left: F32,\n  right: F32,\n}\n/// Mode doc.\npub enum Mode {\n  /// Off variant doc.\n  Off,\n  On,\n}
pub struct Meter {\n  /// Peak field doc.\n  priv peak: F32,\n}
/// Sample alias doc.\npub type Sample = F32\n/// Twice function doc.\npub fn twice(x: F32) -> F32 { x }\npub fn bare_fn(x: F32) -> F32 { x }
/// Hidden function doc.\npriv fn hidden(x: F32) -> F32 { x }\n/// Hidden struct doc.\npriv struct Secret { a: F32 }
impl Pair {\n  /// Sum method doc.\n  pub fn sum(self) -> F32 { self.left }\n  /// Hidden method doc.\n  priv fn secret(self) -> F32 { self.left }\n  pub fn bare(self) -> F32 { self.right }\n}
/// Gate flow doc one.\n/// Gate flow doc two.\npub flow gate(\n  /// Signal input doc.\n  xin: F32 at sample,\n  /// Gain input doc.\n  @param(min: 0.0, max: 1.0, default: 0.5)\n  gainp: F32 at block,\n  tail: F32 at block,\n) -> F32 at sample { xin * gainp + tail }\n";
const EXPORTS: &str = "@export\npub fn ex_fn(x: F32) -> F32 { x }\npub fn pl_fn(x: F32) -> F32 { x }\npub fn pl_gn(x: F32) -> F32 { x }
/// Exported doc one.\n/// Exported doc two.\n@export\npub fn exdoc_fn(x: F32) -> F32 { x }
@export\npub flow ex_flow(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) g: F32 at block) -> F32 at sample { x * g }
pub flow pl_flow(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) g: F32 at block) -> F32 at sample { x * g }
pub flow pl_glow(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) g: F32 at block) -> F32 at sample { x * g }\n";
const EVENTS: &str = "pub flow multi(x: F32 at sample, zeta: Bool at event, y: F32 at sample, alpha: Bool at event, mid: Bool at event) -> F32 at sample { x + y }
pub flow pulses(reset: () at event, start: Bool at event) -> F32 at sample { 0.0 }
pub flow rev(alpha: Bool at event, zeta: Bool at event) -> F32 at sample { 0.0 }
pub flow solo(a: F32 at sample, tick: Bool at event) -> F32 at sample { a }\n";
/// The flows of EVENTS with the number of each of their event inputs (declaration order among the event inputs, from 0, in every flow).
const NUMBERS: &[(&str, &[(&str, u64)])] = &[
    ("multi", &[("zeta", 0), ("alpha", 1), ("mid", 2)]),
    ("pulses", &[("reset", 0), ("start", 1)]),
    ("rev", &[("alpha", 0), ("zeta", 1)]),
    ("solo", &[("tick", 0)]),
];
/// (the start of the line, the name in the JSON, the doc lines) of what A and the files with it list.
const ITEMS: &[(&str, &str, &[&str])] = &[
    ("pub const A_LIMIT", "A_LIMIT", &["Limit doc."]),
    ("pub struct Pair", "Pair", &["Pair doc one.", "Pair doc two."]),
    ("left: F32", "left", &["Left field doc."]),
    ("right: F32", "right", &[]),
    ("pub enum Mode", "Mode", &["Mode doc."]),
    ("Off", "Off", &["Off variant doc."]),
    ("priv peak: F32", "peak", &["Peak field doc."]),
    ("pub type Sample", "Sample", &["Sample alias doc."]),
    ("pub fn twice(", "twice", &["Twice function doc."]),
    ("pub fn bare_fn(", "bare_fn", &[]),
    ("pub fn sum(", "sum", &["Sum method doc."]),
    ("pub fn bare(", "bare", &[]),
    ("pub flow gate(", "gate", &["Gate flow doc one.", "Gate flow doc two."]),
    ("xin: F32", "xin", &["Signal input doc."]),
    ("gainp: F32 at block", "gainp", &["Gain input doc."]),
    ("tail: F32", "tail", &[]),
    ("pub fn c_fn(", "c_fn", &["C item doc."]),
];

/// The text and the JSON of "onsa interface" of a package, made once.
fn package(cell: &'static OnceLock<(String, Value)>, tag: &str, files: &[(&str, &str)]) -> &'static (String, Value) {
    cell.get_or_init(|| {
        let d = Dir::pkg(tag);
        files.iter().for_each(|(p, t)| d.write(p, t));
        let (t, j) = (run(d.root(), &["interface"]), run(d.root(), &["interface", "--json"]));
        assert_eq!((t.code, j.code), (0, 0), "{}{}{}", t.stdout, t.stderr, j.stderr);
        (t.stdout, doc_of(&j))
    })
}
fn docs() -> &'static (String, Value) {
    static CELL: OnceLock<(String, Value)> = OnceLock::new();
    let c = "//! Module C only line.\n\n/// C item doc.\npub fn c_fn(x: F32) -> F32 { x }\n";
    package(&CELL, "iface_docs", &[("a.onsa", A), ("b.onsa", "pub fn b_fn(x: F32) -> F32 { x }\n"), ("sub/c.onsa", c)])
}
fn exports() -> &'static (String, Value) {
    static CELL: OnceLock<(String, Value)> = OnceLock::new();
    package(&CELL, "iface_exports", &[("main.onsa", EXPORTS)])
}
fn events() -> &'static (String, Value) {
    static CELL: OnceLock<(String, Value)> = OnceLock::new();
    package(&CELL, "iface_events", &[("main.onsa", EVENTS)])
}

/// The index of the line that starts (trimmed) with head, or of an attribute line that goes on with it.
fn at(ls: &[&str], head: &str) -> usize {
    let hit = |l: &&str| l.trim().starts_with(head) || (l.trim().starts_with('@') && l.contains(head));
    ls.iter().position(hit).unwrap_or_else(|| panic!("no line {head}... in:\n{}", ls.join("\n")))
}
/// The doc lines (the text after "///") and the attribute lines in the block of lines just above line i.
fn above(ls: &[&str], i: usize) -> (Vec<String>, Vec<String>) {
    let (mut docs, mut attrs) = (vec![], vec![]);
    for l in ls[..i].iter().rev().map(|l| l.trim()) {
        match (l.strip_prefix("///"), l.starts_with('@')) {
            (Some(d), _) => docs.insert(0, d.trim().to_string()),
            (None, true) => attrs.insert(0, l.to_string()),
            _ => break,
        }
    }
    (docs, attrs)
}
fn has_export(ls: &[&str], head: &str) -> bool {
    let i = at(ls, head);
    ls[i].contains("@export") || above(ls, i).1.iter().any(|a| a.contains("@export"))
}
fn objs<'a>(v: &'a Value, out: &mut Vec<&'a Value>) {
    match v {
        Value::Object(m) => {
            out.push(v);
            m.values().for_each(|x| objs(x, out));
        }
        Value::Array(xs) => xs.iter().for_each(|x| objs(x, out)),
        _ => {}
    }
}
/// The strings that an object has itself (also in its arrays of strings).
fn texts(o: &Value) -> Vec<&str> {
    let own = o.as_object().into_iter().flat_map(|m| m.values());
    own.flat_map(|v| match v {
        Value::String(s) => vec![s.as_str()],
        Value::Array(a) => a.iter().filter_map(Value::as_str).collect(),
        _ => vec![],
    })
    .collect()
}
/// The objects that have name among their own strings (and every one of more), in the order of the document.
fn named<'a>(j: &'a Value, name: &str, more: &[&str]) -> Vec<&'a Value> {
    let mut os = vec![];
    objs(j, &mut os);
    os.into_iter().filter(|o| [name].iter().chain(more).all(|w| texts(o).contains(w))).collect()
}

#[test]
fn a_doc_comment_is_written_before_what_it_documents_and_only_for_what_is_listed() {
    let (t, j) = docs();
    let ls: Vec<&str> = t.lines().collect();
    for (head, _, doc) in ITEMS {
        assert_eq!(above(&ls, at(&ls, head)).0, *doc, "{head}:\n{t}");
        doc.iter().for_each(|d| {
            assert_eq!(t.matches(d).count(), 1, "{d} is written once (not on what a flow generates):\n{t}")
        });
    }
    for no in ["Hidden", "plain comment", "Four slashes"] {
        assert!(!t.contains(no) && !j.to_string().contains(no), "{no} is not listed:\n{t}");
    }
}

#[test]
fn the_doc_of_a_module_is_written_at_the_start_of_the_module() {
    let t = &docs().0;
    let ls: Vec<&str> = t.lines().collect();
    let heads: Vec<usize> =
        ["pub const A_LIMIT", "pub flow gate(", "pub fn b_fn(", "pub fn c_fn("].iter().map(|h| at(&ls, h)).collect();
    let marks: Vec<usize> = (0..ls.len()).filter(|&i| ls[i].trim().starts_with("//!")).collect();
    assert_eq!(marks.len(), 3, "{t}");
    for m in &marks {
        // The first item of the module is the next head after its doc, so the doc is at the start of the module.
        let (text, own) = match ls[*m].trim()[3..].trim() {
            "Module C only line." => ("Module C only line.", 3),
            a => (a, 0),
        };
        assert_eq!(heads.iter().filter(|&h| h > m).min(), Some(&heads[own]), "{text}:\n{t}");
    }
    let a = marks.iter().position(|&m| ls[m].contains("A first line")).expect("the first line of A");
    assert!(ls[marks[a] + 1].contains("A second line"), "{t}");
}

#[test]
fn the_json_holds_the_doc_comments_of_what_it_lists() {
    let j = &docs().1;
    let all = [
        ("a", &["Module A first line.", "Module A second line."][..]),
        ("sub.c", &["Module C only line."][..]),
        ("b", &[][..]),
    ];
    let items = ITEMS.iter().map(|(_, n, d)| (*n, *d)).chain(all);
    for (name, doc) in items {
        let os = named(j, name, &[]);
        let has = |o: &&Value| doc.iter().all(|d| texts(o).iter().any(|s| s.contains(d)));
        let none = |o: &&Value| texts(o).iter().all(|s| !s.contains("doc.") && !s.contains("line."));
        assert!(
            !os.is_empty() && os.iter().any(|o| if doc.is_empty() { none(o) } else { has(o) }),
            "{name} {doc:?}: {j}"
        );
    }
}

#[test]
fn export_is_written_before_an_exported_fn_and_flow_and_before_no_other() {
    let t = &exports().0;
    let ls: Vec<&str> = t.lines().collect();
    for head in ["pub fn ex_fn(", "pub fn exdoc_fn(", "pub flow ex_flow("] {
        assert!(has_export(&ls, head), "{head}:\n{t}");
    }
    for head in ["pub fn pl_fn(", "pub fn pl_gn(", "pub flow pl_flow(", "pub flow pl_glow("] {
        assert!(!has_export(&ls, head), "{head}:\n{t}");
    }
    assert_eq!(above(&ls, at(&ls, "pub fn exdoc_fn(")).0, ["Exported doc one.", "Exported doc two."], "{t}");
    assert_eq!(t.lines().filter(|l| l.contains("@export")).count(), 3, "{t}");
}

#[test]
fn a_documented_exported_flow_shows_both_the_doc_and_export() {
    static CELL: OnceLock<(String, Value)> = OnceLock::new();
    let src = "/// Echo doc.\n@export\npub flow echo(x: F32 at sample) -> F32 at sample { x }\n";
    let (t, _) = package(&CELL, "iface_export_doc", &[("main.onsa", src)]);
    let ls: Vec<_> = t.lines().collect();
    let head = "pub flow echo(";
    assert_eq!(above(&ls, at(&ls, head)).0, ["Echo doc."], "{t}");
    assert!(has_export(&ls, head), "{t}");
}

#[test]
fn the_json_tells_an_exported_item_from_one_that_is_not() {
    let j = &exports().1;
    let shape = |name: &str| named(j, name, &[])[0].to_string().replace(name, "N");
    for (ex, pl, pl2) in [("ex_fn", "pl_fn", "pl_gn"), ("ex_flow", "pl_flow", "pl_glow")] {
        assert_eq!(shape(pl), shape(pl2), "two items that are not exported have one shape: {j}");
        assert_ne!(shape(ex), shape(pl), "{ex} is exported, {pl} is not: {j}");
        assert!(shape(ex).to_lowercase().contains("export") && !shape(pl).to_lowercase().contains("export"), "{j}");
    }
}

#[test]
fn every_event_input_has_its_number_in_the_text() {
    let t = &events().0;
    for (flow, inputs) in NUMBERS {
        let block = t.split("\n\n").find(|b| b.starts_with(&format!("pub flow {flow}("))).expect("the flow");
        let words = |l: &str| l.split(|c: char| !c.is_ascii_alphanumeric()).map(str::to_lowercase).collect::<Vec<_>>();
        for (name, n) in *inputs {
            // The lines (of the header, not of a field with an offset) that name this event input and no other one.
            let own: Vec<Vec<String>> = block
                .lines()
                .filter(|l| !l.contains("offset"))
                .map(words)
                .filter(|w| {
                    w.contains(&name.to_string())
                        && inputs.iter().filter(|(o, _)| w.contains(&o.to_string())).count() == 1
                })
                .collect();
            assert!(own.iter().any(|w| w.contains(&n.to_string())), "{flow}: {name} is {n}:\n{block}");
            assert!(
                own.iter().all(|w| (0..4u64).filter(|m| m != n).all(|m| !w.contains(&m.to_string()))),
                "{flow}: {name} is only {n}:\n{block}"
            );
        }
    }
}

#[test]
fn every_event_input_has_its_number_in_the_json() {
    let j = &events().1;
    for (flow, inputs) in NUMBERS {
        let item = named(j, flow, &["flow"])[0];
        for (name, n) in *inputs {
            let os = named(item, name, &["event"]);
            let ints = |o: &&Value| o.as_object().unwrap().values().filter_map(Value::as_u64).collect::<Vec<_>>();
            assert!(os.iter().any(|o| ints(o).contains(n)), "{flow}: {name} is {n}: {item}");
        }
    }
}
