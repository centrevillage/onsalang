//! '@latency' in 'onsa interface' and 'onsa diff --ast' (W10-08 U2/t; spec §18.2 "@latency・@export（書いたキーと項だけを §11.6 の一覧の順に。値は評価した値を…）", §12.4 "遅れの値（@latency のある flow）" after the nodes of the output and
//! before '_poisoned', spec/tools.md §3.5 (the attributes of one place are a set); S-576, S-588, S-1415 (a), (c): the field is '_latency' (U32), the JSON has '"latency": {"samples": n, "seconds": t}' with the written terms, the text has '@latency' before
//! '@export'). By hand; not asked: the other lines, the columns, the order of the terms in diff.

use std::process::Command;

use crate::test_support::{Dir, ONSA};
use serde_json::Value;

/// 'a_both' is written in the other order and evaluates to samples 64 and seconds 0.25; the flows are in the alphabetical order of their names.
const SOURCE: &str = "const BASE: U32 = 63

const HALF: F32 = 0.5

@export
@latency(seconds: HALF * 0.5, samples: BASE + 1)
pub flow a_both(x: F32 at sample) -> F32 at sample { x }

@latency(samples: 8)
@export
pub flow b_samples_only(x: F32 at sample) -> F32 at sample { x }

@latency(seconds: 0.005)
pub flow c_seconds_only(x: F32 at sample) -> F32 at sample { x }

pub flow d_none(x: F32 at sample) -> F32 at sample { x }

@export
@latency(samples: 64)
pub flow e_late(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) level: F32 at param) -> F32 at sample {
  let a = prev~(x)
  x * sample_rate() * level + a + prev~(a)
}

@latency(samples: 8)
pub flow f_small(x: F32 at sample) -> F32 at sample { x * 0.5 }
";

fn interface(tag: &str, json: bool) -> String {
    let d = Dir::bare(tag);
    let mut c = Command::new(ONSA);
    c.arg("interface");
    if json {
        c.arg("--json");
    }
    let out = c.arg(d.file("m.onsa", SOURCE)).output().expect("run onsa");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

/// §18.2: above each flow the lines '@latency' then '@export', the terms that were written, in the order of the list (samples, seconds), with the evaluated values.
#[test]
fn the_text_shows_the_evaluated_terms_in_the_order_of_the_list_and_latency_before_export() {
    let text = interface("latency_text", false);
    let got: Vec<&str> = text
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("@l") || l.starts_with("@e") || l.starts_with("pub flow "))
        .collect();
    let want = [
        "@latency(samples: 64, seconds: 0.25)",
        "@export",
        "pub flow a_both(",
        "@latency(samples: 8)",
        "@export",
        "pub flow b_samples_only(",
        "@latency(seconds: 0.005)",
        "pub flow c_seconds_only(",
        "pub flow d_none(",
        "@latency(samples: 64)",
        "@export",
        "pub flow e_late(",
        "@latency(samples: 8)",
        "pub flow f_small(",
    ];
    assert_eq!(got, want, "{text}");
}

fn flow<'a>(doc: &'a Value, name: &str) -> &'a Value {
    doc["modules"][0]["items"]
        .as_array()
        .expect("items")
        .iter()
        .find(|i| i["name"] == name)
        .unwrap_or_else(|| panic!("no flow {name}: {doc}"))
}

/// The 'State' of a flow: its size and its fields (name, type, offset, size).
fn state(doc: &Value, name: &str) -> (u64, Vec<(String, String, u64, u64)>) {
    let s = flow(doc, name)["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["name"] == format!("{name}.State"))
        .expect("State");
    let f = |x: &Value, k: &str| x[k].as_u64().expect(k);
    let fields =
        s["fields"].as_array().unwrap().iter().map(|x| {
            (x["name"].as_str().unwrap().into(), x["ty"].as_str().unwrap().into(), f(x, "offset"), f(x, "size"))
        });
    (f(s, "size"), fields.collect())
}

/// S-1415 (c): the flow item has '"latency": {"samples": 64, "seconds": 0.25}' with the written terms only; a flow with no attribute has no 'latency'.
#[test]
fn the_json_has_the_written_terms_of_the_latency_and_nothing_for_a_flow_without_it() {
    let doc: Value = serde_json::from_str(&interface("latency_json", true)).unwrap();
    let l = |n: &str| flow(&doc, n)["latency"].clone();
    assert_eq!(
        (l("a_both")["samples"].as_u64(), l("a_both")["seconds"].as_f64()),
        (Some(64), Some(0.25)),
        "{}",
        l("a_both")
    );
    assert_eq!((l("b_samples_only")["samples"].as_u64(), l("b_samples_only").get("seconds")), (Some(8), None));
    assert_eq!(l("c_seconds_only").get("samples"), None);
    assert_eq!(l("c_seconds_only")["seconds"].as_f64().map(|s| s as f32), Some(0.005f32));
    assert!(flow(&doc, "d_none").get("latency").is_none(), "{}", flow(&doc, "d_none"));
}

/// §12.4, §11.6, S-1415 (a): '_latency: U32' comes after '_out.prev_0' and before '_poisoned' (offset 16, so 24 bytes, 20 without it); 'f_small', not exported, has it at 0 ('_poisoned' 4, '_initialized' 5, 8 bytes).
#[test]
fn the_state_of_a_flow_with_the_attribute_has_the_latency_field_before_the_poisoned_mark() {
    let doc: Value = serde_json::from_str(&interface("latency_layout", true)).unwrap();
    let field = |n: &str, t: &str, o: u64, s: u64| (n.to_string(), t.to_string(), o, s);
    let (size, late) = state(&doc, "e_late");
    let before = [
        field("_sample_rate", "F32", 0, 4),
        field("level", "F32", 4, 4),
        field("a", "prev[F32]", 8, 4),
        field("_out.prev_0", "prev[F32]", 12, 4),
    ];
    let after =
        [field("_latency", "U32", 16, 4), field("_poisoned", "Bool", 20, 1), field("_initialized", "Bool", 21, 1)];
    assert_eq!((size, &late[..4], &late[4..]), (24, &before[..], &after[..]), "e_late");
    let small = [field("_latency", "U32", 0, 4), field("_poisoned", "Bool", 4, 1), field("_initialized", "Bool", 5, 1)];
    assert_eq!(state(&doc, "f_small"), (8, small.to_vec()), "f_small");
}

/// spec/tools.md §3.5, §6.5: another value of a term, another term and a missing '@latency' are differences ('~ flow f', exit 1); the order of '@export' and '@latency' is none (exit 0), both ways round.
#[test]
fn diff_ast_reports_the_values_of_the_terms_and_not_the_order_of_the_attributes() {
    let pairs = [
        ("samples", "@latency(samples: 64)", "@latency(samples: 65)", 1),
        ("seconds", "@latency(seconds: 0.5)", "@latency(seconds: 0.25)", 1),
        ("other_term", "@latency(samples: 1)", "@latency(seconds: 1.0)", 1),
        ("missing", "@latency(samples: 64)", "", 1),
        ("order", "@export\n@latency(samples: 64)", "@latency(samples: 64)\n@export", 0),
    ];
    for (name, old, new, code) in pairs {
        for (way, (a, b)) in [("", (old, new)), ("_back", (new, old))] {
            let d = Dir::bare(&format!("latency_diff_{name}{way}"));
            let flow = |attrs: &str| format!("{attrs}\npub flow f(x: F32 at sample) -> F32 at sample {{ x }}\n");
            let (a, b) = (d.file("old.onsa", &flow(a)), d.file("new.onsa", &flow(b)));
            let out = Command::new(ONSA).args(["diff", "--ast", &a, &b]).output().expect("run onsa");
            let text = String::from_utf8(out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(code), "{name}{way}: {text}");
            assert_eq!(text.lines().any(|l| l.starts_with("~ flow f")), code == 1, "{name}{way}: {text}");
        }
    }
}
