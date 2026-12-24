//! M7-09 U2a (S-1530): the `flows` of `check` of `onsa_web` (contract: request, answer, range, order,
//! the fields of one flow, `let`s). Places are those of §18.1: `[line, col, end_line, end_col]`, 1-based,
//! columns count Unicode scalar values, the end is not included, grouping parentheses are included.

use onsa_web::answer;
use serde_json::{Map, Value, json};

const MANIFEST: &str = "[package]\nname = \"kit\"\nedition = \"2026\"\n";

fn tree(files: &[(&str, &str)]) -> Value {
    let mut m = Map::new();
    m.insert("onsa.toml".into(), json!(MANIFEST));
    for (name, text) in files {
        m.insert(name.to_string(), json!(text));
    }
    Value::Object(m)
}

/// The answer as a value and as text.
fn ask(request: &Value) -> (Value, String) {
    let a = answer(&request.to_string());
    let v: Value = serde_json::from_str(&a.json).unwrap_or_else(|e| panic!("not JSON: {e}: {}", a.json));
    (v, a.json)
}

fn request(files: &Value, path: Option<&str>, flows: Option<Value>) -> Value {
    let mut r = json!({"cmd": "check", "files": files});
    if let Some(p) = path {
        r["path"] = json!(p);
    }
    if let Some(f) = flows {
        r["flows"] = f;
    }
    r
}

/// No value is `null` (contract 7). `back` and `whole` are `true` or left out; an empty `reads`, `args`,
/// `modifiers` or `fields` is left out (contract 9).
fn well_formed(v: &Value, text: &str) {
    match v {
        Value::Null => panic!("a null in {text}"),
        Value::Array(a) => a.iter().for_each(|x| well_formed(x, text)),
        Value::Object(o) => {
            for (key, x) in o {
                match key.as_str() {
                    "back" | "whole" => assert_eq!(x, true, "a false `{key}` in {text}"),
                    "reads" | "args" | "modifiers" | "fields" => {
                        assert!(x.as_array().is_some_and(|a| !a.is_empty()), "an empty `{key}` in {text}");
                    }
                    _ => {}
                }
                well_formed(x, text);
            }
        }
        _ => {}
    }
}

/// `export` and `read` are booleans, `inputs`, `lets`, `names` and `value` are written when empty too
/// (contract 9).
fn written(flows: &Value, text: &str) {
    for f in flows.as_array().unwrap() {
        assert!(f["export"].is_boolean() && f["read"].is_boolean(), "{text}");
        assert!(f["inputs"].is_array() && f["lets"].is_array(), "{text}");
        for l in f["lets"].as_array().unwrap() {
            assert!(l["names"].is_array() && l["value"].is_array(), "{text}");
        }
    }
}

/// The answer of `check` with `flows: true`, which ran to the check of the sources.
fn structure(files: &Value, path: Option<&str>, exit: i64) -> Value {
    let (v, text) = ask(&request(files, path, Some(json!(true))));
    assert_eq!(v["exit"], exit, "{text}");
    assert!(v["flows"].is_array(), "no `flows`: {text}");
    well_formed(&v["flows"], &text);
    written(&v["flows"], &text);
    v
}

fn paths(v: &Value) -> Vec<&str> {
    v["flows"].as_array().unwrap().iter().map(|f| f["path"].as_str().unwrap()).collect()
}

fn flow<'a>(v: &'a Value, path: &str) -> &'a Value {
    let all = v["flows"].as_array().unwrap();
    all.iter().find(|f| f["path"] == path).unwrap_or_else(|| panic!("no flow {path} in {v}"))
}

fn position(src: &str, byte: usize) -> (u64, u64) {
    let before = &src[..byte];
    let line = before.matches('\n').count() as u64 + 1;
    let col = before.rsplit('\n').next().unwrap().chars().count() as u64 + 1;
    (line, col)
}

fn only(src: &str, needle: &str) -> usize {
    let found: Vec<usize> = src.match_indices(needle).map(|(i, _)| i).collect();
    assert_eq!(found.len(), 1, "`{needle}` is in the source {} times", found.len());
    found[0]
}

fn span(src: &str, from: usize, len: usize) -> Value {
    let (l, c) = position(src, from);
    let (el, ec) = position(src, from + len);
    json!([l, c, el, ec])
}

/// The place of the only occurrence of `needle`.
fn at(src: &str, needle: &str) -> Value {
    span(src, only(src, needle), needle.len())
}

/// The place of the first `inner` in the only occurrence of `outer`.
fn within(src: &str, outer: &str, inner: &str) -> Value {
    let i = only(src, outer) + outer.find(inner).unwrap();
    span(src, i, inner.len())
}

fn let_of<'a>(flow: &'a Value, name: &str) -> &'a Value {
    let lets = flow["lets"].as_array().unwrap_or_else(|| panic!("no lets: {flow}"));
    lets.iter().find(|l| l["names"] == json!([name])).unwrap_or_else(|| panic!("no let {name}: {flow}"))
}

/// `(names, ty, clock)` of each `let`, `None` where the field is left out.
fn typed(flow: &Value) -> Vec<(String, Option<String>, Option<String>)> {
    let text = |v: &Value| v.as_str().map(str::to_string);
    let lets = flow["lets"].as_array().unwrap_or_else(|| panic!("no lets: {flow}"));
    lets.iter()
        .map(|l| {
            let names: Vec<&str> = l["names"].as_array().unwrap().iter().map(|n| n.as_str().unwrap()).collect();
            (names.join(","), text(&l["ty"]), text(&l["clock"]))
        })
        .collect()
}

fn row(name: &str, ty: Option<&str>, clock: Option<&str>) -> (String, Option<String>, Option<String>) {
    (name.into(), ty.map(str::to_string), clock.map(str::to_string))
}

/// `(name, ty, clock)` of each input.
fn inputs(flow: &Value) -> Vec<(&str, &str, &str)> {
    let all = flow["inputs"].as_array().unwrap();
    all.iter().map(|i| (i["name"].as_str().unwrap(), i["ty"].as_str().unwrap(), i["clock"].as_str().unwrap())).collect()
}

const KIT_MAIN: &str = "use parts.gain
use std.dsp.smooth

flow zed(a: F32 at sample, b: F32 at param) -> F32 at sample {
  a * b
}

priv flow inner(a: F32 at sample, b: F32 at param) -> F32 at sample {
  a * b
}

@export
pub flow top(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) g: F32 at param) -> F32 at sample {
  smooth~(inner~(x, g) + gain~(x), g) + zed~(x, g)
}
";
const KIT_PARTS: &str = "pub flow gain(x: F32 at sample) -> F32 at sample {
  x
}

priv flow hidden(x: F32 at sample) -> F32 at sample {
  x
}

flow level(x: F32 at sample) -> F32 at sample {
  hidden~(x)
}
";
const KIT_DEEP: &str = "pub flow deep(x: F32 at sample) -> F32 at sample {
  x
}
";

fn kit() -> Value {
    tree(&[("main.onsa", KIT_MAIN), ("parts.onsa", KIT_PARTS), ("a/b.onsa", KIT_DEEP)])
}

/// Flows in one file, errors in another.
fn split_errors() -> Value {
    tree(&[
        ("main.onsa", "pub flow f(x: F32 at sample) -> F32 at sample {\n  let y = x * true\n  y\n}\n"),
        ("dsp/osc.onsa", "pub fn g() -> I32 {\n  nope\n}\n"),
        ("clean.onsa", "pub flow h(x: F32 at sample) -> F32 at sample {\n  x\n}\n"),
    ])
}

/// Contract 1, 2: `flows` left out or false gives the answer of today.
#[test]
fn flows_false_is_the_answer_without_flows() {
    onsa_diag::stack::run(|| {
        for (files, path) in [(kit(), None), (split_errors(), Some("main.onsa")), (split_errors(), None)] {
            let omitted = ask(&request(&files, path, None)).0;
            let off = ask(&request(&files, path, Some(json!(false)))).0;
            assert_eq!(off, omitted);
            assert!(omitted.get("flows").is_none(), "{omitted}");
        }
    });
}

/// Contract 2: `flows: true` adds `flows` and changes no other field, with errors in other files and a
/// `path` that is a file.
#[test]
fn flows_true_adds_only_the_flows() {
    onsa_diag::stack::run(|| {
        let cases = [
            (kit(), None, 0),
            (split_errors(), None, 1),
            (split_errors(), Some("main.onsa"), 1),
            (split_errors(), Some("clean.onsa"), 0),
            (split_errors(), Some("dsp/osc.onsa"), 1),
            (split_errors(), Some("onsa.toml"), 1),
        ];
        for (files, path, exit) in cases {
            let omitted = ask(&request(&files, path, None)).0;
            assert_eq!(omitted["exit"], exit, "{path:?}: {omitted}");
            let mut on = structure(&files, path, exit);
            on.as_object_mut().unwrap().remove("flows");
            assert_eq!(on, omitted, "{path:?}");
        }
    });
}

/// Contract 1: a value that is not a boolean is refused as `html` of `build` refuses it.
#[test]
fn flows_that_is_not_a_boolean_is_refused() {
    onsa_diag::stack::run(|| {
        structure(&kit(), None, 0);
        for value in [json!("true"), json!(1), json!(null), json!([]), json!({})] {
            let (v, text) = ask(&request(&kit(), None, Some(value.clone())));
            let html = json!({"cmd": "build", "files": kit(), "target": "web", "html": value});
            let (h, _) = ask(&html);
            assert_eq!(v["exit"], h["exit"], "{value}: {text}");
            assert_eq!(v["exit"], 2, "{value}: {text}");
            assert!(v["error"].as_str().is_some_and(|s| !s.is_empty()), "{value}: {text}");
            assert!(v.get("flows").is_none() && v.get("diagnostics").is_none(), "{value}: {text}");
        }
    });
}

/// White space outside the strings of a JSON text.
fn loose_space(text: &str) -> bool {
    let (mut in_string, mut escaped) = (false, false);
    for c in text.chars() {
        if in_string {
            (in_string, escaped) = (escaped || c != '"', !escaped && c == '\\');
        } else if c == '"' {
            in_string = true;
        } else if c.is_whitespace() {
            return true;
        }
    }
    false
}

/// Contract 2, S-1530 5: every answer of `onsa_web` is written without line breaks and indents.
#[test]
fn every_answer_is_compact() {
    onsa_diag::stack::run(|| {
        let requests = [
            request(&kit(), None, None),
            request(&kit(), None, Some(json!(true))),
            request(&split_errors(), None, Some(json!(false))),
            request(&split_errors(), None, Some(json!(true))),
            json!({"cmd": "interface", "files": kit()}),
            json!({"cmd": "version"}),
            json!({"cmd": "nope"}),
        ];
        for r in requests {
            let text = ask(&r).1;
            assert!(!loose_space(&text) && !text.contains('\n'), "{}: {text}", r["cmd"]);
        }
    });
}

/// Contract 3: a file of the package gives the flows declared in it.
#[test]
fn a_file_gives_the_flows_it_declares() {
    onsa_diag::stack::run(|| {
        let of = |path: &str| {
            let v = structure(&kit(), Some(path), 0);
            let mut p: Vec<String> = paths(&v).into_iter().map(str::to_string).collect();
            p.sort();
            (p, v)
        };
        let (main, v) = of("main.onsa");
        assert_eq!(main, ["main.inner", "main.top", "main.zed"]);
        assert!(v["flows"].as_array().unwrap().iter().all(|f| f["file"] == "main.onsa"), "{v}");
        assert_eq!(of("parts.onsa").0, ["parts.gain", "parts.hidden", "parts.level"]);
        let (deep, v) = of("a/b.onsa");
        assert_eq!(deep, ["a.b.deep"]);
        assert_eq!(flow(&v, "a.b.deep")["file"], "a/b.onsa");
        assert_eq!(flow(&v, "a.b.deep")["name"], "deep");
    });
}

/// Contract 3: no `path`, `onsa.toml` or the directory of the package give all flows of the package,
/// `priv` and unexported ones too, and none of std.
#[test]
fn the_package_gives_all_its_flows_and_none_of_std() {
    onsa_diag::stack::run(|| {
        let all = ["a.b.deep", "main.inner", "main.top", "main.zed", "parts.gain", "parts.hidden", "parts.level"];
        let mut under = Map::new();
        for (file, text) in kit().as_object().unwrap() {
            under.insert(format!("pkg/{file}"), text.clone());
        }
        let under = Value::Object(under);
        for (files, path) in [(kit(), None), (kit(), Some("onsa.toml")), (under.clone(), Some("pkg"))] {
            let v = structure(&files, path, 0);
            let mut got = paths(&v);
            got.sort_unstable();
            assert_eq!(got, all, "{path:?}");
        }
    });
}

/// Contract 3: a single file without a manifest.
#[test]
fn a_single_file_without_a_manifest_gives_its_flows() {
    onsa_diag::stack::run(|| {
        let src = "pub flow f(x: F32 at sample) -> F32 at sample {\n  x\n}\n";
        let v = structure(&json!({"solo.onsa": src}), Some("solo.onsa"), 0);
        assert_eq!(paths(&v), ["solo.f"]);
        assert_eq!(v["flows"][0]["file"], "solo.onsa");
        assert_eq!(v["flows"][0]["name_span"], span(src, only(src, "f("), 1));
    });
}

/// Contract 3: the order is that of the flows of `interface` (which leaves `priv` out).
#[test]
fn the_order_is_that_of_interface() {
    onsa_diag::stack::run(|| {
        let (i, text) = ask(&json!({"cmd": "interface", "files": kit()}));
        let mut want = vec![];
        for module in i["interface"]["modules"].as_array().unwrap() {
            for item in module["items"].as_array().unwrap() {
                if item["kind"] == "flow" {
                    want.push(format!("{}.{}", module["path"].as_str().unwrap(), item["name"].as_str().unwrap()));
                }
            }
        }
        assert_eq!(want.len(), 5, "{text}");
        let v = structure(&kit(), None, 0);
        let got: Vec<&str> = paths(&v).into_iter().filter(|p| *p != "main.inner" && *p != "parts.hidden").collect();
        assert_eq!(got, want);
    });
}

/// Contract 2: the check of the sources with no flow gives `[]`.
#[test]
fn no_flow_is_an_empty_list() {
    onsa_diag::stack::run(|| {
        let ok = tree(&[("main.onsa", "pub fn h() -> I32 {\n  1\n}\n")]);
        let bad = tree(&[("main.onsa", "pub fn h() -> I32 {\n  true\n}\n")]);
        let other = tree(&[("main.onsa", "pub fn h() -> I32 {\n  1\n}\n"), ("f.onsa", KIT_DEEP)]);
        assert_eq!(structure(&ok, None, 0)["flows"], json!([]));
        assert_eq!(structure(&bad, None, 1)["flows"], json!([]));
        assert_eq!(structure(&other, Some("main.onsa"), 0)["flows"], json!([]));
    });
}

/// Contract 2: an answer with exit 2 has no `flows` and is that without `flows`.
#[test]
fn exit_2_has_no_flows() {
    onsa_diag::stack::run(|| {
        let main = "pub flow f(x: F32 at sample) -> F32 at sample {\n  x\n}\n";
        let manifest = |m: &str| json!({"onsa.toml": m, "main.onsa": main});
        let cases = [
            (manifest("[package]\nname = \"kit\"\nedition = \"1999\"\n"), None),
            (manifest("[package\n"), None),
            (kit(), Some("gone.onsa")),
            (kit(), Some("a")),
            (json!({"main.onsa": main}), None),
            (json!({}), None),
        ];
        for (files, path) in cases {
            let (v, text) = ask(&request(&files, path, Some(json!(true))));
            assert_eq!(v["exit"], 2, "{path:?}: {text}");
            assert!(v.get("flows").is_none(), "{path:?}: {text}");
            assert_eq!(v, ask(&request(&files, path, None)).0, "{path:?}");
        }
    });
}

const HEADS: &str = "pub struct Stereo {
  l: F32,
  r: F32,
}

flow plain(x: F32 at sample, q: U32 at param, b: Bool at init, n: U32 at event, a: [F32; 2] at sample) -> Stereo at sample {
  let k = x + F32.from(q) + F32.from(n) + a[0]
  let s = if b { k } else { 0.0 }
  Stereo { l: s, r: s }
}

/// Ticks.
pub flow ticks(n: U32 at event) -> U32 at event {
  Some(n)
}

priv flow quiet() -> F32 at sample {
  0.5
}

@export
pub flow out(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) g: F32 at param) -> F32 at sample {
  x * g
}
";

/// Contract 4: the header fields of a flow.
#[test]
fn the_places_and_names_of_a_flow() {
    onsa_diag::stack::run(|| {
        let v = structure(&tree(&[("main.onsa", HEADS)]), None, 0);
        let f = flow(&v, "main.plain");
        assert_eq!(f["name"], "plain");
        assert_eq!(f["file"], "main.onsa");
        assert_eq!(f["read"], true);
        assert_eq!(f["export"], false, "{f}");
        let start = only(HEADS, "flow plain");
        let end = only(HEADS, "r: s }\n}") + "r: s }\n}".len();
        assert_eq!(f["span"], span(HEADS, start, end - start));
        assert_eq!(f["name_span"], within(HEADS, "flow plain", "plain"));
        let brace = only(HEADS, "Stereo at sample {") + "Stereo at sample ".len();
        assert_eq!(f["body_span"], span(HEADS, brace, end - brace));
        let t = flow(&v, "main.ticks");
        let start = only(HEADS, "pub flow ticks");
        let end = only(HEADS, "Some(n)\n}") + "Some(n)\n}".len();
        assert_eq!(t["span"], span(HEADS, start, end - start));
        let o = flow(&v, "main.out");
        assert_eq!(o["export"], true, "{o}");
        assert_eq!(o["name_span"], within(HEADS, "flow out(", "out"));
        let start = only(HEADS, "@export");
        let end = only(HEADS, "x * g\n}") + "x * g\n}".len();
        assert_eq!(o["span"], span(HEADS, start, end - start));
        let head = "0.5) g: F32 at param) -> F32 at sample {";
        let brace = only(HEADS, head) + head.len() - 1;
        assert_eq!(o["body_span"], span(HEADS, brace, end - brace));
        let q = flow(&v, "main.quiet");
        let start = only(HEADS, "priv flow quiet");
        let end = only(HEADS, "0.5\n}") + "0.5\n}".len();
        assert_eq!(q["span"], span(HEADS, start, end - start));
        assert_eq!((&q["inputs"], &q["lets"]), (&json!([]), &json!([])));
    });
}

/// Contract 9: the `span` of an input is its name, with an attribute too.
#[test]
fn the_span_of_an_input_is_its_name() {
    onsa_diag::stack::run(|| {
        let v = structure(&tree(&[("main.onsa", HEADS)]), None, 0);
        let all = |path: &str| -> Vec<Value> {
            flow(&v, path)["inputs"].as_array().unwrap().iter().map(|i| i["span"].clone()).collect()
        };
        let want = [("(x: F32 at sample, q", "x"), ("q: U32", "q"), ("b: Bool", "b"), ("n: U32 at event, a", "n")];
        let mut want: Vec<Value> = want.iter().map(|(outer, name)| within(HEADS, outer, name)).collect();
        want.push(within(HEADS, "a: [F32; 2]", "a"));
        assert_eq!(all("main.plain"), want);
        assert_eq!(all("main.out")[1], within(HEADS, "0.5) g", "g"));
    });
}

/// Contract 9: `ty` and `clock` are written as `interface` writes them: derived clocks, types of other
/// modules and generic types too.
#[test]
fn types_and_clocks_are_written_as_interface_writes_them() {
    onsa_diag::stack::run(|| {
        let shapes = "pub struct Out {
  l: F32,
  r: F32,
}

pub struct Gain {
  g: F32,
}

pub struct Pair[T] {
  a: T,
  b: T,
}
";
        let main = "use shapes.Gain
use shapes.Out
use shapes.Pair

flow slow(x: F32 at (sample / 4)) -> F32 at (sample / 4) {
  x
}

flow thru(x: F32 at sample) -> F32 at sample {
  x
}

flow f(s: Gain at param, p: Pair[F32] at param, x: F32 at sample) -> Out at sample {
  let t = s
  let q = p
  let y = thru~(p.b).down~(4)
  Out { l: x * t.g + q.a, r: y at sample }
}
";
        let files = tree(&[("main.onsa", main), ("shapes.onsa", shapes)]);
        let v = structure(&files, None, 0);
        let (i, text) = ask(&json!({"cmd": "interface", "files": files}));
        let modules = i["interface"]["modules"].as_array().unwrap();
        let module = modules.iter().find(|m| m["path"] == "main").unwrap_or_else(|| panic!("{text}"));
        for name in ["slow", "f"] {
            let items = module["items"].as_array().unwrap();
            let want = items.iter().find(|x| x["name"] == name).unwrap_or_else(|| panic!("{text}"));
            let got = flow(&v, &format!("main.{name}"));
            let pairs: Vec<(&Value, &Value)> =
                want["inputs"].as_array().unwrap().iter().map(|x| (&x["ty"], &x["clock"])).collect();
            let header: Vec<(&Value, &Value)> =
                got["inputs"].as_array().unwrap().iter().map(|x| (&x["ty"], &x["clock"])).collect();
            assert_eq!(header, pairs, "{name}");
            assert_eq!((&got["out"]["ty"], &got["out"]["clock"]), (&want["out"], &want["out_clock"]), "{name}");
        }
        let slow = flow(&v, "main.slow");
        // With or without parentheses: as `interface` writes it, compared above.
        let derived = slow["out"]["clock"].as_str().unwrap_or_default();
        assert!(derived.contains("sample / 4"), "{slow}");
        let f = flow(&v, "main.f");
        let pair = f["inputs"][1]["ty"].as_str().unwrap_or_default();
        assert!(pair.ends_with("Pair[F32]"), "{f}");
        let lets = typed(f);
        assert_eq!(lets[0], row("t", f["inputs"][0]["ty"].as_str(), Some("param")));
        assert_eq!(lets[1], row("q", Some(pair), Some("param")));
        assert_eq!(lets[2], row("y", Some("F32"), Some(derived)));
    });
}

/// Contract 4: the types and clocks of the inputs and of the output, those of the header.
#[test]
fn the_types_and_clocks_of_the_header() {
    onsa_diag::stack::run(|| {
        let v = structure(&tree(&[("main.onsa", HEADS)]), None, 0);
        let f = flow(&v, "main.plain");
        assert_eq!(
            inputs(f),
            [
                ("x", "F32", "sample"),
                ("q", "U32", "param"),
                ("b", "Bool", "init"),
                ("n", "U32", "event"),
                ("a", "[F32; 2]", "sample")
            ]
        );
        assert_eq!((&f["out"]["ty"], &f["out"]["clock"]), (&json!("Stereo"), &json!("sample")));
        let t = flow(&v, "main.ticks");
        assert_eq!((&t["out"]["ty"], &t["out"]["clock"]), (&json!("U32"), &json!("event")));
        assert_eq!(inputs(flow(&v, "main.out")), [("x", "F32", "sample"), ("g", "F32", "param")]);
    });
}

/// Contract 4: an error in the body leaves the header.
#[test]
fn an_error_in_the_body_leaves_the_header() {
    onsa_diag::stack::run(|| {
        for body in ["let y = x * true\n  y", "let y = x + nope\n  y", "let y = x at param\n  y", "let y = y * x\n  y"]
        {
            let src = format!("flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {{\n  {body}\n}}\n");
            let v = structure(&tree(&[("main.onsa", &src)]), None, 1);
            let f = flow(&v, "main.f");
            assert_eq!(inputs(f), [("x", "F32", "sample"), ("g", "F32", "param")], "{body}");
            assert_eq!((&f["out"]["ty"], &f["out"]["clock"]), (&json!("F32"), &json!("sample")), "{body}");
            assert_eq!(f["read"], true, "{body}");
        }
    });
}

const SHAPES: &str = "pub struct Inner {
  v: F32,
}

pub struct Wide {
  r: F32,
  l: F32,
  i: Inner,
  a: [F32; 2],
  priv hidden: F32,
}

impl Wide {
  pub rt fn sum(self) -> F32 {
    self.l + self.r
  }
}

pub struct Pair[T] {
  a: T,
  b: T,
}

pub struct Sealed {
  priv a: F32,
}
";
const SHAPES_USE: &str = "use shapes.Pair
use shapes.Sealed
use shapes.Wide

pub struct Flat {
  r: F32,
  l: F32,
  a: [F32; 2],
}

flow pass(w: Wide at param, p: Pair[F32] at param, t: (F32, F32) at param, z: Sealed at param, f: F32 at sample) -> Flat at sample {
  let k = p.a + t.0 + w.sum() + w.i.v
  Flat { r: f, l: k, a: [f, w.l] }
}
";

/// Contract 4: `fields` are the visible direct fields of a named struct that is not generic, in the order
/// of the declaration.
#[test]
fn the_fields_of_a_named_struct() {
    onsa_diag::stack::run(|| {
        let v = structure(&tree(&[("main.onsa", SHAPES_USE), ("shapes.onsa", SHAPES)]), None, 0);
        let f = flow(&v, "main.pass");
        let all = f["inputs"].as_array().unwrap();
        assert_eq!(
            all[0]["fields"],
            json!([["r", "F32"], ["l", "F32"], ["i", "shapes.Inner"], ["a", "[F32; 2]"]]),
            "{f}"
        );
        assert_eq!(f["out"]["fields"], json!([["r", "F32"], ["l", "F32"], ["a", "[F32; 2]"]]), "{f}");
        for i in &all[1..] {
            assert!(i.get("fields").is_none(), "{i}");
        }
    });
}

/// Contract 4: the direct `let`s of the body in the order of the text; `names` in the order of the text,
/// none for `_`.
#[test]
fn the_names_of_the_lets() {
    onsa_diag::stack::run(|| {
        let src = "pub struct Two {
  a: F32,
  b: F32,
}

flow f(x: F32 at sample, s: Two at param) -> F32 at sample {
  let Two { b: bb, a: aa } = s
  let (q, _) = (x, aa)
  let _ = prev~(x)
  let z = bb * q
  z
}
";
        let v = structure(&tree(&[("main.onsa", src)]), None, 0);
        let lets = flow(&v, "main.f")["lets"].as_array().unwrap().clone();
        let names: Vec<&Value> = lets.iter().map(|l| &l["names"]).collect();
        assert_eq!(names, [&json!(["bb", "aa"]), &json!(["q"]), &json!([]), &json!(["z"])]);
        let spans: Vec<&Value> = lets.iter().map(|l| &l["span"]).collect();
        let texts = ["let Two { b: bb, a: aa } = s", "let (q, _) = (x, aa)", "let _ = prev~(x)", "let z = bb * q"];
        assert_eq!(spans, texts.map(|t| at(src, t)).iter().collect::<Vec<_>>());
        let name_spans: Vec<&Value> = lets.iter().map(|l| &l["name_span"]).collect();
        let want = [
            ("let Two { b: bb, a: aa }", "Two { b: bb, a: aa }"),
            ("let (q, _)", "(q, _)"),
            ("let _ =", "_"),
            ("let z", "z"),
        ]
        .map(|(outer, pattern)| within(src, outer, pattern));
        assert_eq!(name_spans, want.iter().collect::<Vec<_>>());
    });
}

/// Contract 6: places after Japanese text and an emoji count scalar values; grouping parentheses are
/// included.
#[test]
fn places_count_scalar_values_and_take_parentheses() {
    onsa_diag::stack::run(|| {
        let src = "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let a = if '😀' == '音' { x } else { x * g }
  let b = (a * g)
  let c = ((b)) // 音声 😀
  c
}
";
        let v = structure(&tree(&[("main.onsa", src)]), None, 0);
        let f = flow(&v, "main.f");
        let a = let_of(f, "a");
        assert_eq!(a["span"], at(src, "let a = if '😀' == '音' { x } else { x * g }"));
        let b = let_of(f, "b");
        assert_eq!(b["span"], at(src, "let b = (a * g)"));
        assert_eq!(b["name_span"], within(src, "let b", "b"));
        let c = let_of(f, "c");
        assert_eq!(c["span"], at(src, "let c = ((b))"));
    });
}

/// Contract 4: with no error, every `let` has its type and its clock; a constant has no clock.
#[test]
fn the_types_and_clocks_of_the_lets_of_a_flow_without_errors() {
    onsa_diag::stack::run(|| {
        let src = "pub struct Two {
  a: F32,
  b: F32,
}

flow f(x: F32 at sample, g: F32 at param, n: U32 at event) -> F32 at sample {
  let k: F32 = 2.0
  let sr = sample_rate()
  let p = g * k
  let e = n + 1
  let t = Two { a: x, b: p }
  let big = t.a > sr
  let y = x * p + F32.from(e)
  if big { y } else { t.b }
}
";
        let v = structure(&tree(&[("main.onsa", src)]), None, 0);
        assert_eq!(
            typed(flow(&v, "main.f")),
            [
                row("k", Some("F32"), None),
                row("sr", Some("F32"), Some("init")),
                row("p", Some("F32"), Some("param")),
                row("e", Some("U32"), Some("event")),
                row("t", Some("Two"), Some("sample")),
                row("big", Some("Bool"), Some("sample")),
                row("y", Some("F32"), Some("sample")),
            ]
        );
    });
}

/// The flow of `src` has errors of `codes`; `main.clean` beside it has all its types and clocks.
fn typed_of_an_error(body: &str, code: &str) -> Vec<(String, Option<String>, Option<String>)> {
    let src = format!(
        "flow one(a: F32 at sample) -> F32 at sample {{
  a
}}

flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {{
{body}}}

flow clean(x: F32 at sample) -> F32 at sample {{
  let c = x * 2.0
  c
}}
"
    );
    let v = structure(&tree(&[("main.onsa", &src)]), None, 1);
    let codes: Vec<&Value> = v["diagnostics"].as_array().unwrap().iter().map(|d| &d["code"]).collect();
    assert_eq!(codes, [code], "{v}");
    assert_eq!(typed(flow(&v, "main.clean")), [row("c", Some("F32"), Some("sample"))]);
    typed(flow(&v, "main.f"))
}

/// Contract 4: a type error (E0401) keeps the types of the `let`s before it and the annotated types, and
/// no clock.
#[test]
fn a_type_error_keeps_the_types_before_it() {
    onsa_diag::stack::run(|| {
        let body = "  let a = x * 2.0
  let b = g * 2.0
  let c = a * true
  let d: F32 = b
  let e = d + c
  e
";
        assert_eq!(
            typed_of_an_error(body, "E0401"),
            [
                row("a", Some("F32"), None),
                row("b", Some("F32"), None),
                row("c", None, None),
                row("d", Some("F32"), None),
                row("e", None, None),
            ]
        );
    });
}

/// Contract 4: a wrong number of arguments (E0412) is as a type error.
#[test]
fn an_arity_error_keeps_the_types_before_it() {
    onsa_diag::stack::run(|| {
        let body = "  let a = x * 2.0
  let b = one~(a, g)
  let c: F32 = b
  let d = c + a
  d
";
        assert_eq!(
            typed_of_an_error(body, "E0412"),
            [row("a", Some("F32"), None), row("b", None, None), row("c", Some("F32"), None), row("d", None, None)]
        );
    });
}

/// Contract 4: a name error (E0302) or an error of the order (E0801) leaves the annotated types only.
#[test]
fn a_name_or_order_error_leaves_the_annotated_types() {
    onsa_diag::stack::run(|| {
        for (body, code) in [
            ("  let a = x * 2.0\n  let b: F32 = a + nope\n  let c = b * g\n  c\n", "E0302"),
            ("  let a = c * 2.0\n  let b: F32 = x\n  let c = a + b * g\n  c\n", "E0801"),
        ] {
            assert_eq!(
                typed_of_an_error(body, code),
                [row("a", None, None), row("b", Some("F32"), None), row("c", None, None)],
                "{code}"
            );
        }
    });
}

/// Contract 4: an error of the clocks (E0815) keeps all types and the clocks.
#[test]
fn a_clock_error_keeps_types_and_clocks() {
    onsa_diag::stack::run(|| {
        let body = "  let a = g * 2.0
  let b = x at param
  let c = x * a
  c + b
";
        let got = typed_of_an_error(body, "E0815");
        assert_eq!(got.len(), 3);
        assert_eq!(got[0], row("a", Some("F32"), Some("param")));
        assert_eq!(got[1], row("b", Some("F32"), None));
        assert_eq!(got[2], row("c", Some("F32"), Some("sample")));
    });
}

/// Contract 4: a flow whose body was not read has its header, `lets: []`, no `output` and no `body_span`.
#[test]
fn a_flow_with_a_syntax_error_has_its_header_only() {
    onsa_diag::stack::run(|| {
        let src = "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let a = x * g
  let = a
  a
}

flow h(x: F32 at sample) -> F32 at sample {
  let y = x * 2.0
  y
}
";
        let v = structure(&tree(&[("main.onsa", src)]), None, 1);
        assert_eq!(paths(&v), ["main.f", "main.h"]);
        let f = flow(&v, "main.f");
        assert_eq!(f["read"], false, "{f}");
        assert_eq!(f["lets"], json!([]), "{f}");
        assert!(f.get("output").is_none() && f.get("body_span").is_none(), "{f}");
        assert_eq!(f["name_span"], span(src, only(src, "f("), 1));
        assert_eq!(inputs(f), [("x", "F32", "sample"), ("g", "F32", "param")]);
        assert_eq!((&f["out"]["ty"], &f["out"]["clock"]), (&json!("F32"), &json!("sample")));
        let h = flow(&v, "main.h");
        assert_eq!(h["read"], true, "{h}");
        assert_eq!(typed(h), [row("y", Some("F32"), Some("sample"))]);
    });
}

/// Contract 2: nothing is kept from one request to the next.
#[test]
fn an_answer_with_flows_depends_on_its_request_alone() {
    onsa_diag::stack::run(|| {
        let with = request(&kit(), None, Some(json!(true)));
        let without = request(&kit(), None, None);
        let (first, plain) = (ask(&with).1, ask(&without).1);
        assert!(ask(&with).0["flows"].is_array(), "{first}");
        ask(&request(&split_errors(), None, Some(json!(true))));
        ask(&request(&kit(), Some("parts.onsa"), Some(json!(true))));
        assert_eq!(ask(&without).1, plain);
        assert_eq!(ask(&with).1, first);
    });
}

#[test]
fn all_bad_let_clocks_are_omitted() {
    onsa_diag::stack::run(|| {
        let body = "  let p = x at param\n  let q = x at init\n  p + q\n";
        assert_eq!(typed_of_an_error(body, "E0815"), [row("p", Some("F32"), None), row("q", Some("F32"), None)]);
    });
}

#[test]
fn unknown_check_field_lists_flows() {
    let (v, _) = ask(&json!({"cmd":"check", "files":{}, "flow":true}));
    assert_eq!(v["exit"], 2);
    let message = v["error"].as_str().unwrap();
    for field in ["files", "path", "flows"] {
        assert!(message.contains(field), "{message}");
    }
}

#[test]
fn bad_port_clock_keeps_the_declared_type() {
    onsa_diag::stack::run(|| {
        for bad in ["", " at smple"] {
            for input in [true, false] {
                let (x, out) = if input { (bad, " at sample") } else { (" at sample", bad) };
                let src = format!("flow f(x: F32{x}) -> F32{out} {{ x }}\n");
                let v = structure(&tree(&[("main.onsa", &src)]), None, 1);
                let f = flow(&v, "main.f");
                let port = if input { &f["inputs"][0] } else { &f["out"] };
                assert_eq!(port["ty"], "F32", "{v}");
                assert!(port.get("clock").is_none(), "{v}");
            }
        }
    });
}

#[test]
fn event_clock_errors_found_after_the_walk_only_affect_their_lets() {
    onsa_diag::stack::run(|| {
        let src = "flow f(m: F32 at event, x: F32 at sample) -> F32 at sample {
  let p = prev~(x + m)
  let y = x + x
  let q = prev~(m + x)
  p + q + y
}
";
        let v = structure(&tree(&[("main.onsa", src)]), None, 1);
        assert_eq!(v["diagnostics"][0]["code"], "E0815");
        assert_eq!(
            typed(flow(&v, "main.f")),
            [row("p", Some("F32"), None), row("y", Some("F32"), Some("sample")), row("q", Some("F32"), None)]
        );
    });
}

// M7-10 B5 (S-1532): the three points of the contract on the `flows` of `check`.

const B5_BACK: &str = "pub struct Two {
  l: F32,
  r: F32,
}

flow f(x: F32 at sample) -> F32 at sample {
  let a = prev~(^low)
  let b = prev~((^low))
  let c = prev~(((^low)))
  let d = prev~(^st.l)
  let e = prev~((^st).l)
  let g = prev~(((^st)).l)
  let low: F32 = x * 0.5
  let st: Two = Two { l: x, r: x }
  a + b + c + d + e + g
}
";

/// Point 1: the `span` of a read is the whole read, with the `^` of its base and the parentheses around
/// the base, any number of them.
#[test]
fn the_span_of_a_back_read_takes_the_caret_and_the_parentheses() {
    onsa_diag::stack::run(|| {
        let src = B5_BACK;
        let v = structure(&tree(&[("main.onsa", src)]), None, 0);
        let f = flow(&v, "main.f");
        for (name, read, fields, outer, text) in [
            ("a", "low", Value::Null, "prev~(^low)", "^low"),
            ("b", "low", Value::Null, "prev~((^low))", "(^low)"),
            ("c", "low", Value::Null, "prev~(((^low)))", "((^low))"),
            ("d", "st", json!(["l"]), "prev~(^st.l)", "^st.l"),
            ("e", "st", json!(["l"]), "prev~((^st).l)", "(^st).l"),
            ("g", "st", json!(["l"]), "prev~(((^st)).l)", "((^st)).l"),
        ] {
            let reads = &let_of(f, name)["value"][0]["args"][0]["reads"];
            assert_eq!(reads.as_array().map(Vec::len), Some(1), "{name}: {f}");
            let r = &reads[0];
            assert_eq!(
                (&r["name"], &r["fields"], &r["back"], &r["span"]),
                (&json!(read), &fields, &json!(true), &within(src, outer, text)),
                "{name}"
            );
        }
        for name in ["a", "d"] {
            assert_eq!(let_of(f, name)["value"][0]["args"][0]["reads"][0]["whole"], true, "{name}");
        }
    });
}

const B5_BASE: &str = "pub struct Inner {
  v: F32,
}

pub struct Two {
  l: F32,
  i: Inner,
}

rt fn half(v: F32) -> F32 {
  v * 0.5
}

flow f(x: F32 at sample, st: Two at param) -> F32 at sample {
  let low = x * 0.5
  let a = low
  let b = (low)
  let c = ((low))
  let d = (low) * x
  let e = (low + x)
  let g = half(low)
  let h = prev~(low)
  let i = st.l
  let j = (st).l
  let k = ((st)).l
  let m = st.i.v
  let n = ((st).i).v
  let o = (st.i).v
  ((a)) + b + c + d + e + g + h + i + j + k + m + n + o
}
";

/// Point 1: without `^`. A read of a name alone is not shrunk; parentheses around more than the base
/// (an expression, the arguments of a call) are no part of a read.
#[test]
fn the_span_of_a_read_takes_the_parentheses_around_its_base() {
    onsa_diag::stack::run(|| {
        let src = B5_BASE;
        let v = structure(&tree(&[("main.onsa", src)]), None, 0);
        let f = flow(&v, "main.f");
        for (name, index, read, fields, outer, text) in [
            ("a", 0, "low", Value::Null, "let a = low", "low"),
            ("b", 0, "low", Value::Null, "let b = (low)", "(low)"),
            ("c", 0, "low", Value::Null, "let c = ((low))", "((low))"),
            ("d", 0, "low", Value::Null, "let d = (low) * x", "(low)"),
            ("d", 1, "x", Value::Null, "(low) * x", "x"),
            ("e", 0, "low", Value::Null, "let e = (low + x)", "low"),
            ("e", 1, "x", Value::Null, "(low + x)", "x"),
            ("g", 0, "low", Value::Null, "half(low)", "low"),
            ("i", 0, "st", json!(["l"]), "let i = st.l", "st.l"),
            ("j", 0, "st", json!(["l"]), "let j = (st).l", "(st).l"),
            ("k", 0, "st", json!(["l"]), "let k = ((st)).l", "((st)).l"),
            ("m", 0, "st", json!(["i", "v"]), "let m = st.i.v", "st.i.v"),
            ("n", 0, "st", json!(["i", "v"]), "let n = ((st).i).v", "((st).i).v"),
            ("o", 0, "st", json!(["i", "v"]), "let o = (st.i).v", "(st.i).v"),
        ] {
            let r = &let_of(f, name)["value"][0]["reads"][index];
            assert_eq!(
                (&r["name"], &r["fields"], &r["back"], &r["span"]),
                (&json!(read), &fields, &Value::Null, &within(src, outer, text)),
                "{name} {index}"
            );
        }
        let h = &let_of(f, "h")["value"][0]["args"][0]["reads"][0];
        assert_eq!(h["span"], within(src, "prev~(low)", "low"), "{f}");
        let out = &f["output"][0]["reads"][0];
        assert_eq!((&out["name"], &out["span"]), (&json!("a"), &within(src, "((a)) + b", "((a))")), "{f}");
        for name in ["a", "i"] {
            assert_eq!(let_of(f, name)["value"][0]["reads"][0]["whole"], true, "{name}");
        }
    });
}

const B5_INNER: &str = "flow thru(x: F32 at sample) -> F32 at sample {
  x
}

flow f(x: F32 at sample, c: Bool at sample, xs: [F32; 4] at param, n: U32 at param) -> F32 at sample {
  let a = thru~((x))
  let b = thru~(x).when~((c))
  let d = prev~((a), (0.5))
  let e = (xs)[((n))]
  let g = par~ q in 0 ..< 2 { thru~(((x))) }
  let h = if (c) { ((a)) } else { (b) }
  thru~((h)) + a + b + d + e + g[0]
}
";

/// Point 1: the reads of arguments, of modifiers, of delays, of an index, in `par~`, in the branches of
/// `if` and in the output are as those of a `let`.
#[test]
fn the_span_of_a_read_in_arguments_takes_the_parentheses() {
    onsa_diag::stack::run(|| {
        let src = B5_INNER;
        let v = structure(&tree(&[("main.onsa", src)]), None, 0);
        let f = flow(&v, "main.f");
        let a = &let_of(f, "a")["value"][0]["args"][0]["reads"][0];
        assert_eq!(a["span"], within(src, "let a = thru~((x))", "(x)"), "{f}");
        let c = &let_of(f, "b")["value"][0]["modifiers"][0]["args"][0]["reads"][0];
        assert_eq!(c["span"], within(src, "when~((c))", "(c)"), "{f}");
        let d = &let_of(f, "d")["value"][0]["args"][0]["reads"][0];
        assert_eq!(d["span"], within(src, "prev~((a), (0.5))", "(a)"), "{f}");
        let e = &let_of(f, "e")["value"][0]["reads"];
        assert_eq!(
            (&e[0]["span"], &e[1]["span"]),
            (&within(src, "(xs)[((n))]", "(xs)"), &within(src, "(xs)[((n))]", "((n))")),
            "{f}"
        );
        let boxes = let_of(f, "g")["value"].as_array().unwrap();
        let call = boxes.iter().find(|b| b["kind"] == "flow").unwrap_or_else(|| panic!("no call: {f}"));
        assert_eq!(call["args"][0]["reads"][0]["span"], within(src, "thru~(((x)))", "((x))"), "{f}");
        let h = &let_of(f, "h")["value"][0]["reads"];
        assert_eq!(
            (&h[0]["span"], &h[1]["span"], &h[2]["span"]),
            (&within(src, "if (c)", "(c)"), &within(src, "{ ((a)) }", "((a))"), &within(src, "{ (b) }", "(b)")),
            "{f}"
        );
        let out = f["output"].as_array().unwrap();
        let call = out.iter().find(|b| b["kind"] == "flow").unwrap_or_else(|| panic!("no call: {f}"));
        assert_eq!(call["args"][0]["reads"][0]["span"], within(src, "thru~((h))", "(h)"), "{f}");
    });
}

const B5_LETS: &str = "pub struct Two: Default {
  r: F32,
  l: F32,
}

pub struct Deep {
  i: Two,
  n: F32,
  priv k: F32,
}

flow mk(x: F32 at sample) -> Two at sample {
  Two { r: x, l: x }
}

rt fn two(v: F32) -> Two {
  Two { r: v, l: v }
}

flow f(s: Two at param, w: Deep at param, x: F32 at sample, c: Bool at sample) -> F32 at sample {
  let same = s
  let lit = Two { r: x, l: x }
  let call = mk~(x)
  let func = two(x)
  let inner = w.i
  let all = w
  let late = prev~(call)
  let faster = s at sample
  let pick = if c { lit } else { func }
  let step = if~ c { mk~(x) } else { lit }
  let note: Two = lit
  same.r + lit.r + call.r + func.r + inner.r + all.n + late.r + faster.r + pick.r + step.r + note.r
}
";

/// Point 2: a `let` whose `ty` is a named struct that is not generic has its visible direct fields in the
/// order of the declaration, from every form of value; a struct in a field is not opened.
#[test]
fn the_lets_of_a_named_struct_have_its_fields() {
    onsa_diag::stack::run(|| {
        let v = structure(&tree(&[("main.onsa", B5_LETS)]), None, 0);
        let f = flow(&v, "main.f");
        let two = json!([["r", "F32"], ["l", "F32"]]);
        for name in ["same", "lit", "call", "func", "inner", "late", "faster", "pick", "step", "note"] {
            let l = let_of(f, name);
            assert_eq!((&l["ty"], &l["fields"]), (&json!("Two"), &two), "{name}");
        }
        let all = let_of(f, "all");
        assert_eq!(all["ty"], "Deep", "{all}");
        assert_eq!(all["fields"], json!([["i", "Two"], ["n", "F32"], ["k", "F32"]]), "{all}");
    });
}

const B5_NONE: &str = "use shapes.Pair
use shapes.Sealed
use std.midi
use std.text.FixedStr

pub struct Two {
  r: F32,
  l: F32,
}

rt fn seen(_: Sealed) -> F32 {
  0.0
}

rt fn heard(_: midi.Message) -> F32 {
  0.0
}

rt fn read(_: FixedStr[4]) -> F32 {
  0.0
}

flow f(s: Two at param, p: Pair[F32] at param, z: Sealed at param, m: midi.Message at event, t: FixedStr[4] at param, x: F32 at sample) -> F32 at sample {
  let control = s
  let num = s.r
  let flag = x > 0.0
  let arr = [s, s]
  let tup = (s, x)
  let opt = Some(s)
  let many = par i in 0 ..< 2 { s }
  let gen = p
  let made = Pair { a: s, b: s }
  let sealed = z
  let held = m at sample
  let text = t
  let rest = match opt {
    Some(v) => v.r,
    None => 0.0,
  }
  if flag {
    control.r + num + arr[0].r + tup.1 + rest + many[0].r + gen.a + made.a.r
  } else {
    seen(sealed) + heard(held) + read(text)
  }
}
";

const B5_SHAPES: &str = "pub struct Pair[T] {
  a: T,
  b: T,
}

pub struct Sealed {
  priv a: F32,
}
";

/// Point 2: no `fields` for a `ty` that is no struct, for a generic struct, and for a struct with no
/// field visible from the flow, one of std too.
#[test]
fn a_let_that_is_no_struct_with_visible_fields_has_none() {
    onsa_diag::stack::run(|| {
        let v = structure(&tree(&[("main.onsa", B5_NONE), ("shapes.onsa", B5_SHAPES)]), None, 0);
        let f = flow(&v, "main.f");
        let control = let_of(f, "control");
        assert_eq!(control["fields"], json!([["r", "F32"], ["l", "F32"]]), "{control}");
        for (name, ty) in [
            ("num", "F32"),
            ("flag", "Bool"),
            ("arr", "[Two; 2]"),
            ("tup", "(Two, F32)"),
            ("opt", "Option[Two]"),
            ("many", "[Two; 2]"),
            ("gen", "shapes.Pair[F32]"),
            ("made", "shapes.Pair[Two]"),
            ("sealed", "shapes.Sealed"),
            ("held", "std.midi.Message"),
            ("text", "std.text.FixedStr[4]"),
            ("rest", "F32"),
        ] {
            let l = let_of(f, name);
            assert_eq!(l["ty"], ty, "{name}");
            assert!(l.get("fields").is_none(), "{name}: {l}");
        }
    });
}

const B5_ERR: &str = "pub struct Two {
  r: F32,
  l: F32,
}

flow f(s: Two at param, x: F32 at sample) -> F32 at sample {
  let a = s
  let bad = x * true
  let d: Two = s
  let e = d
  a.r + d.r + e.r + bad
}
";

/// Point 2: with a type error a `let` has `fields` when it keeps its `ty`, and none without.
#[test]
fn a_let_has_fields_only_with_a_type() {
    onsa_diag::stack::run(|| {
        let v = structure(&tree(&[("main.onsa", B5_ERR)]), None, 1);
        assert_eq!(v["diagnostics"][0]["code"], "E0401", "{v}");
        let f = flow(&v, "main.f");
        let two = json!([["r", "F32"], ["l", "F32"]]);
        for name in ["a", "d"] {
            let l = let_of(f, name);
            assert_eq!((&l["ty"], &l["fields"]), (&json!("Two"), &two), "{name}");
        }
        for name in ["bad", "e"] {
            let l = let_of(f, name);
            assert!(l.get("ty").is_none() && l.get("fields").is_none(), "{name}: {l}");
        }
    });
}

const B5_DESTR: &str = "pub struct Two {
  r: F32,
  l: F32,
}

flow f(s: Two at param, x: F32 at sample) -> F32 at sample {
  let plain = s
  let Two { r: a, l: b } = s
  let Two { r: c, l: d }: Two = s
  let (e, g) = (s, x)
  let (h, i): (Two, F32) = (s, x)
  plain.r + a + b + c + d + e.r + g + h.r + i
}
";

/// Point 2: a `let` that takes a value apart has `fields` only with a `ty` that is a struct.
#[test]
fn a_destructuring_let_has_fields_only_with_a_struct_type() {
    onsa_diag::stack::run(|| {
        let v = structure(&tree(&[("main.onsa", B5_DESTR)]), None, 0);
        let f = flow(&v, "main.f");
        let two = json!([["r", "F32"], ["l", "F32"]]);
        assert_eq!(let_of(f, "plain")["fields"], two, "{f}");
        let lets = f["lets"].as_array().unwrap();
        assert_eq!(lets.len(), 5, "{f}");
        for l in &lets[1..] {
            let want = (l["ty"] == "Two").then_some(&two);
            assert_eq!(l.get("fields"), want, "{l}");
        }
    });
}

const B5_LEAF: &str = "pub struct Leaf {
  v: F32,
}
";

const B5_AB: &str = "use d.Leaf
use std.midi

pub struct Inner {
  v: F32,
}

pub struct Pair[T] {
  a: T,
  b: T,
}

pub struct Outer {
  n: F32,
  i: Inner,
  arr: [Inner; 2],
  opt: Option[Inner],
  tup: (Inner, F32),
  pr: Pair[Inner],
  leaf: Leaf,
  msg: midi.Message,
  priv hid: Inner,
}

pub flow near(o: Outer at event) -> Outer at event {
  let same = o
  Some(same)
}

pub flow again(o: Outer at event) -> Outer at event {
  Some(near~(o))
}
";

const B5_MID: &str = "use a.b.Outer

pub flow mid(o: Outer at event) -> Outer at event {
  Some(o)
}
";

const B5_FAR: &str = "use a.b
use a.b.Outer
use c

flow far(o: Outer at event) -> Outer at event {
  let same = o
  let near = b.near~(same)
  let mid = c.mid~(near)
  Some(b.near~(mid))
}
";

/// Point 3: the types in `fields` are written from the module of the flow, not from that of the struct:
/// inputs, output and `let`s.
#[test]
fn the_fields_of_a_struct_of_another_module_are_written_from_the_flow() {
    onsa_diag::stack::run(|| {
        let files = tree(&[("main.onsa", B5_FAR), ("a/b.onsa", B5_AB), ("c.onsa", B5_MID), ("d.onsa", B5_LEAF)]);
        let v = structure(&files, None, 0);
        let outside = json!([
            ["n", "F32"],
            ["i", "a.b.Inner"],
            ["arr", "[a.b.Inner; 2]"],
            ["opt", "Option[a.b.Inner]"],
            ["tup", "(a.b.Inner, F32)"],
            ["pr", "a.b.Pair[a.b.Inner]"],
            ["leaf", "d.Leaf"],
            ["msg", "std.midi.Message"]
        ]);
        let inside = json!([
            ["n", "F32"],
            ["i", "Inner"],
            ["arr", "[Inner; 2]"],
            ["opt", "Option[Inner]"],
            ["tup", "(Inner, F32)"],
            ["pr", "Pair[Inner]"],
            ["leaf", "d.Leaf"],
            ["msg", "std.midi.Message"],
            ["hid", "Inner"]
        ]);
        for (path, ty, fields, lets) in [
            ("main.far", "a.b.Outer", &outside, &["same", "near", "mid"][..]),
            ("c.mid", "a.b.Outer", &outside, &[][..]),
            ("a.b.near", "Outer", &inside, &["same"][..]),
        ] {
            let f = flow(&v, path);
            for port in [&f["inputs"][0], &f["out"]] {
                assert_eq!((&port["ty"], &port["fields"]), (&json!(ty), fields), "{path}: {port}");
            }
            for name in lets {
                let l = let_of(f, name);
                assert_eq!((&l["ty"], &l["fields"]), (&json!(ty), fields), "{path} {name}");
            }
        }
    });
}

/// Point 3: the `fields` of the output of a callee are written from the module of the caller.
#[test]
fn the_fields_of_a_call_are_written_from_the_caller() {
    onsa_diag::stack::run(|| {
        let files = tree(&[("main.onsa", B5_FAR), ("a/b.onsa", B5_AB), ("c.onsa", B5_MID), ("d.onsa", B5_LEAF)]);
        let v = structure(&files, None, 0);
        let far = flow(&v, "main.far");
        let out = far["output"].as_array().unwrap();
        let last = out.iter().find(|b| b["kind"] == "flow").unwrap_or_else(|| panic!("no call: {far}"));
        let again = flow(&v, "a.b.again");
        let own = again["output"].as_array().unwrap();
        let own = own.iter().find(|b| b["kind"] == "flow").unwrap_or_else(|| panic!("no call: {again}"));
        let outside = [&let_of(far, "near")["value"][0], &let_of(far, "mid")["value"][0], last];
        for (boxes, inner, leaf) in [(&outside[..], "a.b.Inner", "d.Leaf"), (&[own][..], "Inner", "d.Leaf")] {
            for b in boxes {
                let fields = b["out"]["fields"].as_array().unwrap_or_else(|| panic!("no fields: {b}"));
                assert_eq!(fields[1], json!(["i", inner]), "{b}");
                assert_eq!(fields[6], json!(["leaf", leaf]), "{b}");
                assert_eq!(fields.len(), if inner == "Inner" { 9 } else { 8 }, "{b}");
            }
        }
    });
}
