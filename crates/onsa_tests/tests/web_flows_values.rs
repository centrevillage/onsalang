//! M7-09 U2b (S-1530): the lists of boxes in `value` of a `let` and in `output` of a flow of the
//! `flows` of `check` of `onsa_web`. A list is flat: the whole expression first, then the calls of flows
//! and the delays inside it from the outside in, those of the same depth in the order of the text. The
//! reads of a box are not repeated in the box around it. Places are those of §18.1.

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

/// The flows that the fixtures call.
const PARTS: &str = "flow thru(x: F32 at sample) -> F32 at sample {
  x
}

flow inner(m: F32 at sample, k: F32 at param) -> F32 at sample {
  m * k
}

flow fa(x: F32 at sample) -> F32 at sample {
  x
}

flow fb(x: F32 at sample) -> F32 at sample {
  x
}

flow fc(x: F32 at sample) -> F32 at sample {
  x
}

flow fd(x: F32 at sample) -> F32 at sample {
  x
}
";

/// The flow `main.f` of a package of `main.onsa` = the flows of `PARTS` and then `src`.
fn main_f(src: &str, exit: i64) -> Value {
    let text = format!("{PARTS}\n{src}");
    let v = structure(&tree(&[("main.onsa", &text)]), None, exit);
    f_of(&v)
}

fn f_of(v: &Value) -> Value {
    let all = v["flows"].as_array().unwrap();
    all.iter().find(|f| f["path"] == "main.f").unwrap_or_else(|| panic!("no flow main.f in {v}")).clone()
}

/// `main.f` of a package without errors, and its source.
fn clean(src: &str) -> (Value, String) {
    (main_f(src, 0), format!("{PARTS}\n{src}"))
}

fn value<'a>(flow: &'a Value, name: &str) -> &'a [Value] {
    let lets = flow["lets"].as_array().unwrap_or_else(|| panic!("no lets: {flow}"));
    let l = lets.iter().find(|l| l["names"] == json!([name])).unwrap_or_else(|| panic!("no let {name}: {flow}"));
    l["value"].as_array().unwrap_or_else(|| panic!("no value: {l}"))
}

fn output(flow: &Value) -> &[Value] {
    flow["output"].as_array().unwrap_or_else(|| panic!("no output: {flow}"))
}

/// `kind name` of each box; an `expr` box by its kind alone.
fn kinds(boxes: &[Value]) -> Vec<String> {
    boxes
        .iter()
        .map(|b| match b["kind"].as_str().unwrap() {
            "expr" => "expr".to_string(),
            k => format!("{k} {}", b["name"].as_str().unwrap()),
        })
        .collect()
}

/// `name[.field]*[ back][ whole]` of each read of a box or an argument. `back` and `whole` are `true` or
/// left out.
fn reads(v: &Value) -> Vec<String> {
    let Some(all) = v.get("reads") else { return vec![] };
    all.as_array()
        .unwrap()
        .iter()
        .map(|r| {
            let mut s = r["name"].as_str().unwrap().to_string();
            for field in r.get("fields").and_then(Value::as_array).into_iter().flatten() {
                s.push('.');
                s.push_str(field.as_str().unwrap());
            }
            for flag in ["back", "whole"] {
                if let Some(set) = r.get(flag) {
                    assert_eq!(set, true, "a false `{flag}` is left out: {r}");
                    s.push(' ');
                    s.push_str(flag);
                }
            }
            s
        })
        .collect()
}

fn args(b: &Value) -> &[Value] {
    b["args"].as_array().map(Vec::as_slice).unwrap_or_else(|| panic!("no args: {b}"))
}

/// The reads of each argument of a box.
fn arg_reads(b: &Value) -> Vec<Vec<String>> {
    args(b).iter().map(reads).collect()
}

fn strs(all: &[&[&str]]) -> Vec<Vec<String>> {
    all.iter().map(|a| a.iter().map(|s| s.to_string()).collect()).collect()
}

fn port(name: &str, clock: &str) -> Value {
    json!({"name": name, "ty": "F32", "clock": clock})
}

/// The example of the contract: a call inside an expression.
#[test]
fn a_call_inside_an_expression_is_a_box_of_its_own() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let y = 0.3 * x + inner~(x, g)
  y
}
",
        );
        let v = value(&f, "y");
        assert_eq!(kinds(v), ["expr", "flow inner"]);
        assert_eq!(v[0]["span"], at(&src, "0.3 * x + inner~(x, g)"));
        assert_eq!(reads(&v[0]), ["x"]);
        assert_eq!(v[0]["reads"][0]["span"], within(&src, "0.3 * x", "x"));
        let call = &v[1];
        assert_eq!(call["span"], at(&src, "inner~(x, g)"));
        assert_eq!(call["flow"], "main.inner");
        assert_eq!(call["out"], json!({"ty": "F32", "clock": "sample"}));
        assert!(reads(call).is_empty() && call.get("modifiers").is_none(), "{call}");
        assert_eq!(arg_reads(call), strs(&[&["x whole"], &["g whole"]]));
        assert_eq!(args(call)[0]["span"], within(&src, "inner~(x, g)", "x"));
        assert_eq!(args(call)[1]["span"], within(&src, "inner~(x, g)", "g"));
        assert_eq!(args(call)[0]["port"], port("m", "sample"));
        assert_eq!(args(call)[1]["port"], port("k", "param"));
    });
}

/// A value that is one call is that box once; an output that is a name is an `expr` box.
#[test]
fn a_whole_call_is_one_box() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let y = inner~(x, g)
  y
}
",
        );
        let v = value(&f, "y");
        assert_eq!(kinds(v), ["flow inner"]);
        assert_eq!(v[0]["span"], at(&src, "inner~(x, g)"));
        let out = output(&f);
        assert_eq!(kinds(out), ["expr"]);
        assert_eq!(out[0]["span"], within(&src, "  y\n", "y"));
        assert_eq!(reads(&out[0]), ["y whole"]);
        assert_eq!(out[0]["reads"][0]["span"], within(&src, "  y\n", "y"));
        let (f, _) = clean(
            "flow none() -> F32 at sample {
  1.0
}

flow f() -> F32 at sample {
  let y = none~()
  y
}
",
        );
        let v = value(&f, "y");
        assert_eq!(kinds(v), ["flow none"]);
        assert!(v[0].get("args").is_none() && v[0].get("reads").is_none(), "{}", v[0]);
    });
}

/// From the outside in, the same depth in the order of the text; no reads of an inner box in the outer.
#[test]
fn nested_calls_come_by_depth_then_by_text() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "flow f(x: F32 at sample) -> F32 at sample {
  let y = fa~(fb~(fc~(x))) + fd~(x)
  y
}
",
        );
        let v = value(&f, "y");
        assert_eq!(kinds(v), ["expr", "flow fa", "flow fd", "flow fb", "flow fc"]);
        assert!(v[0].get("reads").is_none(), "{}", v[0]);
        assert_eq!(v[1]["span"], at(&src, "fa~(fb~(fc~(x)))"));
        assert_eq!(v[2]["span"], at(&src, "fd~(x)"));
        assert_eq!(v[3]["span"], at(&src, "fb~(fc~(x))"));
        assert_eq!(v[4]["span"], at(&src, "fc~(x)"));
        assert_eq!(arg_reads(&v[1]), strs(&[&[]]));
        assert_eq!(arg_reads(&v[2]), strs(&[&["x whole"]]));
        assert_eq!(arg_reads(&v[3]), strs(&[&[]]));
        assert_eq!(arg_reads(&v[4]), strs(&[&["x whole"]]));
        let (f, _) = clean(
            "flow f(x: F32 at sample) -> F32 at sample {
  let z = x * fa~(x) + fb~(x)
  z
}
",
        );
        assert_eq!(kinds(value(&f, "z")), ["expr", "flow fa", "flow fb"]);
    });
}

/// A call that is the whole value comes first and once, and an expression in its argument is not a box.
#[test]
fn an_argument_expression_belongs_to_its_call() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "flow f(x: F32 at sample, g: F32 at sample) -> F32 at sample {
  let y = fa~(x * 2.0 + fd~(g))
  y
}
",
        );
        let v = value(&f, "y");
        assert_eq!(kinds(v), ["flow fa", "flow fd"]);
        assert_eq!(args(&v[0])[0]["span"], at(&src, "x * 2.0 + fd~(g)"));
        assert_eq!(arg_reads(&v[0]), strs(&[&["x"]]));
        assert_eq!(arg_reads(&v[1]), strs(&[&["g whole"]]));
    });
}

/// The delays: `back` in the stored argument alone, no `flow` and no `port`.
#[test]
fn the_delays_and_their_back_reads() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "flow f(x: F32 at sample, s: F32 at init, d: F32 at sample) -> F32 at sample {
  let y = 0.5 * prev~(^y, s) + x
  let a = delay~(x, 4)
  let b = vdelay~(x, d, 8, s)
  a + b + y
}
",
        );
        let y = value(&f, "y");
        assert_eq!(kinds(y), ["expr", "delay prev"]);
        assert_eq!(reads(&y[0]), ["x"]);
        assert_eq!(y[1]["span"], at(&src, "prev~(^y, s)"));
        assert_eq!(arg_reads(&y[1]), strs(&[&["y back whole"], &["s whole"]]));
        assert_eq!(args(&y[1])[0]["span"], at(&src, "^y"));
        assert_eq!(args(&y[1])[0]["reads"][0]["span"], at(&src, "^y"));
        let a = value(&f, "a");
        assert_eq!(kinds(a), ["delay delay"]);
        assert_eq!(arg_reads(&a[0]), strs(&[&["x back whole"], &[]]));
        let b = value(&f, "b");
        assert_eq!(kinds(b), ["delay vdelay"]);
        assert_eq!(arg_reads(&b[0]), strs(&[&["x back whole"], &["d whole"], &[], &["s whole"]]));
        for d in [&y[1], &a[0], &b[0]] {
            assert!(d.get("flow").is_none() && d.get("out").is_none(), "{d}");
            assert!(args(d).iter().all(|a| a.get("port").is_none()), "{d}");
        }
    });
}

/// Delays in delays and calls: every delay and call is a box, with the reads of its own arguments.
#[test]
fn delays_and_calls_inside_each_other() {
    onsa_diag::stack::run(|| {
        let (f, _) = clean(
            "flow f(x: F32 at sample, g: F32 at sample) -> F32 at sample {
  let a = prev~(prev~(x) + g * 2.0)
  let b = thru~(prev~(x))
  let c = prev~(thru~(x))
  a + b + c
}
",
        );
        let a = value(&f, "a");
        assert_eq!(kinds(a), ["delay prev", "delay prev"]);
        assert_eq!(arg_reads(&a[0]), strs(&[&["g back"]]));
        assert_eq!(arg_reads(&a[1]), strs(&[&["x back whole"]]));
        let b = value(&f, "b");
        assert_eq!(kinds(b), ["flow thru", "delay prev"]);
        assert_eq!(arg_reads(&b[0]), strs(&[&[]]));
        assert_eq!(arg_reads(&b[1]), strs(&[&["x back whole"]]));
        let c = value(&f, "c");
        assert_eq!(kinds(c), ["delay prev", "flow thru"]);
        assert_eq!(arg_reads(&c[0]), strs(&[&[]]));
        // The inner box reads at its own time.
        assert_eq!(arg_reads(&c[1]), strs(&[&["x whole"]]));
    });
}

/// Reads of inputs and `let`s alone, in the order of the text and with repetitions; a call of a function
/// is no box.
#[test]
fn the_reads_of_an_expression() {
    onsa_diag::stack::run(|| {
        let (f, _) = clean(
            "const K: F32 = 2.0

rt fn twice(v: F32) -> F32 {
  v * K
}

flow f(x: F32 at sample, g: F32 at sample) -> F32 at sample {
  let a = x + K * x + twice(g) + x
  let b = twice(x)
  let c = a
  let d = twice(inner~(x, K)) * F32.from(sample_tick())
  b + c + d
}
",
        );
        let a = value(&f, "a");
        assert_eq!(kinds(a), ["expr"]);
        assert_eq!(reads(&a[0]), ["x", "x", "g", "x"]);
        let b = value(&f, "b");
        assert_eq!(kinds(b), ["expr"]);
        assert_eq!(reads(&b[0]), ["x"]);
        assert_eq!(reads(&value(&f, "c")[0]), ["a whole"]);
        let d = value(&f, "d");
        assert_eq!(kinds(d), ["expr", "flow inner"]);
        assert!(reads(&d[0]).is_empty(), "{}", d[0]);
        assert_eq!(arg_reads(&d[1]), strs(&[&["x whole"], &[]]));
        assert_eq!(reads(&output(&f)[0]), ["b", "c", "d"]);
    });
}

/// The fields of a read; a method is no field.
#[test]
fn the_fields_of_a_read() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "pub struct In {
  v: F32,
}

pub struct Two {
  l: F32,
  i: In,
}

impl Two {
  rt fn sum(self) -> F32 {
    self.l + self.i.v
  }
}

flow f(x: F32 at sample, s: Two at param) -> F32 at sample {
  let t = Two { l: x, i: In { v: x } }
  let a = t.l + t.i.v + s.l
  let b = t.i.v
  let c = t.sum()
  let d = thru~(t.l)
  a + b + c + d
}
",
        );
        assert_eq!(reads(&value(&f, "t")[0]), ["x", "x"]);
        assert_eq!(reads(&value(&f, "a")[0]), ["t.l", "t.i.v", "s.l"]);
        assert_eq!(reads(&value(&f, "b")[0]), ["t.i.v whole"]);
        assert_eq!(reads(&value(&f, "c")[0]), ["t"]);
        assert_eq!(arg_reads(&value(&f, "d")[0]), strs(&[&["t.l whole"]]));
        let spans: Vec<&Value> = value(&f, "a")[0]["reads"].as_array().unwrap().iter().map(|r| &r["span"]).collect();
        let want = [within(&src, "t.l + t.i.v", "t.l"), within(&src, "t.l + t.i.v", "t.i.v"), at(&src, "s.l")];
        assert_eq!(spans, want.iter().collect::<Vec<_>>());
    });
}

/// An index of a tuple is a field of the read; an index of an array is two reads, none of them whole.
#[test]
fn the_reads_of_indices() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "flow f(x: F32 at sample, i: U32 at sample) -> F32 at sample {
  let xs = [x, x * 2.0]
  let t = (x, x)
  let a = xs[i]
  let b = t.0
  let c = prev~(t.1)
  let d = prev~(a)
  b + c + d
}
",
        );
        let a = &value(&f, "a")[0];
        assert_eq!(reads(a), ["xs", "i"]);
        assert_eq!(a["reads"][0]["span"], within(&src, "xs[i]", "xs"));
        assert_eq!(a["reads"][1]["span"], within(&src, "xs[i]", "i"));
        let b = &value(&f, "b")[0];
        assert_eq!(reads(b), ["t.0 whole"]);
        assert_eq!(b["reads"][0]["fields"], json!(["0"]));
        assert_eq!(b["reads"][0]["span"], at(&src, "t.0"));
        assert_eq!(arg_reads(&value(&f, "c")[0]), strs(&[&["t.1 back whole"]]));
        assert_eq!(arg_reads(&value(&f, "d")[0]), strs(&[&["a back whole"]]));
    });
}

/// `par~`, `par`, `if~` and `match~` are `expr`; the calls inside are boxes; the index of `par~` and the
/// binding of an arm are no inputs and no `let`s.
#[test]
fn replication_and_choice_are_expressions() {
    onsa_diag::stack::run(|| {
        let (f, _) = clean(
            "flow f(x: F32 at sample, c: Bool at sample, g: F32 at param) -> F32 at sample {
  let p = par~ i in 0 ..< 4 { inner~(x * F32.from(i), g) }
  let q = par i in 0 ..< 4 { x * F32.from(i) }
  let r = if~ c { thru~(x) } else { x }
  let m = if c { Some(x) } else { None }
  let s = match~ m { Some(v) => thru~(v), None => 0.0 }
  p[0] + q[0] + r + s
}
",
        );
        let p = value(&f, "p");
        assert_eq!(kinds(p), ["expr", "flow inner"]);
        assert!(reads(&p[0]).is_empty(), "{}", p[0]);
        assert_eq!(arg_reads(&p[1]), strs(&[&["x"], &["g whole"]]));
        let q = value(&f, "q");
        assert_eq!(kinds(q), ["expr"]);
        assert_eq!(reads(&q[0]), ["x"]);
        let r = value(&f, "r");
        assert_eq!(kinds(r), ["expr", "flow thru"]);
        assert_eq!(reads(&r[0]), ["c", "x"]);
        assert_eq!(arg_reads(&r[1]), strs(&[&["x whole"]]));
        let s = value(&f, "s");
        assert_eq!(kinds(s), ["expr", "flow thru"]);
        assert_eq!(reads(&s[0]), ["m"]);
        assert_eq!(arg_reads(&s[1]), strs(&[&[]]));
    });
}

/// Calls among the elements of a tuple or an array come in the order of the text.
#[test]
fn calls_in_elements_come_in_the_order_of_the_text() {
    onsa_diag::stack::run(|| {
        let (f, _) = clean(
            "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let a = [fb~(x), fa~(x), inner~(x, g)]
  let (p, q) = (fd~(x), fc~(x))
  a[0] + p + q
}
",
        );
        assert_eq!(kinds(value(&f, "a")), ["expr", "flow fb", "flow fa", "flow inner"]);
        let both = f["lets"][1]["value"].as_array().unwrap();
        assert_eq!(kinds(both), ["expr", "flow fd", "flow fc"]);
    });
}

/// The modifiers from the receiver on, with their arguments and reads and without `port`; none is left
/// out.
#[test]
fn the_modifiers_of_a_call_and_of_a_delay() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "flow f(x: F32 at sample, c: Bool at sample, r: Bool at sample, g: F32 at param) -> F32 at sample {
  let a = fa~(x).when~(c).reset_if~(r)
  let b = fb~(x).down~(2).up~(2)
  let d = prev~(x).when~(c)
  let e = fc~(x).when~(prev~(r))
  let h = fd~(g).down~(2)
  a + b + d + e + (h at sample)
}
",
        );
        let names = |b: &Value| -> Vec<String> {
            let all = b["modifiers"].as_array().unwrap_or_else(|| panic!("no modifiers: {b}"));
            all.iter().map(|m| m["name"].as_str().unwrap().to_string()).collect()
        };
        let a = value(&f, "a");
        assert_eq!(kinds(a), ["flow fa"]);
        assert_eq!(a[0]["span"], at(&src, "fa~(x).when~(c).reset_if~(r)"));
        assert_eq!(names(&a[0]), ["when", "reset_if"]);
        assert_eq!(arg_reads(&a[0]), strs(&[&["x whole"]]));
        assert_eq!(arg_reads(&a[0]["modifiers"][0]), strs(&[&["c whole"]]));
        assert_eq!(arg_reads(&a[0]["modifiers"][1]), strs(&[&["r whole"]]));
        assert_eq!(args(&a[0]["modifiers"][0])[0]["span"], within(&src, "when~(c).reset", "c"));
        assert!(args(&a[0]["modifiers"][0])[0].get("port").is_none(), "{}", a[0]);
        assert_eq!(a[0]["modifiers"][0]["span"], within(&src, "when~(c).reset", "when"));
        assert_eq!(a[0]["modifiers"][1]["span"], at(&src, "reset_if"));
        let b = value(&f, "b");
        assert_eq!(kinds(b), ["flow fb"]);
        assert_eq!(names(&b[0]), ["down", "up"]);
        for (m, outer) in [(0, "down~(2).up"), (1, "up~(2)")] {
            let arg = &args(&b[0]["modifiers"][m])[0];
            assert_eq!(arg["span"], within(&src, outer, "2"));
            assert!(arg.get("reads").is_none() && arg.get("port").is_none(), "{arg}");
        }
        assert_eq!(b[0]["modifiers"][0]["span"], within(&src, "down~(2).up", "down"));
        // `out` is that of the declaration of the callee.
        let h = value(&f, "h");
        assert_eq!(kinds(h), ["flow fd"]);
        assert_eq!(h[0]["out"], json!({"ty": "F32", "clock": "sample"}));
        assert!(f["lets"][4]["clock"].as_str().is_some_and(|c| c.contains("sample / 2")), "{f}");
        assert_eq!(a[0]["out"], json!({"ty": "F32", "clock": "sample"}));
        let d = value(&f, "d");
        assert_eq!(kinds(d), ["delay prev"]);
        assert_eq!(names(&d[0]), ["when"]);
        assert!(d[0].get("out").is_none(), "{}", d[0]);
        assert_eq!(arg_reads(&d[0]), strs(&[&["x back whole"]]));
        let e = value(&f, "e");
        assert_eq!(kinds(e), ["flow fc", "delay prev"]);
        assert_eq!(arg_reads(&e[0]["modifiers"][0]), strs(&[&[]]));
        assert_eq!(arg_reads(&e[1]), strs(&[&["r back whole"]]));
    });
}

/// `name` is the path as written, `flow` the path of the callee.
#[test]
fn a_callee_of_another_module() {
    onsa_diag::stack::run(|| {
        let parts = "pub flow gain(x: F32 at sample) -> F32 at sample {\n  x\n}\n";
        for (head, written) in [("use parts.gain", "gain"), ("use parts", "parts.gain")] {
            let main =
                format!("{head}\n\nflow f(x: F32 at sample) -> F32 at sample {{\n  let y = {written}~(x)\n  y\n}}\n");
            let v = structure(&tree(&[("main.onsa", &main), ("parts.onsa", parts)]), None, 0);
            let f = f_of(&v);
            let y = value(&f, "y");
            assert_eq!(kinds(y), [format!("flow {written}")]);
            assert_eq!(y[0]["flow"], "parts.gain");
            assert_eq!(args(&y[0])[0]["port"], port("x", "sample"));
        }
    });
}

/// An argument past the inputs of the callee has no `port`.
#[test]
fn an_extra_argument_has_no_port() {
    onsa_diag::stack::run(|| {
        let f = main_f(
            "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let y = inner~(x, g, x)
  y
}
",
            1,
        );
        let y = value(&f, "y");
        assert_eq!(kinds(y), ["flow inner"]);
        assert_eq!(y[0]["flow"], "main.inner");
        assert_eq!(arg_reads(&y[0]), strs(&[&["x whole"], &["g whole"], &["x whole"]]));
        assert_eq!(args(&y[0])[0]["port"], port("m", "sample"));
        assert_eq!(args(&y[0])[1]["port"], port("k", "param"));
        assert!(args(&y[0])[2].get("port").is_none(), "{}", y[0]);
    });
}

/// A callee that is not found has no `flow`, no `out` and no `port`.
#[test]
fn an_unknown_callee_has_no_flow() {
    onsa_diag::stack::run(|| {
        let f = main_f(
            "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let y = x * 0.5 + nope~(x, g)
  y
}
",
            1,
        );
        let y = value(&f, "y");
        assert_eq!(kinds(y), ["expr", "flow nope"]);
        assert_eq!(reads(&y[0]), ["x"]);
        assert!(y[1].get("flow").is_none() && y[1].get("out").is_none(), "{}", y[1]);
        assert_eq!(arg_reads(&y[1]), strs(&[&["x whole"], &["g whole"]]));
        assert!(args(&y[1]).iter().all(|a| a.get("port").is_none()), "{}", y[1]);
    });
}

/// A call with `~` of what is no flow is a `flow` box without `flow`; a call of a flow without `~`
/// (E0811) is part of the expression.
#[test]
fn the_tilde_makes_the_box() {
    onsa_diag::stack::run(|| {
        let f = main_f(
            "rt fn twice(v: F32) -> F32 {
  v * 2.0
}

flow f(x: F32 at sample) -> F32 at sample {
  let y = x * 0.5 + twice~(x)
  y
}
",
            1,
        );
        let y = value(&f, "y");
        assert_eq!(kinds(y), ["expr", "flow twice"]);
        assert!(y[1].get("flow").is_none() && y[1].get("out").is_none(), "{}", y[1]);
        assert_eq!(arg_reads(&y[1]), strs(&[&["x whole"]]));
        assert!(args(&y[1])[0].get("port").is_none(), "{}", y[1]);
        for (value_text, want, top) in
            [("inner(x, g)", &["expr"][..], "x g"), ("0.5 * fa(x) + fb~(g)", &["expr", "flow fb"][..], "x")]
        {
            let f = main_f(
                &format!(
                    "flow f(x: F32 at sample, g: F32 at sample) -> F32 at sample {{
  let y = {value_text}
  y + g
}}
"
                ),
                1,
            );
            let y = value(&f, "y");
            assert_eq!(kinds(y), want, "{value_text}");
            assert_eq!(reads(&y[0]).join(" "), top, "{value_text}");
        }
    });
}

/// The output is a list of boxes as a value is.
#[test]
fn the_boxes_of_the_output() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let y = x
  inner~(y, g) * 2.0 + y
}
",
        );
        let out = output(&f);
        assert_eq!(kinds(out), ["expr", "flow inner"]);
        assert_eq!(out[0]["span"], at(&src, "inner~(y, g) * 2.0 + y"));
        assert_eq!(reads(&out[0]), ["y"]);
        assert_eq!(arg_reads(&out[1]), strs(&[&["y whole"], &["g whole"]]));
        let (f, _) = clean(
            "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  inner~(x, g)
}
",
        );
        assert_eq!(kinds(output(&f)), ["flow inner"]);
        assert_eq!(output(&f)[0]["out"], json!({"ty": "F32", "clock": "sample"}));
        assert_eq!(f["lets"], json!([]));
    });
}

/// Errors of names, types, order and arity leave the boxes and the reads of every `let`.
#[test]
fn errors_leave_boxes_and_reads() {
    onsa_diag::stack::run(|| {
        let cases = [
            ("x * true", "expr", "x"),
            ("x + nope", "expr", "x"),
            ("b * 2.0", "expr", "b"),
            ("inner~(x)", "flow inner", ""),
        ];
        for (body, want, top) in cases {
            let f = main_f(
                &format!(
                    "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {{
  let a = 0.5 * x + inner~(prev~(x), g)
  let b = {body}
  a + b
}}
"
                ),
                1,
            );
            let a = value(&f, "a");
            assert_eq!(kinds(a), ["expr", "flow inner", "delay prev"], "{body}");
            assert_eq!(reads(&a[0]), ["x"], "{body}");
            assert_eq!(arg_reads(&a[1]), strs(&[&[], &["g whole"]]), "{body}");
            assert_eq!(arg_reads(&a[2]), strs(&[&["x back whole"]]), "{body}");
            let b = value(&f, "b");
            assert_eq!(kinds(b), [want], "{body}");
            assert_eq!(reads(&b[0]).join(" "), top, "{body}");
            if body == "inner~(x)" {
                assert_eq!(arg_reads(&b[0]), strs(&[&["x whole"]]));
            }
            assert_eq!(reads(&output(&f)[0]), ["a", "b"], "{body}");
        }
    });
}

/// The places of the boxes and of the reads count scalar values; grouping parentheses are included.
#[test]
fn places_of_boxes_count_scalar_values_and_take_parentheses() {
    onsa_diag::stack::run(|| {
        let (f, src) = clean(
            "flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let a = if '😀' == '音' { x } else { x * g }
  let b = (a * g)
  let c = ((b)) // 音声 😀
  c
}
",
        );
        let a = &value(&f, "a")[0];
        assert_eq!(a["span"], at(&src, "if '😀' == '音' { x } else { x * g }"));
        assert_eq!(reads(a), ["x", "x", "g"]);
        let got: Vec<&Value> = a["reads"].as_array().unwrap().iter().map(|r| &r["span"]).collect();
        let want = [within(&src, "{ x }", "x"), within(&src, "x * g }", "x"), within(&src, "x * g }", "g")];
        assert_eq!(got, want.iter().collect::<Vec<_>>(), "{a}");
        assert_eq!(value(&f, "b")[0]["span"], at(&src, "(a * g)"));
        assert_eq!(value(&f, "c")[0]["span"], at(&src, "((b))"));
        assert_eq!(value(&f, "c")[0]["reads"][0]["span"], at(&src, "((b))"));
    });
}

/// Calls nested near the limit of §2.5 are a flat list, not a fall of the compiler.
#[test]
fn calls_nested_deep_are_a_flat_list() {
    onsa_diag::stack::run(|| {
        const N: usize = 200;
        let nest = format!("{}x{}", "thru~(".repeat(N), ")".repeat(N));
        let (f, _) = clean(&format!("flow f(x: F32 at sample) -> F32 at sample {{\n  let y = {nest}\n  y\n}}\n"));
        let y = value(&f, "y");
        assert_eq!(y.len(), N);
        assert!(y.iter().all(|b| b["kind"] == "flow"));
        assert_eq!(arg_reads(&y[N - 1]), strs(&[&["x whole"]]));
        assert!(y[..N - 1].iter().all(|b| arg_reads(b) == strs(&[&[]])));
    });
}

#[test]
fn a_saved_replication_keeps_the_delay_except_in_inner_calls() {
    onsa_diag::stack::run(|| {
        let (f, _) = clean(
            "flow f(x: F32 at sample) -> F32 at sample {
  let a = prev~((par i in 0 ..< 2 { ^y + x })[0])
  let y = a + x
  y
}
",
        );
        assert_eq!(arg_reads(&value(&f, "a")[0]), strs(&[&["y back", "x back"]]));
        let (f, _) = clean(
            "flow f(x: F32 at sample) -> F32 at sample {
  let a = prev~(par~ i in 0 ..< 2 { thru~(x) + ^y })
  let y = a[0]
  y
}
",
        );
        let a = value(&f, "a");
        assert_eq!(kinds(a), ["delay prev", "flow thru"]);
        assert_eq!(arg_reads(&a[0]), strs(&[&["y back"]]));
        assert_eq!(arg_reads(&a[1]), strs(&[&["x whole"]]));
    });
}

#[test]
fn a_non_component_receiver_and_its_arguments_belong_to_the_expression() {
    onsa_diag::stack::run(|| {
        for (body, want) in [
            ("let s = lp~(x, k)\n  s.when~(c)", "s c"),
            ("lp(x, k).when~(c)", "x k c"),
            ("(x * k).when~(c)", "x k c"),
            ("x.lp~(k)", "x k"),
            ("g(x).y~()", "x"),
            ("x.when~(c).reset_if~(c)", "x c c"),
        ] {
            let src = format!(
                "flow lp(x: F32 at sample, k: F32 at param) -> F32 at sample {{ x * k }}
flow f(x: F32 at sample, k: F32 at param, c: Bool at sample) -> F32 at sample {{
  {body}
}}
"
            );
            let f = main_f(&src, 1);
            let b = output(&f);
            assert_eq!(kinds(b), ["expr"], "{body}");
            assert!(b[0].get("name").is_none());
            assert_eq!(reads(&b[0]).join(" "), want, "{body}");
        }
    });
}

#[test]
fn a_rejected_let_does_not_turn_a_module_into_a_read() {
    onsa_diag::stack::run(|| {
        let src = "use std.math
flow f(x: F32 at sample) -> F32 at sample {
  let math = math.sqrt(x)
  math
}
";
        let v = structure(&tree(&[("main.onsa", src)]), None, 1);
        assert_eq!(v["diagnostics"][0]["code"], "E0304");
        let f = f_of(&v);
        assert_eq!(reads(&value(&f, "math")[0]), ["x"]);
        assert!(reads(&output(&f)[0]).is_empty());
    });
}

#[test]
fn the_span_of_a_field_read_includes_the_parenthesized_base() {
    onsa_diag::stack::run(|| {
        let src = "flow f(p: (F32, F32) at sample) -> F32 at sample { (p).0 }\n";
        let f = f_of(&structure(&tree(&[("main.onsa", src)]), None, 1));
        let b = &output(&f)[0];
        assert_eq!(reads(b), ["p.0 whole"]);
        assert_eq!(b["reads"][0]["span"], at(src, "(p).0"));
    });
}

#[test]
fn a_value_receiver_inside_a_delay_keeps_the_enclosing_time() {
    onsa_diag::stack::run(|| {
        let f = main_f(
            "flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {
  prev~((x + thru~(x)).when~(c))
}
",
            1,
        );
        let b = output(&f);
        assert_eq!(kinds(b), ["delay prev", "flow thru"]);
        assert_eq!(arg_reads(&b[0]), strs(&[&["x back", "c back"]]));
        assert_eq!(arg_reads(&b[1]), strs(&[&["x whole"]]));
    });
}
