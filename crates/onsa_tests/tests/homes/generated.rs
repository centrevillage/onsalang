//! Value-copy inputs shared by the C and WASM host tests.
use onsa_interp::{ArrayData, Interp, SpanRef, Value, new_slot};
use onsa_tests::host;
use std::fmt::Write as _;

pub(super) const CASES: usize = 60;
pub(super) const TUPLES: &[(&str, &str)] = &[
    (
        "par_element",
        "let ts = par i in 0 ..< 2 { (i, x) }
  var acc = x
  for t in ts { acc = acc + t.0 }
  acc",
    ),
    (
        "whole_tuple",
        "let a = [x; 1]
  let t = (a, x)
  let b = [t; 1]
  b[0].0[0]",
    ),
    (
        "write_field",
        "var s = Pair { l: mk(x), r: mk(x) }
  var t = (mk(x + 1), mk(x + 2))
  t.0 = mk(x + 3)
  s.l = t.0
  s.r = t.1
  pair_sig(s)",
    ),
    (
        "other_field",
        "let a = mk(x)
  let t = (a, mk(x + 1))
  let b = t.1
  sig(t.0) + sig(b)",
    ),
    (
        "extra_read",
        "let a = mk(x)
  let t = if x > 2 { (a.n, a) } else { (x, a) }
  t.0 + sig(t.1)",
    ),
    (
        "one_arm",
        "let a = mk(x)
  let t = if x > 2 { (a, x) } else { (mk(x + 3), x) }
  sig(t.0) + sig(a)",
    ),
    (
        "old_after_tuple",
        "var s = mk(x)
  let a = s
  let t = if x > 2 { (a, x) } else { (mk(x + 3), x) }
  let n = a.n
  s = t.0
  n + sig(s)",
    ),
    // If a and t.0 both share s.l, the initial copy opens no write window.
    (
        "write_copy",
        "var s = Pair { l: mk(x), r: mk(x) }
  let a = s.l
  var t = (a, mk(x + 2))
  t.0 = mk(x + 3)
  s.l = t.0
  s.r = t.1
  pair_sig(s)",
    ),
];
pub(super) const INPUTS: [u32; 4] = [0, 1, 6, 9];

pub(super) fn program() -> String {
    let mut text = String::from(
        r#"// onsa.toml
// [package]
// name = "copies"
// edition = "2026"
// [export]
// prefix = "c_"
// [targets.t]
// kind = "source"
// lang = "c"
// platform = "host"
// panic = "poison"
// provides = []
// [test]
// host = [
"#,
    );
    for name in (0..CASES).map(|i| format!("f{i}")).chain(TUPLES.iter().map(|(name, _)| name.to_string())) {
        writeln!(text, "// {{ name = \"{name}\", target = \"t\", fn = \"copies.{name}\", steps = [").unwrap();
        for x in INPUTS {
            writeln!(text, "// {{ call = \"fn\", args = {{ x = {x} }}, status = 0, result = 0 }},").unwrap();
        }
        text.push_str("// ] },\n");
    }
    text.push_str(
        r#"// ]

use std.array
struct P { v: [U32; 4], n: U32 }
struct Pair { l: P, r: P }
struct Nested { l: P, r: Pair }
fn mk(x: U32) -> P { P { v: [x, x+1, x+2, x+3], n: x+4 } }
fn sig(a: P) -> U32 { a.v[0] + 3*a.v[1] + 5*a.v[2] + 7*a.v[3] + 11*a.n }
fn wrap(p: P) -> P { mk(p.n + 1) }
fn pair_sig(p: Pair) -> U32 { sig(p.l) + 31*sig(p.r) }
fn change(inout p: P, x: U32) {
  p.n = x + 31
  if x > 3 { return }
  p.v[2] = 17
}
fn view(s: Span[U32]) -> U32 { s[1] + 9*s[3] }
"#,
    );
    // Each row gives the result type, the tail after copying v to w, and
    // the observation of the returned value in the exported function.
    let pair = ("Pair", "pair_sig(r)");
    let literals = [
        (pair, "Pair { l: v, r: wrap(w) }"),
        (pair, "return Pair { l: v, r: wrap(w) }"),
        (pair, "let u = w\n Pair { l: v, r: wrap(u) }"),
        (pair, "Pair { l: wrap(w), r: v }"),
        (pair, "Pair { l: v, r: mk(w.n) }"),
        (pair, "Pair { l: v, r: if x > 2 { let u = w\n wrap(u) } else { mk(x) } }"),
        (pair, "let c = Pair { l: v, r: wrap(w) }\n c"),
        (("Nested", "sig(r.l) + 31*pair_sig(r.r)"), "Nested { l: v, r: Pair { l: wrap(w), r: mk(x) } }"),
        (("(P, P)", "sig(r.0) + 31*sig(r.1)"), "(v, wrap(w))"),
        (("Option[(P, P)]", "match r { Some(t) => sig(t.0) + 31*sig(t.1), None => 0 }"), "Some((v, wrap(w)))"),
        (pair, "var o = Nested { l: v, r: Pair { l: mk(x), r: mk(x) } }\n o.r = Pair { l: v, r: wrap(w) }\n o.r"),
        (("U32", "r"), "pair_sig(Pair { l: v, r: wrap(w) })"),
        (pair, "if x > 2 { let a = wrap(w)\n let b = a\n Pair { l: a, r: wrap(b) } } else { Pair { l: w, r: v } }"),
    ];
    for (name, body) in TUPLES {
        writeln!(text, "@export\npub fn {name}(x: U32) -> U32 {{\n  {body}\n}}").unwrap();
    }
    let mut seed = 1009u32;
    for i in 0..CASES {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let (k, n) = (seed >> 30, 1 + (seed >> 12) % 17);
        let (a, b) = if seed & 256 == 0 { ("a", "b") } else { ("b", "a") };
        if let Some(&((ty, observe), tail)) = literals.get(i) {
            writeln!(
                text,
                "fn literal{i}(x: U32) -> {ty} {{
  var v = mk(x + {n})
  let w = v
  {tail}
}}
@export
pub fn f{i}(x: U32) -> U32 {{
  let r = literal{i}(x)
  {observe}
}}"
            )
            .unwrap();
            continue;
        }
        writeln!(
            text,
            "@export\npub fn f{i}(x: U32) -> U32 {{
  var a = mk(x + {n})
  var b = a
  let c = {b}
  var h = sig(c)"
        )
        .unwrap();
        let action = match i % 10 {
            0 => format!("{a}.v[{k}] = x + 19"),
            1 => format!("if x > 2 {{ {a}.n = 7 }} else {{ {b}.v[{k}] = 43 }}"),
            2 => format!("for j in 0 ..< 4 {{ h = h + sig(c)\n {a}.v[j] = j + x }}"),
            3 => format!("let d = mk(x)\n if x > 2 {{ return sig({a}) }}\n {a} = d"),
            4 => format!("change(inout {a}, x)"),
            5 => format!("{a}.v[{k}] = 101\n h = view(c.v.slice(0, 4))"),
            6 => format!("{a}.v = array.from_fn(fn(j: U32) -> U32 {{ c.v[3-j] + {b}.n }})"),
            7 => format!("var o = Some({a})\n h = match o {{ Some(p) => {{ o = Some(mk(x))\n sig(p) }}, _ => 0 }}"),
            8 => format!("{a} = if x > 3 {{ let t = mk(x)\n t }} else {{ {b} }}"),
            _ => format!("var d = mk(x)\n d.v[{k}] = {b}.n\n {a} = d"),
        };
        writeln!(text, "  {action}\n  h + 7*sig(a) + 31*sig(b) + 97*sig(c)\n}}").unwrap();
    }
    text
}

pub(super) fn copy_results(interp: &Interp, hosts: &mut [host::Seq], alias: Option<&Interp>) {
    for seq in hosts {
        let id = interp.fn_by_name(seq.fn_.as_ref().unwrap()).unwrap();
        assert_eq!(seq.steps.len(), INPUTS.len());
        for (step, x) in seq.steps.iter_mut().zip(INPUTS) {
            let v = interp.call(id, vec![Value::U32(x)]).unwrap();
            if let Some(alias) = alias {
                assert_eq!(v.to_i128(), alias.call(id, vec![Value::U32(x)]).unwrap().to_i128(), "{id:?} {x}");
            }
            step.result = Some(toml::Value::Integer(v.to_i128().unwrap().try_into().unwrap()));
        }
    }
}

pub(super) fn scalar(v: &toml::Value) -> Value {
    match v {
        toml::Value::Boolean(b) => Value::Bool(*b),
        _ => Value::U32(v.as_integer().unwrap().try_into().unwrap()),
    }
}

pub(super) fn span(xs: Vec<Value>) -> Value {
    let len = xs.len() as u32;
    Value::Span(SpanRef { root: new_slot(Value::Array(ArrayData::Any(xs))), projs: vec![], start: 0, len })
}

const HELPERS: &str = r#"
const LEN: U32 = 64
pub struct Ring: Default { buf: [F32; 64], w: U32 }
rt fn rebuild(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  par i in 0 ..< 64 { if i == p { x } else { b[i] } }
}
rt fn push(s: Ring, x: F32) -> Ring {
  var o = s
  o.buf[o.w] = x
  o.w = (o.w + 1) % 64
  o
}
rt fn put(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  var o = b
  o[p] = x
  o
}
rt fn double_write(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  var o = b
  o[p] = x
  o[p + 32] = x
  o
}
rt fn three(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  var o = b
  o[p] = x
  o[p+1] = x * 0.5
  o[p+2] = x * 0.25
  o
}
rt fn four(b: [F32; 64], p: U32, xs: [F32; 4]) -> [F32; 64] {
  var o = b
  for k in 0 ..< 4 { o[p+k] = xs[k] }
  o
}
rt fn maybe(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  var o = b
  if x > 0.0 { o[p] = x }
  o
}
rt fn modulo(x: F32, b: [F32; 64], p: U32) -> [F32; 64] {
  var o = b
  o[p % 64] = x
  o
}
rt fn wrap(b: [F32; 64], p: U32, x: F32) -> [F32; 64] { put(b, p, x) }
rt fn acc(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  var o = b
  o[p] = b[p] * 0.5 + x
  o
}
rt fn through(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  let a = b
  let c = a
  var o = b
  o[p] = x
  o[p] = c[p] + x
  o
}
rt fn via_view(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  let v = b.slice(0,64)
  var o = b
  o[p] = x
  o[p] = v[p] + x
  o
}
rt fn both(b: [F32; 64], c: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  var o = b
  o[p] = x
  o[p] = c[p] + x
  o
}
"#;

// Number of calls sharing storage, update, full replacement, observation.
pub(super) const ROWS: &[(usize, &str, &str, &str)] = &[
    (1, "double_write(old, q, x)", "rebuild(rebuild(old,q,x),q+32,x)", "b[q] + b[q+32] + b[(q+1)%32]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "b[p]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "old[p]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "y"),
    (2, "put(old,p,x)", "rebuild(old,p,x)", "b[p] + r[p]"),
    (1, "push(old,x)", "Ring { buf: rebuild(old.buf,old.w,x), w: (old.w+1)%64 }", "b.buf[b.w]"),
    (1, "three(old,q,x)", "rebuild(rebuild(rebuild(old,q,x),q+1,x*0.5),q+2,x*0.25)", "b[q]+b[q+1]+b[q+2]"),
    (
        1,
        "four(old,q,[x,x,x,x])",
        "par i in 0 ..< 64 { if i >= q && i < q+4 { x } else { old[i] } }",
        "b[q]+b[q+1]+b[q+2]+b[q+3]",
    ),
    (1, "maybe(old,p,x)", "rebuild(old,p,if x > 0.0 { x } else { old[p] })", "b[p]"),
    (1, "modulo(x,old,p+64)", "rebuild(old,p,x)", "b[p]"),
    (1, "put(b,p,x)", "rebuild(b,p,x)", "b[p]+b[(p+1)%64]"),
    (0, "wrap(old,p,x)", "rebuild(old,p,x)", "b[p]"),
    (2, "put(put(old,p,x),q,-x)", "rebuild(rebuild(old,p,x),q,-x)", "b[p]+b[q]"),
    (0, "acc(old,p,x)", "rebuild(old,p,old[p]*0.5+x)", "b[p]"),
    (0, "par i in 0 ..< 64 { if i == p { x } else { old[i] } }", "rebuild(old,p,x)", "b[p]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "old[(p+63)%64]"),
    (0, "through(old,p,x)", "rebuild(old,p,old[p]+x)", "b[p]"),
    (0, "via_view(old,p,x)", "rebuild(old,p,old[p]+x)", "b[p]"),
    (1, "push(old,x)", "Ring { buf: rebuild(old.buf,old.w,x), w: (old.w+1)%64 }", "old.buf[0]"),
    (1, "three(old,q,x)", "rebuild(rebuild(rebuild(old,q,x),q+1,x*0.5),q+2,x*0.25)", "old[q]"),
    (1, "four(old,q,[x,x,x,x])", "par i in 0 ..< 64 { if i >= q && i < q+4 { x } else { old[i] } }", "old[p]"),
    (1, "maybe(old,p,x)", "rebuild(old,p,if x > 0.0 { x } else { old[p] })", "old[p]"),
    (1, "modulo(x,old,p+64)", "rebuild(old,p,x)", "old[p]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "y + b[p]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "old[0]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "let y = old[p]\n y + old[0]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "if x > 0.0 { old[p] } else { x }"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "let j = p\n old[j]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "let v = old.slice(0,64)\n v[p]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "old[LEN - 1]"),
    (0, "both(old,old,p,x)", "rebuild(old,p,old[p]+x)", "b[p]"),
];

pub(super) fn source() -> String {
    let mut src = String::from(
        r#"// onsa.toml
// [package]
// name = "rings"
// edition = "2026"
// [export]
// prefix = "r_"
// [targets.t]
// kind = "source"
// lang = "c"
// platform = "host"
// panic = "poison"
// provides = []
// [test]
// spec = ["§11.4", "§11.6", "§12.7"]
// host = [
"#,
    );
    let mut code = String::from(HELPERS);
    for (i, &(_, change, rebuild, result)) in ROWS.iter().enumerate() {
        for (prefix, expr) in [("run", change), ("full", rebuild)] {
            let name = format!("{prefix}{i}");
            if matches!(i, 10 | 23) {
                let update = if i == 23 {
                    format!("let old = b\n let next = {expr}\n let y = old[p]\n b = next")
                } else {
                    format!("b = {expr}")
                };
                writeln!(
                    code,
                    "@export\npub fn {name}(x: F32, p: U32) -> F32 {{\n var b = [1.0; 64]\n {update}\n {result}\n}}"
                )
                .unwrap();
                writeln!(src, r#"// {{ name = "{name}", target = "t", fn = "rings.{name}", steps = ["#).unwrap();
                for p in [0, 63, 0] {
                    writeln!(src, r#"// {{ call = "fn", args = {{ x = -3.0, p = {p} }}, status = 0, result = 0.0 }},"#)
                        .unwrap();
                }
            } else {
                writeln!(code, "@export\npub flow {name}(x: F32 at sample) -> F32 at sample {{").unwrap();
                if !matches!(i, 5 | 18) {
                    code.push_str(" let p0: U32 = prev~(^p, 0)\n let p = if p0 == 63 { 0 } else { p0 + 1 }\n");
                }
                if matches!(i, 0 | 6 | 7 | 12 | 19 | 20) {
                    code.push_str(" let q = p % 32\n");
                }
                let ty = if matches!(i, 5 | 18) { "Ring" } else { "[F32; 64]" };
                writeln!(code, " let old: {ty} = prev~(^b)").unwrap();
                if i == 3 {
                    code.push_str(" let y = old[p]\n");
                }
                writeln!(code, " let b = {expr}").unwrap();
                if i == 4 {
                    let other = if prefix == "run" { "put" } else { "rebuild" };
                    writeln!(code, " let r = {other}(prev~(^r),p,x*0.5)").unwrap();
                }
                writeln!(code, " {result}\n}}").unwrap();
                writeln!(
                    src,
                    r#"// {{ name = "{name}", target = "t", flow = "rings.{name}", steps = [
// {{ call = "init", config = {{}}, sample_rate = 48000.0, status = 0 }},"#
                )
                .unwrap();
                for (start, n) in [(0, 63), (63, 2), (65, 65), (0, 65)] {
                    if start == 0 && n == 65 {
                        src.push_str("// { call = \"reset\" },\n");
                    }
                    let xs = (start..start + n)
                        .map(|k| (k as f64 + 1.0) * if k % 3 == 0 { -1.0 } else { 1.0 })
                        .collect::<Vec<_>>();
                    writeln!(src,r#"// {{ call = "process", params = {{}}, frames = {n}, input = {xs:?}, status = 0, output = [] }},"#).unwrap();
                }
            }
            src.push_str("// ] },\n");
        }
    }
    format!("{src}// ]\n{code}")
}

fn bits(v: Value) -> u32 {
    let Value::F32(x) = v else { panic!("{v:?}") };
    x.to_bits()
}

pub(super) fn samples(it: &Interp, seq: &host::Seq) -> Vec<u32> {
    let mut state = new_slot(Value::Unit);
    let mut out = vec![];
    for step in &seq.steps {
        let op = |s| it.fn_by_name(&format!("{}.{s}", seq.flow.as_ref().unwrap())).unwrap();
        match step.call {
            host::Call::Fn => {
                let p = scalar(&step.args.as_ref().unwrap()["p"]);
                out.push(bits(
                    it.call(it.fn_by_name(seq.fn_.as_ref().unwrap()).unwrap(), vec![Value::F32(-3.0), p]).unwrap(),
                ));
            }
            host::Call::Init => state = new_slot(it.call(op("init"), vec![Value::F32(48000.0)]).unwrap()),
            host::Call::Reset => {
                it.call_inout(op("reset"), &state, vec![]).unwrap();
            }
            host::Call::Process => {
                let input = span(
                    step.input
                        .as_ref()
                        .unwrap()
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|x| Value::F32(x.as_float().unwrap() as f32))
                        .collect(),
                );
                let Value::Span(dst) = span(vec![Value::Unset; step.frames.unwrap() as usize]) else { unreachable!() };
                it.call_inout(op("process"), &state, vec![input, Value::Span(dst.clone())]).unwrap();
                let Value::Array(a) = &*dst.root.borrow() else { unreachable!() };
                out.extend((0..a.len()).map(|k| bits(a.get(k))));
            }
        }
    }
    out
}

pub(super) fn set_samples(seq: &mut host::Seq, want: &[u32]) {
    let mut values = want.iter().map(|&v| toml::Value::Float(f32::from_bits(v) as f64));
    for s in &mut seq.steps {
        match s.call {
            host::Call::Fn => s.result = values.next(),
            host::Call::Process => {
                s.output = Some(toml::Value::Array(values.by_ref().take(s.frames.unwrap() as usize).collect()))
            }
            _ => {}
        }
    }
    assert!(values.next().is_none());
}
