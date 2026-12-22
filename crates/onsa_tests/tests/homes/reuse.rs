//! §11.4, §11.6, §12.7. Compare partial writes to rebuilding every element.
use super::*;
use onsa_core::{Callee, ExprKind, Mode, walk};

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
const ROWS: &[(usize, &str, &str, &str)] = &[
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
    (0, "put(put(old,p,x),q,-x)", "rebuild(rebuild(old,p,x),q,-x)", "b[p]+b[q]"),
    (0, "acc(old,p,x)", "rebuild(old,p,old[p]*0.5+x)", "b[p]"),
    (0, "par i in 0 ..< 64 { if i == p { x } else { old[i] } }", "rebuild(old,p,x)", "b[p]"),
    (0, "put(old,p,x)", "rebuild(old,p,x)", "old[(p+63)%64]"),
    (0, "through(old,p,x)", "rebuild(old,p,old[p]+x)", "b[p]"),
    (0, "via_view(old,p,x)", "rebuild(old,p,old[p]+x)", "b[p]"),
    (0, "push(old,x)", "Ring { buf: rebuild(old.buf,old.w,x), w: (old.w+1)%64 }", "old.buf[0]"),
    (1, "three(old,q,x)", "rebuild(rebuild(rebuild(old,q,x),q+1,x*0.5),q+2,x*0.25)", "old[q]"),
    (1, "four(old,q,[x,x,x,x])", "par i in 0 ..< 64 { if i >= q && i < q+4 { x } else { old[i] } }", "old[p]"),
    (1, "maybe(old,p,x)", "rebuild(old,p,if x > 0.0 { x } else { old[p] })", "old[p]"),
    (1, "modulo(x,old,p+64)", "rebuild(old,p,x)", "old[p]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "y + b[p]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "old[0]"),
    (0, "put(old,p,x)", "rebuild(old,p,x)", "let y = old[p]\n y + old[0]"),
    (0, "put(old,p,x)", "rebuild(old,p,x)", "if x > 0.0 { old[p] } else { x }"),
    (0, "put(old,p,x)", "rebuild(old,p,x)", "let j = p\n old[j]"),
    (0, "put(old,p,x)", "rebuild(old,p,x)", "let v = old.slice(0,64)\n v[p]"),
    (1, "put(old,p,x)", "rebuild(old,p,x)", "old[LEN - 1]"),
    (0, "both(old,old,p,x)", "rebuild(old,p,old[p]+x)", "b[p]"),
];

fn source() -> String {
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

#[test]
fn reuse_rings() {
    onsa_diag::stack::run(|| {
        let text = source();
        let mut frag = fragment::parse(&text).unwrap().unwrap();
        let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput {
            manifest: frag.manifest_source("rings.onsa"),
            files: vec![onsa_driver::SourceFile { path: "rings.onsa".into(), text }],
            ..Default::default()
        })
        .unwrap();
        let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
        assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
        let out = onsa_driver::build_analyzed(&loaded, &a, "t").unwrap();
        let m = &out.module;
        let bound = onsa_interp::with_homes(m);
        let (plain, alias) = (Interp::new(m), Interp::new(&bound));
        for (name, idx) in [
            ("put", 0),
            ("push", 0),
            ("double_write", 0),
            ("three", 0),
            ("four", 0),
            ("maybe", 0),
            ("modulo", 1),
            ("both", 0),
            ("through", -1),
            ("via_view", -1),
            ("acc", -1),
            ("wrap", -1),
            ("rebuild", -1),
        ] {
            let f = m.fn_(plain.fn_by_name(&format!("rings.{name}")).unwrap());
            assert_eq!(f.reuse, (idx >= 0).then(|| f.params[idx as usize].local), "{name}");
        }
        assert_eq!(frag.test.host.len(), ROWS.len() * 2);
        for (i, pair) in frag.test.host.chunks_exact_mut(2).enumerate() {
            let name = if matches!(i, 10 | 23) { format!("rings.run{i}") } else { format!("rings.run{i}.__tick") };
            let id = plain.fn_by_name(&name).unwrap();
            let f = m.fn_(id);
            assert_eq!(
                f.homes.iter().filter(|h| h.save.is_some()).count(),
                usize::from(matches!(i, 2 | 19..=24 | 29)),
                "{name}"
            );
            let mut recorded = 0;
            walk::walk_decls(f.body.as_ref().unwrap(), &mut |decl| {
                if let walk::Met::Decl(stmt, l) = decl
                    && let onsa_core::StmtKind::Let(_, value) = &stmt.kind
                    && let ExprKind::Call { callee: Callee::Fn(g), args } = &value.kind
                    && let Some(k) = m.fn_(*g).reuse_index()
                    && f.same_storage(&Place::Local(l), &args[k].expr)
                {
                    assert!(!f.homes_of(l).is_empty());
                    recorded += 1;
                }
            });
            assert_eq!(recorded, ROWS[i].0, "{name}");
            let mut shared = 0;
            walk::walk_block(bound.fn_(id).body.as_ref().unwrap(), &mut |e| {
                if let ExprKind::Call { callee: Callee::Fn(g), args } = &e.kind
                    && g.0 as usize >= m.fns.len()
                {
                    assert!(args.iter().any(|a| a.mode == Mode::Inout));
                    shared += 1;
                }
            });
            assert_eq!(shared, ROWS[i].0, "{name}");
            let want = samples(&plain, &pair[1]);
            assert_eq!(want.len(), if matches!(i, 10 | 23) { 3 } else { 195 });
            for seq in pair {
                assert_eq!(samples(&plain, seq), want, "{}", seq.name);
                assert_eq!(samples(&alias, seq), want, "{}", seq.name);
                let mut values = want.iter().map(|&v| toml::Value::Float(f32::from_bits(v) as f64));
                for s in &mut seq.steps {
                    match s.call {
                        host::Call::Fn => s.result = values.next(),
                        host::Call::Process => {
                            s.output =
                                Some(toml::Value::Array(values.by_ref().take(s.frames.unwrap() as usize).collect()))
                        }
                        _ => {}
                    }
                }
                assert!(values.next().is_none());
            }
        }
        let seq = &frag.test.host[4];
        let mut missing = m.clone();
        let id = plain.fn_by_name("rings.run2.__tick").unwrap();
        for h in &mut missing.fns[id.0 as usize].homes {
            h.save = None;
        }
        let wrong = onsa_interp::with_homes(&missing);
        assert_ne!(samples(&plain, seq), samples(&Interp::new(&wrong), seq));
        // Force the forbidden overlap in both(old,old). The second
        // argument must see the first store only in the cloned callee.
        let seq = &frag.test.host[(ROWS.len() - 1) * 2];
        let mut broken = m.clone();
        let id = plain.fn_by_name(&format!("{}.__tick", seq.flow.as_ref().unwrap())).unwrap();
        let f = &mut broken.fns[id.0 as usize];
        let at = f.homes_of(local(f, "b"))[0].at.clone();
        let old = local(f, "old");
        assert!(f.homes_of(old).is_empty());
        f.homes.push(Home { save: None, local: old, part: None, at });
        f.homes.sort_by_key(|h| h.local.0);
        let wrong = onsa_interp::with_homes(&broken);
        assert_ne!(samples(&plain, seq), samples(&Interp::new(&wrong), seq));
        let run = host::run_target("t", &frag.test.host.iter().collect::<Vec<_>>(), &out);
        assert_eq!(run.results.len(), ROWS.len() * 2, "{run:?}");
        for seq in &run.results {
            assert!(matches!(seq.outcome, host::Outcome::Passed { compared } if compared>0), "{seq:?} {run:?}");
        }
    });
}

const ORDER: &str = r#"// onsa.toml
// [package]
// name = "order"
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
// spec = ["§11.3", "§12.7"]
"#;

fn build_order(text: &str) -> (fragment::Fragment, onsa_driver::BuildOutput) {
    let frag = fragment::parse(text).unwrap().unwrap();
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput {
        manifest: frag.manifest_source("order.onsa"),
        files: vec![onsa_driver::SourceFile { path: "order.onsa".into(), text: text.into() }],
        ..Default::default()
    })
    .unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    let out = onsa_driver::build_analyzed(&loaded, &a, "t").unwrap();
    (frag, out)
}

// §11.3. The call's index check must still precede the saved element's.
#[test]
fn saved_panic_order() {
    let text = ORDER.to_owned()
        + r#"// host = [
// { name = "order", target = "t", fn = "order.run", steps = [
// { call = "fn", args = { p = 4, i = 4 }, status = 1, panic_message = "index out of range", panic_line = 24 },
// { call = "fn", args = { p = 0, i = 4 }, status = 1, panic_message = "index out of range", panic_line = 32 },
// ] },
// ]

fn put(a: [U32;4], p: U32) -> [U32;4] {
 var o = a
 o[p] = 9
 o
}
@export
pub fn run(p: U32, i: U32) -> U32 {
 var a = [1;4]
 let old = a
 let b = put(old,p)
 let y = old[i]
 a = b
 y + a[0]
}
"#;
    let (frag, out) = build_order(&text);
    let m = &out.module;
    let id = Interp::new(m).fn_by_name("order.run").unwrap();
    assert_eq!(m.fn_(id).saved_reads().len(), 1);
    let bound = onsa_interp::with_homes(m);
    for it in [Interp::new(m), Interp::new(&bound)] {
        for (p, site) in [(4, "o[p]"), (0, "old[i]")] {
            let err = it.call(id, vec![Value::U32(p), Value::U32(4)]).unwrap_err();
            assert_eq!(err.span().start as usize, text.find(site).unwrap());
        }
    }
    // A missing guard may appear to pass both panic cases by reading
    // beyond the array. Check before executing the generated C.
    assert!(out.unit.source.contains("i < UINT32_C(4) ? a.a[i] : 0;"), "{}", out.unit.source);
    let run = host::run_target("t", &[&frag.test.host[0]], &out);
    assert_eq!(run.results.len(), 1);
    assert!(matches!(run.results[0].outcome, host::Outcome::Passed { .. }), "{run:?}");
}

const PUT: &str = "
fn put(a: [U32;6], p: U32) -> [U32;6] {
 var o = a
 o[p] = 9
 o
}
";

#[test]
fn saved_const_index() {
    let mut text = ORDER.to_owned()
        + r#"// host = [
// { name = "hit", target = "t", fn = "order.hit", steps = [
// { call = "fn", args = { p = 5 }, status = 0, result = 10 },
// ] },
// { name = "miss", target = "t", fn = "order.miss", steps = [
// { call = "fn", args = { p = 5 }, status = 1, panic_message = "index out of range", panic_line = 72 },
// ] },
// ]
"# + PUT + "
fn size() -> U32 {
 var n: U32 = 0
 for _ in 0 ..< 5 { n = n + 1 }
 n
}
const K: U32 = 5
const SUM: U32 = 2 + 3
const CALL: U32 = size()
const BAD: U32 = 6
const KS: [U32;2] = [0,5]
";
    let cases = [("hit", "K"), ("sum", "SUM"), ("call", "CALL"), ("miss", "BAD"), ("many", "KS[p % 2]")];
    for (name, index) in cases {
        writeln!(
            text,
            "@export
pub fn {name}(p: U32) -> U32 {{
 var a = [1;6]
 let old = a
 let b = put(old,p)
 let y = old[{index}]
 a = b
 y + a[p]
}}"
        )
        .unwrap();
    }
    let (frag, out) = build_order(&text);
    let m = &out.module;
    let plain = Interp::new(m);
    let id = |name: &str| plain.fn_by_name(&format!("order.{name}")).unwrap();
    let ks = m.consts.iter().position(|c| c.name == "order.KS").unwrap();
    assert_eq!(
        onsa_core::bounds::const_intervals(m)[ks],
        Some(onsa_core::bounds::Val::Of(onsa_core::bounds::Iv { lo: 0, hi: 5 }))
    );
    for (name, index) in cases {
        assert_eq!(m.fn_(id(name)).saved_reads().len(), usize::from(name != "many"), "{index}");
    }
    // The value of `CALL` is known only after the evaluation, which marks the bounds again.
    let mut known = 0;
    walk::walk_block(m.fn_(id("call")).body.as_ref().unwrap(), &mut |e| {
        known += usize::from(matches!(e.kind, ExprKind::Index { bounds: onsa_core::Bounds::Known, .. }));
    });
    assert_eq!(known, 1);
    let bound = onsa_interp::with_homes(m);
    for it in [&plain, &Interp::new(&bound)] {
        assert!(matches!(it.call(id("hit"), vec![Value::U32(5)]).unwrap(), Value::U32(10)));
        let err = it.call(id("miss"), vec![Value::U32(5)]).unwrap_err();
        assert_eq!(err.span().start as usize, text.find("old[BAD]").unwrap());
    }
    let run = host::run_target("t", &frag.test.host.iter().collect::<Vec<_>>(), &out);
    assert_eq!(run.results.len(), 2);
    assert!(run.results.iter().all(|r| matches!(r.outcome, host::Outcome::Passed { .. })), "{run:?}");
}

// A window that waits for no constant, before or after one that does, keeps
// the wait. Alone in its module: a wait of any function judges all again.
#[test]
fn saved_const_index_and_another() {
    for (i, j) in [("K", "0"), ("0", "K")] {
        let text = ORDER.to_owned()
            + PUT
            + &format!(
                "const K: U32 = 5
@export
pub fn run(p: U32) -> U32 {{
 var a = [1;6]
 var c = [2;6]
 let old = a
 let old2 = c
 let b = put(old,p)
 let b2 = put(old2,p)
 let y = old[{i}]
 let y2 = old2[{j}]
 a = b
 c = b2
 y + y2 + a[p] + c[p]
}}
"
            );
        let m = build_order(&text).1.module;
        let id = Interp::new(&m).fn_by_name("order.run").unwrap();
        assert_eq!(m.fn_(id).saved_reads().len(), 2, "{i} {j}");
    }
}

#[test]
fn saved_read_budget() {
    // All calls precede all reads. Each overlapping window also pays
    // for the interval from the call to the read, out of 32 per log entry.
    for (n, saves) in [(29, 29), (30, 25)] {
        let mut text = ORDER.to_owned() + PUT + "@export\npub fn run(p: U32) -> U32 {\n";
        for i in 0..n {
            writeln!(text, " var r{i} = [1;6]\n let o{i} = r{i}\n let b{i} = put(o{i},p)").unwrap();
        }
        for i in 0..n {
            writeln!(text, " let y{i} = o{i}[p]").unwrap();
        }
        text.push_str(" var t: U32 = 0\n");
        for i in 0..n {
            writeln!(text, " r{i} = b{i}\n t = t + y{i} + r{i}[0]").unwrap();
        }
        text.push_str(" t\n}\n");
        let m = build_order(&text).1.module;
        let id = Interp::new(&m).fn_by_name("order.run").unwrap();
        assert_eq!(m.fn_(id).saved_reads().len(), saves, "{n}");
    }
}
