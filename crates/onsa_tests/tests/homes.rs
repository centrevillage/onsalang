//! §5.1–5.4, §7, §12.7. The interpreter uses the logical locals. Compare
//! both paths of each function to one C program using the chosen storage.
use onsa_core::{Home, LocalId, Place};
use onsa_interp::{ArrayData, Interp, SpanRef, Value, new_slot};
use onsa_tests::{case, fragment, host, normalized};
use std::fmt::Write as _;

const CASES: usize = 60;
const TUPLES: &[(&str, &str)] = &[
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
const INPUTS: [u32; 4] = [0, 1, 6, 9];

fn program() -> String {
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

#[test]
fn copies_agree_with_the_interpreter() {
    let text = program();
    let mut frag = fragment::parse(&text).unwrap().unwrap();
    let input = onsa_driver::PackageInput {
        manifest: frag.manifest_source("copies.onsa"),
        files: vec![onsa_driver::SourceFile { path: "copies.onsa".into(), text }],
        ..Default::default()
    };
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
    let out = onsa_driver::build_analyzed(&loaded, &analyzed, "t").unwrap();
    let interp = Interp::new(&out.module);
    let bound = onsa_interp::with_homes(&out.module);
    let alias = Interp::new(&bound);
    for name in ["copies.par_element", "copies.whole_tuple"] {
        let f = out.module.fn_(interp.fn_by_name(name).unwrap());
        let t = local(f, "t");
        assert!(f.homes_of(t).is_empty(), "{name}");
    }
    let homes: usize = out.module.fns.iter().map(|f| f.homes.len()).sum();
    for seq in &mut frag.test.host {
        let id = interp.fn_by_name(seq.fn_.as_ref().unwrap()).unwrap();
        assert_eq!(seq.steps.len(), INPUTS.len());
        for (step, x) in seq.steps.iter_mut().zip(INPUTS) {
            let v = interp.call(id, vec![Value::U32(x)]).unwrap();
            assert_eq!(v.to_i128(), alias.call(id, vec![Value::U32(x)]).unwrap().to_i128(), "{id:?} {x}");
            step.result = Some(toml::Value::Integer(v.to_i128().unwrap().try_into().unwrap()));
        }
    }
    assert!(homes > 0);
    let count = CASES + TUPLES.len();
    eprintln!("seed: {} calls, {homes} homes", count * INPUTS.len());
    let run = host::run_target("t", &frag.test.host.iter().collect::<Vec<_>>(), &out);
    assert_eq!(run.results.len(), count, "{run:?}");
    for seq in &run.results {
        assert!(
            matches!(seq.outcome, host::Outcome::Passed { compared } if compared == 2 * INPUTS.len()),
            "{seq:?} {run:?}"
        );
    }
    // The write to s.l would destroy the still-live second field.
    let id = interp.fn_by_name("copies.write_field").unwrap();
    let seq = frag.test.host.iter().find(|s| s.fn_.as_deref() == Some("copies.write_field")).unwrap();
    let expected = records(&interp, seq);
    let mut m = out.module;
    let f = &mut m.fns[id.0 as usize];
    f.homes = vec![Home {
        save: None,
        local: local(f, "t"),
        part: Some(1),
        at: Place::Field(Box::new(Place::Local(local(f, "s"))), 0),
    }];
    assert_ne!(expected, records(&Interp::new(&onsa_interp::with_homes(&m)), seq));
}

fn local(f: &onsa_core::FnDef, name: &str) -> LocalId {
    LocalId(f.locals.iter().position(|l| l.name == name).unwrap() as u32)
}

fn scalar(v: &toml::Value) -> Value {
    match v {
        toml::Value::Boolean(b) => Value::Bool(*b),
        _ => Value::U32(v.as_integer().unwrap().try_into().unwrap()),
    }
}

fn span(xs: Vec<Value>) -> Value {
    let len = xs.len() as u32;
    Value::Span(SpanRef { root: new_slot(Value::Array(ArrayData::Any(xs))), projs: vec![], start: 0, len })
}

// These host inputs use U32 channels, a single param parameter
// or a sample input, and scalar arguments. Preserve state across blocks.
fn records(it: &Interp, seq: &host::Seq) -> Vec<String> {
    let mut state = new_slot(Value::Unit);
    let mut poisoned = false;
    let mut out = vec![];
    for s in &seq.steps {
        let id = |name: &str| it.fn_by_name(name).unwrap();
        let flow = |op: &str| id(&format!("{}.{op}", seq.flow.as_ref().unwrap()));
        match s.call {
            host::Call::Fn => {
                let g = id(seq.fn_.as_ref().unwrap());
                let f = it.m.fn_(g);
                let args = f
                    .params
                    .iter()
                    .map(|p| scalar(&s.args.as_ref().unwrap()[&f.locals[p.local.0 as usize].name]))
                    .collect();
                out.push(format!("{:?}", it.call(g, args)));
            }
            host::Call::Init => {
                let sr = s.sample_rate.as_ref().unwrap().as_float().unwrap();
                state = new_slot(it.call(flow("init"), vec![Value::F32(sr as f32)]).unwrap());
            }
            host::Call::Reset => {
                it.call_inout(flow("reset"), &state, vec![]).unwrap();
                poisoned = false;
            }
            host::Call::Process if poisoned => {}
            host::Call::Process => {
                let input = match &s.input {
                    Some(v) => span(v.as_array().unwrap().iter().map(scalar).collect()),
                    None => Value::Struct(vec![scalar(&s.params.as_ref().unwrap()["k"])]),
                };
                let g = flow("process");
                let ty = it.m.fn_(g).params.last().unwrap().ty;

                let channel = || span(vec![Value::Unset; s.frames.unwrap() as usize]);
                let output = match it.m.tys.kind(ty) {
                    onsa_core::TyKind::Array(_, n) => {
                        Value::Array(ArrayData::Any((0..*n).map(|_| channel()).collect()))
                    }
                    onsa_core::TyKind::Span(_) => channel(),
                    _ => unreachable!(),
                };
                let r = it.call_inout(g, &state, vec![input, output.clone()]);
                poisoned = matches!(r, Err(onsa_interp::Failure::Panic(_)));
                assert!(poisoned || r.is_ok(), "{r:?}");
                out.push(format!("{r:?} {output:?}"));
            }
        }
    }
    out
}

#[test]
fn host_and_prev_homes() {
    onsa_diag::stack::run(|| {
        let root = case::repo_root();
        let (cases, errors) = case::collect_files(&root, &|p| {
            p.starts_with("tests/host/copies_") && p.ends_with("_c.onsa") || p == "tests/host/no_fill_c.onsa"
        });
        assert!(errors.is_empty(), "{errors:?}");
        assert_eq!(cases.len(), 3);
        for c in cases {
            let setup = c.setup.unwrap();
            let mut loaded = onsa_driver::Loaded::from_input(setup.input).unwrap();
            let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
            let mut m = onsa_driver::lower_evaluated(&a, onsa_driver::Purpose::Test).unwrap();
            let bound = onsa_interp::with_homes(&m);
            let (plain, alias) = (Interp::new(&m), Interp::new(&bound));
            let mut n = 0;
            for seq in &setup.test.host {
                let want = records(&plain, seq);
                assert_eq!(want, records(&alias, seq), "{}", seq.name);
                n += want.len();
            }
            let homes: usize = m.fns.iter().map(|f| f.homes.len()).sum();
            eprintln!("{}: {n} records, {homes} homes", c.name);
            assert!(n > 0 && homes > 0);
            if c.name == "no_fill_c" {
                let functions = m.fns.iter().filter(|f| !f.no_fill.is_empty()).count();
                eprintln!("{}: {functions} no_fill functions", c.name);
                assert!(functions > 0);
                let named = |name| plain.fn_by_name(&format!("no_fill_c.{name}")).unwrap();
                let marked = |name| {
                    let f = m.fn_(named(name));
                    f.no_fill.iter().map(|l| f.locals[l.0 as usize].name.as_str()).collect::<Vec<_>>()
                };
                assert_eq!(marked("tube"), ["r", "l"]);
                assert_eq!(marked("joined"), ["a"]);
                assert_eq!(marked("full"), ["flags", "unused"]);
                assert_eq!(marked("step"), ["a"]);
                assert_eq!(marked("rotate"), ["l"]);
                assert_eq!(marked("ends"), ["left", "right"]);
                assert!(marked("near").is_empty());
                assert!(marked("offset").is_empty());
                assert!(marked("holes").is_empty());
                let tick = m.fn_(named("pipe.__tick"));
                assert!(!tick.homes_of(local(tick, "next")).is_empty());

                // The firmware hook never returns. The host driver reports
                // its exit as an interrupted step, after the first good block.
                let mut seq = setup.test.host.iter().find(|s| s.flow.is_some() && s.target == "host").unwrap().clone();
                seq.target = "fw".into();
                let out = onsa_driver::build_analyzed(&loaded, &a, "fw").unwrap();
                let c = &out.unit.source;
                // The delay itself is still filled on init and reset.
                for dst in ["(*out)", "out->r", "out->l"] {
                    assert!(!c.contains(&format!("{dst}.a[onsa__i]")));
                }
                assert!(c.contains("no_fill_c__step(&s->old,"));
                assert!(c.contains(" flags;") && c.contains("(void)&unused;"));
                let run = host::run_target("fw", &[&seq], &out);
                assert!(
                    matches!(&run.results[..], [host::SeqResult { outcome: host::Outcome::Failed(msg), .. }]
                    if msg.starts_with("step 3 (process") && msg.contains("the reset hook was called")),
                    "{run:?}"
                );

                let id = named("near");
                let f = &mut m.fns[id.0 as usize];
                f.no_fill = vec![local(f, "early")];
                let bad = onsa_interp::with_homes(&m);
                let read = || Interp::new(&bad).call(id, vec![Value::U32(0)]);
                let err = std::panic::catch_unwind(std::panic::AssertUnwindSafe(read)).unwrap_err();
                let bug = err.downcast::<onsa_diag::internal::InternalBug>().unwrap();
                assert!(bug.span.is_some());
                assert_eq!(bug.message, "a read of a place not yet written");
            } else if c.name == "copies_fn_c" {
                let seq = setup.test.host.iter().find(|s| s.fn_.as_deref() == Some("copies_fn_c.w_orig")).unwrap();
                let want = records(&plain, seq);
                let id = plain.fn_by_name(seq.fn_.as_ref().unwrap()).unwrap();
                let f = &mut m.fns[id.0 as usize];
                f.homes = vec![Home { save: None, local: local(f, "c"), part: None, at: Place::Local(local(f, "a")) }];
                assert_ne!(want, records(&Interp::new(&onsa_interp::with_homes(&m)), seq));
            } else {
                // shift outputs the old p after constructing the new state.
                let seq = setup.test.host.iter().find(|s| s.flow.as_deref() == Some("copies_flow_c.shift")).unwrap();
                let want = records(&plain, seq);
                let id = plain.fn_by_name("copies_flow_c.shift.__tick").unwrap();
                let f = &mut m.fns[id.0 as usize];
                f.homes.push(Home {
                    save: None,
                    local: local(f, "p"),
                    part: None,
                    at: Place::Field(Box::new(Place::Local(f.params[0].local)), 0),
                });
                f.homes.sort_by_key(|h| (h.local, h.part));
                assert_ne!(want, records(&Interp::new(&onsa_interp::with_homes(&m)), seq));
            }
        }
        let (mut count, mut homes) = (0, 0);
        for c in normalized::cases(&root).unwrap().into_iter().filter(|c| c.path.starts_with("tests/spec/")) {
            let input = c.setup.unwrap().input;
            if input.files.iter().any(|f| f.text.contains("prev~")) {
                let (n, h) = normalized::compare_homes(&c.path, input);
                count += n;
                homes += h;
            }
        }
        eprintln!("prev: {count} tests, {homes} homes");
        assert!(count > 0 && homes > 0);
    });
}

#[path = "homes/reuse.rs"]
mod reuse;

#[test]
fn overwritten_copies() {
    onsa_diag::stack::run(|| {
        let (mut cases, errors) = case::collect_files(&case::repo_root(), &|p| p == "tests/host/overwrite_c.onsa");
        assert!(errors.is_empty(), "{errors:?}");
        let setup = cases.pop().unwrap().setup.unwrap();
        let mut loaded = onsa_driver::Loaded::from_input(setup.input).unwrap();
        let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
        assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
        let out = onsa_driver::build_analyzed(&loaded, &a, "host").unwrap();
        let m = &out.module;
        let bound = onsa_interp::with_homes(m);
        let (plain, alias) = (Interp::new(m), Interp::new(&bound));
        let id = |name| plain.fn_by_name(&format!("overwrite_c.{name}")).unwrap();
        for name in ["both", "mixed", "single", "step"] {
            let f = m.fn_(id(name));
            assert_eq!(f.no_fill, [local(f, "o")], "{name}");
            assert_eq!(f.reuse, None);
            assert!(!m.moves.iter().any(|site| site.fn_ == id(name)), "{name}");
        }
        let live = id("live");
        assert!(m.fn_(live).no_fill.is_empty());
        assert_eq!(m.moves.iter().filter(|site| site.fn_ == live).count(), 6);
        for it in [&plain, &alias] {
            for x in 0..=16 {
                let initial = if x == 0 { 8 } else { x };
                let expected = 4 * x + 4 + 4 * 8 + 2 * initial;
                let Value::U32(v) = it.call(id("run"), vec![Value::U32(x)]).unwrap() else { panic!() };
                assert_eq!(v, expected);
            }
        }
        assert_eq!(setup.test.host.len(), 2);
        for seq in &setup.test.host {
            let want = records(&plain, seq);
            assert!(!want.is_empty());
            assert_eq!(records(&alias, seq), want);
        }
        // §11.2 forbids source var in a flow. Write both elements
        // directly in the tick Core, preserving the delay's value.
        use onsa_core::{Bounds, Expr, ExprKind, Lit, Stmt, StmtKind, Types};
        let mut tick = m.clone();
        let f = &mut tick.fns[id("pipe.__tick").0 as usize];
        let body = &mut f.body.as_mut().unwrap().stmts;
        let StmtKind::Let(old, src) = body[0].kind.clone() else { panic!() };
        let span = src.span;
        for k in 0..2 {
            let index = Box::new(Expr::new(Types::U32, span, ExprKind::Lit(Lit::Int(k))));
            let dst = Place::Index(Box::new(Place::Local(old)), index.clone(), span, Bounds::Known);
            let read = ExprKind::Index { base: Box::new(src.clone()), index, bounds: Bounds::Known };
            let kind = StmtKind::Assign(dst, Expr::new(Types::U32, span, read));
            body.insert(1 + k as usize, Stmt { span, kind });
        }
        f.no_fill = vec![old];
        onsa_core::verify::verify_form(&tick, tick.form).unwrap();
        let changed = onsa_interp::with_homes(&tick);
        let flow = &setup.test.host[1];
        assert_eq!(records(&Interp::new(&changed), flow), records(&plain, flow));
        tick.fns[id("pipe.__tick").0 as usize].body.as_mut().unwrap().stmts.remove(2);
        assert_eq!(onsa_core::verify::verify_form(&tick, tick.form).unwrap_err().rule, onsa_core::Rule::V39);
        let run = host::run_target("host", &setup.test.host.iter().collect::<Vec<_>>(), &out);
        assert_eq!(run.results.len(), 2, "{run:?}");
        for seq in &run.results {
            assert!(matches!(seq.outcome, host::Outcome::Passed { compared } if compared > 0), "{run:?}");
        }
    });
}

#[path = "homes/fields.rs"]
mod fields;
