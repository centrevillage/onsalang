//! §5.1–5.4, §7, §12.7. The interpreter uses the logical locals. Compare
//! both paths of each function to one C program using the chosen storage.
use onsa_core::{Home, LocalId, Place};
use onsa_interp::{ArrayData, Interp, Value, new_slot};
use onsa_tests::{case, fragment, host, normalized};
use std::fmt::Write as _;

#[path = "homes/generated.rs"]
mod generated;
use generated::*;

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
    copy_results(&interp, &mut frag.test.host, Some(&alias));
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

/// §12.7, V-38. A tail of a choice may write the old state in place through the
/// reusable argument of its call only: another argument that reads the state
/// there overlaps the value made.
#[test]
fn arm_tail_overlap() {
    use onsa_core::{Expr, ExprKind, StmtKind};
    let text = r#"
struct S { buf: [U32; 64], row: [U32; 16] }
rt fn upd(s: S, v: [U32; 16]) -> S {
  var n = s
  n.buf[0] = v[0]
  n
}
pub flow f(x: U32 at sample) -> U32 at sample {
  let old: S = prev~(^line, S { buf: [0; 64], row: [1; 16] })
  let r = old.row
  let line = if x > 2 { old } else { upd(old, r) }
  line.buf[0] +% x
}
"#;
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", text)).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    let mut m = onsa_driver::lower_evaluated(&a, onsa_driver::Purpose::Check).unwrap();
    let i = m.fns.iter().position(|f| f.name == "t.f.__tick").unwrap();
    let f = &mut m.fns[i];
    let line = local(f, "line");
    assert!(!f.homes_of(line).is_empty(), "{}", onsa_core::dump_item(&m, "t.f.__tick"));
    let stmts = &mut f.body.as_mut().unwrap().stmts;
    let Some(StmtKind::Let(_, value)) =
        stmts.iter_mut().map(|s| &mut s.kind).find(|k| matches!(k, StmtKind::Let(l, _) if *l == line))
    else {
        panic!()
    };
    let mut calls = 0;
    onsa_core::owns::tails_mut(value, &mut |t| {
        if let ExprKind::Call { args, .. } = &mut t.kind {
            let (old, v) = (&args[0].expr, &args[1].expr);
            let row = ExprKind::Field { base: Box::new(old.clone()), index: 1 };
            args[1].expr = Expr::new(v.ty, v.span, row);
            calls += 1;
        }
    });
    assert_eq!(calls, 1);
    let err = onsa_core::verify::verify_form(&m, m.form).unwrap_err();
    assert_eq!((err.rule, err.message.as_str()), (onsa_core::Rule::V38, "overlap during construction"));
}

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

#[path = "homes/frames.rs"]
mod frames;
