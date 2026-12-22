//! §11.4, §11.6, §12.7. Compare partial writes to rebuilding every element.
use super::*;
use onsa_core::{Callee, ExprKind, Mode, walk};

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
                set_samples(seq, &want);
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
