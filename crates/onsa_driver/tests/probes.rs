//! §11.3–6, §11.9–11, §12.4, D-18, S-1524. Compare the two normalized modules.
use onsa_core::walk::{self, Child, Part, Role};
use onsa_core::*;
use onsa_driver::{Loaded, LowerError, ManifestTarget, PackageInput, Purpose, Spanned, TargetSettings};
use onsa_sema::clock::ClockStage;
use std::collections::HashMap;

const CASES: &str = r#"
use std.dsp.smooth
struct Pair { l: F32, r: F32 }
@export
pub flow root(x: F32 at sample) -> F32 at sample {
  let y = part~(x).when~(x > 0.0)
  y
}
flow part(x: F32 at sample) -> F32 at sample { let y = prev~(x)
  y + x }
flow stored(x: F32 at sample, p: F32 at param) -> F32 at sample {
  let k = p * p
  x * k
}
flow config(c: F32 at init) -> F32 at sample { let k = c * 2.0
  k }
flow constant(x: F32 at sample) -> F32 at sample { let two = 2.0
  x * two }
flow slow(x: F32 at (sample / 4)) -> F32 at sample { let y = prev~(x)
  y at sample }
flow burst(x: F32 at (sample * 2)) -> F32 at sample { x[0] + x[1] }
flow fast(x: F32 at param) -> F32 at sample {
  let y = part~(x).up~(2)
  burst~(y)
}
flow events(e: F32 at event) -> F32 at sample {
  let (a, b) = (prev~(e), e + 2.0)
  (a at sample) + (b at sample)
}
flow replicas(x: F32 at sample) -> F32 at sample {
  let xs = par i in 0 ..< 2 { part~(x + F32.from(i)) }
  xs[0] + xs[1]
}
flow record(x: F32 at sample) -> F32 at sample {
  let p = Pair { l: x, r: x + 1.0 }
  p.l + p.r
}
flow array(x: F32 at sample) -> F32 at sample {
  let xs = [x, x + 1.0]
  xs[0] + xs[1]
}
flow tuple(x: F32 at sample) -> F32 at sample { let t = (x, x)
  t.0 + t.1 }
flow specialized(p: F32 at param) -> F32 at sample { part~(p) + part~(1.0) }
flow standard(x: F32 at sample, p: F32 at param) -> F32 at sample { smooth~(x, p) }
"#;

fn analyze(src: &str) -> (onsa_driver::Analyzed, TargetSettings) {
    let mut loaded = Loaded::from_input(PackageInput::single_file("m.onsa", src)).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let target = ManifestTarget { kind: Spanned::new(onsa_driver::manifest::table::WASM.into()), ..Default::default() };
    (a, TargetSettings::from_manifest("test", &target).unwrap())
}

// After removing the stores, no reference to a removed field can remain,
// including a borrow, an alias, an inout argument or the home of a local.
fn check(parts: Parts, locals: &[Local], child: Child) {
    let each = &mut |c| check(parts, locals, c);
    match child {
        Child::Block(b, ..) => walk::block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => walk::stmt_children(s, each),
            Part::Value(e, r) => each(Child::Expr(e, walk::Eval::Always, r)),
        }),
        Child::Expr(e, ..) => {
            if let ExprKind::Field { base, index } = &e.kind {
                parts.field(base.ty, *index).expect("read of a probe");
            }
            walk::expr_children(e, each);
        }
        Child::Place(p, role) => {
            parts.place(locals, p).expect("use of a probe as a place");
            walk::place_children(p, role, each);
        }
    }
}

#[test]
fn probes_only_add_stores() {
    let (a, t) = analyze(CASES);
    // Select each declaration in turn so every shape is checked with stores.
    let mut covered = std::collections::HashSet::new();
    for (id, d) in a.analysis.own_defs() {
        if d.as_flow().is_some() {
            check_stores(&a, &t, id, &mut covered);
        }
    }
    assert!(covered.len() >= 18);
}

fn check_stores(
    a: &onsa_driver::Analyzed,
    t: &TargetSettings,
    id: onsa_sema::DefId,
    covered: &mut std::collections::HashSet<onsa_sema::FlowId>,
) {
    let lower = |on| onsa_driver::lower_evaluated(a, Purpose::Audition(t, id, on)).unwrap();
    let plain = lower(false);
    let mut saved = lower(true);
    assert!(plain.flows.iter().all(|fl| fl.probes.is_empty()));
    assert_eq!(saved.exports.flows.len(), 1);
    assert!(saved.flows.iter().any(|fl| fl.name == "std.dsp.smooth"));
    assert!(saved.flows.iter().any(|fl| !fl.fns.flow.is_decl()));
    let fast = saved.flows.iter().find(|fl| fl.name == "m.fast").unwrap();
    if fast.fns.flow.flow == id {
        let y = fast.probes.iter().find(|(signal, _)| signal.names == ["y"]).unwrap();
        let TypeDefKind::Struct { fields } = &saved.ty(fast.fns.state).kind else { panic!() };
        assert!(matches!(saved.tys.kind(fields[y.1.unwrap().0 as usize].1), TyKind::Array(_, 2)));
    }
    assert!(saved.flows.len() >= 18); // The other declarations, two specializations, std.
    assert_eq!(plain.flows.len(), saved.flows.len());
    let mut tail = HashMap::new();
    let mut expected = HashMap::new();
    for fl in &saved.flows {
        let f = &fl.fns;
        let plan = a.analysis.plan(f.flow).unwrap();
        let n = plan.fields.len();
        let count = plan.inputs.len() + plan.all_lets().iter().map(|l| l.locals.len()).sum::<usize>();
        if fl.probes.is_empty() {
            assert_ne!(f.flow, onsa_sema::FlowId::decl(id));
            let TypeDefKind::Struct { fields } = &saved.ty(f.state).kind else { panic!() };
            assert_eq!(fields.len(), n);
            continue;
        }
        covered.insert(f.flow);
        assert_eq!(fl.probes.len(), count);
        let TypeDefKind::Struct { fields } = &mut saved.types[f.state.0 as usize].kind else { panic!() };
        assert_eq!(fields.len(), n + 2 * count, "{}", fl.name);
        for (k, (signal, pair)) in fl.probes.iter().enumerate() {
            let (value, mark, _) = pair.unwrap();
            assert_eq!((value, mark), ((n + 2 * k) as u32, (n + 2 * k + 1) as u32));
            assert_eq!(fields[mark as usize].1, Types::BOOL);
            let binding = &plan.body.locals[signal.local.0 as usize];
            assert_eq!(signal.names, [binding.name.as_str()]);
            let stage =
                signal.port.filter(|(_, c)| c.burst()).map_or_else(|| plan.own_stage(signal.local), |(_, c)| c.stage());
            assert_eq!(signal.stage, stage);
            let writer = match signal.stage.map(|s| plan.run_stage(s)) {
                None | Some(ClockStage::Init) => f.init,
                Some(ClockStage::Param) => f.ctl,
                Some(ClockStage::SAMPLE) => f.tick,
                Some(s) => f.stages.iter().chain(&f.events).find(|x| x.0 == s).unwrap().1,
            };
            expected.insert((f.state, mark), vec![(f.init, Some(false)), (writer, Some(true))]);
            expected.insert((f.state, value), vec![(writer, None)]);
        }
        fields.truncate(n);
        tail.insert(f.state, n as u32);
    }
    let parts = Parts { tys: &saved.tys, types: &saved.types };
    let mut actual = HashMap::new();
    for (i, f) in saved.fns.iter_mut().enumerate() {
        let Some(b) = &mut f.body else { continue };
        let fid = FnId(i as u32);
        b.stmts.retain(|s| {
            if let StmtKind::Assign(Place::Field(base, j), rhs) = &s.kind
                && let Place::Local(l) = **base
                && let TyKind::Struct(id) = saved.tys.kind(f.locals[l.0 as usize].ty)
                && let Some(start) = tail.get(id)
                && j >= start
            {
                check(parts, &f.locals, Child::Expr(rhs, walk::Eval::Always, Role::Read));
                let bit = if (j - start) % 2 == 1 {
                    let ExprKind::Lit(Lit::Bool(bit)) = rhs.kind else { panic!("expected computed mark") };
                    Some(bit)
                } else {
                    None
                };
                actual.entry((*id, *j)).or_insert_with(Vec::new).push((fid, bit));
                return false;
            }
            true
        });
        for home in &f.homes {
            parts.place(&f.locals, &home.at).expect("a local stored in a probe");
        }
        check(parts, &f.locals, Child::Block(b, walk::Scope::Opens, walk::Eval::Always));
    }
    assert!(!expected.is_empty());
    for (key, writes) in &mut expected {
        writes.sort_by_key(|(f, _)| f.0);
        assert_eq!(actual.get(key), Some(&*writes), "{key:?}");
    }
    assert_eq!(actual.len(), expected.len());
    assert_eq!(dump(&plain), dump(&saved));
}

// Signals at the threshold of S-1540 are kept: enough of them still exceed the limit.
#[test]
fn probe_limits() {
    let (a, mut t) = analyze(
        "flow g(x: F32 at sample) -> F32 at sample {
      let xs = [x; 16384]
      xs[0]
    }
    @export
    pub flow f(x: F32 at sample) -> F32 at sample { (par i in 0 ..< 70000 { g~(x) })[0] }",
    );
    let lower =
        |t: &TargetSettings, on| onsa_driver::lower_evaluated(&a, Purpose::Audition(t, a.analysis.exports[0], on));
    lower(&t, false).unwrap();
    let Err(LowerError::Diagnostics(ds)) = lower(&t, true) else { panic!() };
    let d = ds.iter().find(|d| d.code == onsa_diag::Code::E0409).unwrap();
    assert!(d.notes.iter().any(|n| n.message.contains("par_0")), "{d:?}");
    assert!(d.notes.iter().all(|n| !n.message.contains("_probe_")));
    t.bulk = true;
    assert!(matches!(lower(&t, true), Err(LowerError::Internal(_))));
}

// S-1540: a signal of more leaves than the threshold has a reason and no field.
#[test]
fn probe_large() {
    let src = "@export\npub flow f(x: F32 at sample) -> F32 at sample {
  let big = prev~([x; 16385])
  let edge = prev~([x; 16384])
  big[0] + edge[0]
}";
    let mut loaded = Loaded::from_input(PackageInput::single_file("m.onsa", src)).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    let build = |on| {
        let out = onsa_driver::audition_with_probes(&loaded, &a, "f", onsa_driver::AuditionForm::Wasm, on).unwrap();
        onsa_driver::flow_plan::with_probes(&a, &out.module, out.plan.flows[0].flow, Some(&loaded.sources)).unwrap()
    };
    let (plain, _) = build(false);
    let (saved, table) = build(true);
    let json = serde_json::to_value(&table).unwrap();
    let signal =
        |name: &str| json[0]["signals"].as_array().unwrap().iter().find(|s| s["names"][0] == name).unwrap().clone();
    assert_eq!(signal("big")["reason"], "large");
    assert!(signal("big").get("offset").is_none());
    assert_eq!(signal("edge")["size"], 65536);
    let grown = saved.bodies[0].fast - plain.bodies[0].fast;
    assert!((65536..65536 + 1024).contains(&grown), "{grown}");
    let e = onsa_driver::flow_plan::probes::resolve(&table, "big.5").unwrap_err().to_string();
    assert!(e.contains("not retained") && e.contains("large") && !e.contains("available"), "{e}");
    assert!(onsa_driver::flow_plan::probes::resolve(&table, "edge.5").is_ok());
}

// A shared child grows even in unselected parents. Only the selected
// parent's replicas have to fit with the saved signals (S-1524).
#[test]
fn probe_shared_child_limit() {
    let (a, t) = analyze(
        "@export
pub flow f(x: F32 at sample) -> F32 at sample { x }
@export
pub flow big(x: F32 at sample) -> F32 at sample {
  (par i in 0 ..< 200000000 { f~(x) })[0]
}",
    );
    let lower = |i, on| onsa_driver::lower_evaluated(&a, Purpose::Audition(&t, a.analysis.exports[i], on));
    lower(1, false).unwrap();
    lower(0, true).unwrap();
    assert!(
        matches!(lower(1, true), Err(LowerError::Diagnostics(ds)) if ds.iter().any(|d| d.code == onsa_diag::Code::E0409))
    );
}

#[test]
fn shared_param_hoist_keeps_per_replica_init_probes() {
    use onsa_driver::flow_plan::probes::resolve;
    let src = "pub flow f(x: I32 at sample, k: I32 at init, p: I32 at param) -> I32 at sample {
  let ys = par i in 0 ..< 2 {
    x + (({ let a = k + 1
            let b = a + p
            b }) * 3)
  }
  ys[0] + ys[1]
}";
    let mut loaded = Loaded::from_input(PackageInput::single_file("m.onsa", src)).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    let out = onsa_driver::audition_with_probes(&loaded, &a, "f", onsa_driver::AuditionForm::Wasm, true).unwrap();
    let (_, table) =
        onsa_driver::flow_plan::with_probes(&a, &out.module, out.plan.flows[0].flow, Some(&loaded.sources)).unwrap();
    for (name, step) in [("a", 1), ("b", 0)] {
        let first = resolve(&table, &format!("ys.par_0.0.{name}")).unwrap();
        let second = resolve(&table, &format!("ys.par_0.1.{name}")).unwrap();
        assert_eq!(second.offset, first.offset + 4 * step, "{name}");
        assert_eq!(second.mark, first.mark + step, "{name}");
    }
}

#[test]
fn inner_let_probe_replicas() {
    use onsa_driver::flow_plan::probes::resolve;
    let src = "pub flow f(x: F32 at sample) -> F32 at sample {
  let o = par i in 0 ..< 3 {
    let v = par j in 0 ..< 2 {
      let t = [x; 6000]
      let y = t[1] + x
      y
    }
    v[0]
  }
  o[1]
}";
    let mut loaded = Loaded::from_input(PackageInput::single_file("m.onsa", src)).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    let out = onsa_driver::audition_with_probes(&loaded, &a, "f", onsa_driver::AuditionForm::Wasm, true).unwrap();
    let (_, table) =
        onsa_driver::flow_plan::with_probes(&a, &out.module, out.plan.flows[0].flow, Some(&loaded.sources)).unwrap();
    let first = resolve(&table, "o.par_0.0.v.par_0.0.y").unwrap();
    for i in 0..3 {
        for j in 0..2 {
            let path = format!("o.par_0.{i}.v.par_0.{j}");
            let y = resolve(&table, &format!("{path}.y")).unwrap();
            assert_eq!(y.mark, first.mark + i * 2 + j);
            assert_eq!(y.offset, first.offset + 4 * (i * 2 + j));
            let e = resolve(&table, &format!("{path}.t.1")).unwrap_err().to_string();
            assert!(e.contains("not retained") && e.contains("large"), "{e}");
        }
    }
    let e = resolve(&table, "o.par_0.v.par_0").unwrap_err().to_string();
    assert!(e.contains("unknown signal"), "{e}");
}
