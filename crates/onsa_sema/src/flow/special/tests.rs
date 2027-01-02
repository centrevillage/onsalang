//! Rebuild each case's flow plans without walking the clocks (§11.3–§11.11).

use super::*;
use crate::package_tree;
use std::path::Path;

fn same(old: &FlowInfo, new: &FlowInfo, path: &Path, name: &str) {
    macro_rules! compare {
        ($($field:ident),+) => {
            $(assert_eq!(old.$field, new.$field, "{} {name} {}", path.display(), stringify!($field));)+
        };
    }
    compare!(clocks, lets, nodes, hoists, hoisted, checks, konsts, fields, places, default_pars, sample_rate_at);
    compare!(eval_at, time_at, work, late, back, stages, time, out_stage, read_at);
    compare!(aliases, saved, events, emit, burst, out_per_frame, unticked, complete);
}

fn check(path: &Path, files: &[(String, String)]) -> (usize, usize) {
    if !files.iter().any(|(_, text)| text.contains("flow")) {
        return (0, 0);
    }
    let files: Vec<_> = files.iter().map(|(name, text)| (name.as_str(), text.as_str())).collect();
    let pkg = crate::tests::pkg(&files);
    let mut a = Specialization::Off.with(|| crate::tests::analyze(&pkg));
    let mut rebuilt = Vec::new();
    for (id, original) in crate::tests::own_plans(&a) {
        if !original.planned() {
            continue;
        }
        let module = crate::module_of_def(&pkg, &a, id.flow).unwrap();
        let mut f = original.for_plan();
        for l in f.lets.all_mut() {
            l.stage = Clock::Error;
            l.state = false;
        }
        for n in &mut f.nodes {
            n.saved.clear();
            n.late.clear();
            n.entries.clear();
            n.field = None;
            n.read = Read::Run;
            if let PlanKind::Par { fields, .. } = &mut n.kind {
                fields.clear();
            }
        }
        let diag = build(&a, id.flow, module, &mut f, None, None);
        assert!(diag.is_none(), "{} {diag:?}", path.display());
        rebuilt.push((id, f));
    }
    // The callees already have their final tables. Close each fresh plan
    // with those callees, without rechecking the declaration paths (E0808).
    let mut original_diags = std::mem::take(&mut a.diagnostics);
    plan::entries::reclose(&pkg, &mut a, &mut rebuilt);
    assert!(a.diagnostics.is_empty(), "{} {:?}", path.display(), a.diagnostics);
    for (id, new) in &rebuilt {
        same(a.plan(*id).unwrap(), new, path, &a.def(id.flow).name);
    }
    // S-1513: only specialization reads the second sample input of add at param.
    if path.ends_with("negative/flow_inner_let_faster_statement.onsa") {
        let m = &pkg.modules[0];
        let arg = m.text.find("add~(x, {").unwrap();
        let stmt = "let _ = 100 / x";
        let start = (arg + m.text[arg..].find(stmt).unwrap()) as u32;
        let span = Span::new(m.file, start, start + stmt.len() as u32);
        original_diags.push(Reason::Later.at(span).diagnostic(span));
    }
    let enabled = specialized(&pkg);
    assert_eq!(enabled.diagnostics, original_diags, "{}", path.display());
    (rebuilt.len(), groups(&enabled) as usize)
}

#[test]
fn rebuilding_from_recorded_clocks_gives_the_same_plan() {
    onsa_diag::stack::run(|| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests");
        let mut todo = vec![root.clone()];
        let mut counts = (0, 0);
        let mut add = |(n, m)| {
            counts.0 += n;
            counts.1 += m;
        };
        while let Some(path) = todo.pop() {
            if path.is_dir() && !package_tree::has_manifest(&path).unwrap() {
                for entry in std::fs::read_dir(&path).unwrap() {
                    let p = entry.unwrap().path();
                    if path != root || !matches!(p.file_name().unwrap().to_str(), Some("fuzz" | "review-phase1")) {
                        todo.push(p);
                    }
                }
            } else if path.is_dir() {
                let files = package_tree::onsa_files(&path).unwrap().into_iter().map(|p| {
                    let name = p.with_extension("").to_str().unwrap().replace('/', ".");
                    (name, std::fs::read_to_string(path.join(p)).unwrap())
                });
                add(check(&path, &files.collect::<Vec<_>>()));
            } else if path.extension().is_some_and(|x| x == "onsa") {
                add(check(&path, &[("main".into(), std::fs::read_to_string(&path).unwrap())]));
            }
        }
        let (plans, groups) = counts;
        eprintln!("{plans} flow plans compared, {groups} specializations");
        assert!(groups > 0);
        assert!(plans >= 100);
    });
}

fn specialized(pkg: &Package) -> Analysis {
    crate::tests::analyze(pkg)
}

fn analyze(src: &str) -> Analysis {
    let p = crate::tests::pkg(&[("main", src)]);
    assert!(p.modules[0].parsed.diagnostics.is_empty());
    specialized(&p)
}

fn good(src: &str) -> Analysis {
    let a = analyze(src);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    a
}

fn groups(a: &Analysis) -> u32 {
    a.flows.instance_count() - a.start.specials
}

fn decl(a: &Analysis, name: &str) -> FlowId {
    FlowId::decl(crate::tests::own_def(a, name))
}

fn calls(f: &FlowInfo) -> Vec<FlowId> {
    f.nodes
        .iter()
        .filter_map(|n| match n.kind {
            PlanKind::Instance { callee, .. } => Some(callee),
            _ => None,
        })
        .collect()
}

#[test]
fn nested_requests_follow_declarations_then_calls() {
    let src = "flow leaf(x: F32 at sample) -> F32 at sample { x }
flow mid(x: F32 at sample) -> F32 at sample { leaf~(x) }
pub flow z(p: F32 at param) -> F32 at sample { mid~(p) + mid~(1.0) }
pub flow a() -> F32 at sample { mid~(2.0) }";
    for _ in 0..4 {
        let a = good(src);
        let plan = |id| a.plan(id).unwrap();
        let mid = calls(plan(decl(&a, "z")));
        assert_eq!(mid[0].at - a.start.specials, 1);
        assert_eq!(mid[1].at - a.start.specials, 2);
        assert_eq!(calls(plan(decl(&a, "a"))), [mid[1]]);
        assert_eq!(crate::tests::own_plans(&a).count(), 4);
        assert_eq!(groups(&a), 4);
        for (k, stage) in [Clock::Param, Clock::Init].into_iter().enumerate() {
            let leaf = calls(plan(mid[k]))[0];
            assert_eq!(leaf.at - a.start.specials, k as u32 + 3);
            let p = plan(leaf);
            assert_eq!(p.clocks.local_stage(p.inputs[0]), Some(stage));
            let arg = plan(mid[k]).nodes[0].args[0];
            assert_eq!((arg.at, arg.stage), (stage, None));
            let d = plan(FlowId::decl(mid[k].flow));
            let f = plan(mid[k]);
            assert!(Arc::ptr_eq(&f.decl, &d.decl) && Arc::ptr_eq(&f.edges, &d.edges));
            assert!(Arc::ptr_eq(&f.clocks.exprs, &d.clocks.exprs) && Arc::ptr_eq(&f.clocks.locals, &d.clocks.locals));
            assert!(Arc::ptr_eq(&f.nodes[0].shape, &d.nodes[0].shape));
        }
    }
}

#[test]
fn names_and_one_group_for_all_replicas() {
    let a = good(
        "flow resonator(x: F32 at sample, f: F32 at sample, bw: F32 at param) -> F32 at sample { x * f * bw }
pub flow top(x: F32 at sample, p: F32 at param) -> [F32; 2] at sample {
  par i in 0..<2 { resonator~(x, p, F32.from(i)) }
}",
    );
    let id = calls(a.plan(decl(&a, "top")).unwrap())[0];
    assert_eq!(groups(&a), 1);
    assert_eq!(a.plan_name(id, "main.resonator"), "main.resonator.__at_xpi");
    assert_eq!(a.state_name(id, "resonator"), "resonator.State[f: param, bw: init]");
    let d = FlowId::decl(id.flow);
    assert_eq!(a.plan_name(d, "resonator"), "resonator");
    assert_eq!(a.state_name(d, "resonator"), "resonator.State");
}

#[test]
fn param_at_param_and_fast_port_keep_the_declaration() {
    let a = good(
        "flow same(x: F32 at param) -> F32 at sample { x }
flow pair(x: F32 at (sample * 2)) -> F32 at sample { x[0] }
pub flow top(p: F32 at param) -> F32 at sample { same~(p) + pair~(p) }",
    );
    let f = a.plan(decl(&a, "top")).unwrap();
    assert_eq!(calls(f), [decl(&a, "same"), decl(&a, "pair")]);
    assert_eq!(groups(&a), 0);
}

#[test]
fn rereading_clears_the_stage_moved_by_when() {
    let src = "flow g(x: F32 at (sample / 2)) -> F32 at sample { x at sample }
pub flow top(p: F32 at param, c: Bool at sample) -> F32 at sample {
  g~(p).reset_if~(c).when~(c)
}";
    let pkg = crate::tests::pkg(&[("main", src)]);
    let arg = |a: &Analysis| a.plan(decl(a, "top")).unwrap().nodes[0].args[0];
    let d = Specialization::Off.with(|| crate::tests::analyze(&pkg));
    assert!(d.diagnostics.is_empty());
    assert_eq!(arg(&d).stage, Some(ClockStage::SAMPLE));
    let r = arg(&good(src));
    assert_eq!((r.at, r.stage), (Clock::Param, None));
}

#[test]
fn unticked_declaration_discards_other_groups() {
    let a = analyze(
        "flow fwd(e: U32 at event) -> U32 at event { Some(e) }
flow g(x: F32 at sample) -> F32 at sample { x }
pub flow top() -> U32 at sample {
  let d = fwd~(prev~(^d))
  d at sample
}
pub flow other(p: F32 at param) -> F32 at sample { g~(p) }",
    );
    assert_eq!(a.diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(), [Code::E0815]);
    assert_eq!(groups(&a), 0);
    assert_eq!(calls(a.plan(decl(&a, "other")).unwrap()), [decl(&a, "g")]);
}

#[test]
fn group_limit_allows_the_last_group_and_reuses_it() {
    let src = "flow z(x: F32 at sample) -> F32 at sample { x }
flow a(x: F32 at sample) -> F32 at sample { x }
pub flow top(p: F32 at param) -> F32 at sample { a~(p) + a~(p) + z~(p) }";
    let pkg = crate::tests::pkg(&[("main", src)]);
    let a = Specialization::Off.with(|| crate::tests::analyze(&pkg));
    assert!(a.diagnostics.is_empty());
    let f = a.plan(decl(&a, "top")).unwrap();
    let check = |limit| Requests::default().calls(&a, decl(&a, "top"), &mut f.clone(), limit);
    assert_eq!(check(2), None);
    let d = check(1).unwrap();
    assert_eq!((d.code, d.span), (Code::E0423, f.nodes[2].span));
    // Equal counts select the earlier declaration, even when called last.
    assert_eq!(d.notes.last().unwrap().span, Some(a.def(decl(&a, "z").flow).name_span));
}

#[test]
fn no_feedback_argument() {
    let a = analyze(
        "flow g(x: F32 at sample) -> F32 at sample { x }
pub flow top(p: F32 at param) -> F32 at sample {
  let x = g~(^v)
  let v = p at sample
  x
}",
    );
    assert!(a.diagnostics.iter().any(|d| d.code == Code::E0801));
    assert_eq!(groups(&a), 0);
}

#[test]
fn limit_counts_the_declared_slow_tick() {
    let a = analyze(
        r#"flow d(c: F32 at (sample / 1048576)) -> F32 at sample {
  c at sample
}

flow cw(g: F32 at param) -> F32 at sample {
  d~(g)
}

pub flow top(p: F32 at param) -> F32 at sample {
  cw~(p).down~(4096) at sample
}
"#,
    );
    assert_eq!(a.diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(), [Code::E0808]);
    let id = calls(a.plan(decl(&a, "cw")).unwrap())[0];
    assert!(a.plan(id).unwrap().stages.is_empty());
    assert_eq!(a.plan(FlowId::decl(id.flow)).unwrap().stages, [ClockStage::Tick(Ratio(-20))]);
}

#[test]
fn stages_fields_and_entries_of_the_eight_pairs() {
    let a = good(
        r#"flow cnt() -> F32 at sample {
  let n = prev~(^n) + 1.0
  n
}

flow acc(e: U32 at event) -> U32 at sample {
  let n = prev~(^n) + e
  n
}

// 1: a condition that reads the input is chosen at the declared clock
flow p1(x: F32 at sample, n: I32 at sample) -> F32 at sample {
  if n != 0 { x * F32.from(100 / (n - 1)) } else { x }
}

pub flow e1a(x: F32 at sample, n: I32 at param) -> F32 at sample {
  p1~(x, n)
}

pub flow e1b(x: F32 at sample, n: I32 at param) -> F32 at sample {
  if (n != 0) at sample { x * F32.from(100 / (n - 1)) } else { x }
}

// 2: an event value mixed with the input stays an expression of sample
flow p2(m: U32 at event, g: U32 at sample) -> U32 at sample {
  let v = m + g
  v
}

pub flow e2a(m: U32 at event, g: U32 at param) -> U32 at sample {
  p2~(m, g)
}

pub flow e2b(m: U32 at event, g: U32 at param) -> U32 at sample {
  let v = m + (g at sample)
  v
}

// 3: the loop ticks at the declared clock
flow p3(c: U32 at (sample / 4)) -> U32 at sample {
  let n = prev~(^n) + c
  n at sample
}

pub flow e3a(p: U32 at param) -> U32 at sample {
  p3~(p)
}

pub flow e3b(p: U32 at param) -> U32 at sample {
  let n = prev~(^n) + (p at (sample / 4))
  n at sample
}

// 4: sample_tick() takes the declared clock
flow p4(c: U32 at (sample / 4)) -> U32 at sample {
  let t = sample_tick() + c
  t at sample
}

pub flow e4a(p: U32 at param) -> U32 at sample {
  p4~(p)
}

pub flow e4b(p: U32 at param) -> U32 at sample {
  let t = sample_tick() + (p at (sample / 4))
  t at sample
}

// 5: the output of events ticks at the declared clock
flow p5(c: U32 at (sample / 4)) -> U32 at event {
  Some(c)
}

flow d5(p: U32 at param) -> U32 at event {
  Some(p at (sample / 4))
}

pub flow e5a(p: U32 at param) -> U32 at sample {
  acc~(p5~(p))
}

pub flow e5b(p: U32 at param) -> U32 at sample {
  acc~(d5~(p))
}

// 6: the tick of the condition of reset_if~ is the declared clock
flow p6(r: Bool at (sample / 4)) -> F32 at sample {
  cnt~().reset_if~(r)
}

pub flow e6a(p: Bool at param) -> F32 at sample {
  p6~(p)
}

pub flow e6b(p: Bool at param) -> F32 at sample {
  cnt~().reset_if~(p at (sample / 4))
}

// 7: reset_if~ and when~ outside the part leave the values of param alone
flow p7(x: F32 at sample, g: F32 at sample) -> F32 at sample {
  prev~(x) * (g * 2.0)
}

flow q7(x: F32 at sample, g: F32 at param) -> F32 at sample {
  prev~(x) * (g * 2.0)
}

pub flow e7a(x: F32 at sample, g: F32 at param, r: Bool at sample, c: Bool at sample) -> F32 at sample {
  p7~(x, g).reset_if~(r).when~(c)
}

pub flow e7b(x: F32 at sample, g: F32 at param, r: Bool at sample, c: Bool at sample) -> F32 at sample {
  q7~(x, g).reset_if~(r).when~(c)
}

// 8: a condition inside a border is gathered by the declared clock (S-1421 (2))
flow p8(c: Bool at sample) -> F32 at sample {
  cnt~().when~(c).up~(2).down~(2)
}

pub flow e8a(p: Bool at param) -> F32 at sample {
  p8~(p)
}

pub flow e8s(p: Bool at param, z: Bool at sample) -> F32 at sample {
  p8~(p || z)
}

pub flow e8d(p: Bool at param) -> F32 at sample {
  cnt~().when~(p at sample).up~(2).down~(2)
}

flow twin1(x: F32 at sample, arg: I32 at param) -> F32 at sample {
  let n = arg at sample
  if n != 0 { x * F32.from(100 / (n - 1)) } else { x }
}

flow twin2(m: U32 at event, arg: U32 at param) -> U32 at sample {
  let g = arg at sample
  let v = m + g
  v
}

flow twin3(arg: U32 at param) -> U32 at sample {
  let c = arg at (sample / 4)
  let n = prev~(^n) + c
  n at sample
}

flow twin4(arg: U32 at param) -> U32 at sample {
  let c = arg at (sample / 4)
  let t = sample_tick() + c
  t at sample
}

flow twin5(arg: U32 at param) -> U32 at event {
  let c = arg at (sample / 4)
  Some(c)
}

flow twin6(arg: Bool at param) -> F32 at sample {
  let r = arg at (sample / 4)
  cnt~().reset_if~(r)
}

flow twin7(x: F32 at sample, arg: F32 at param) -> F32 at sample {
  let g = arg at sample
  prev~(x) * (g * 2.0)
}

flow twin8(arg: Bool at param) -> F32 at sample {
  let c = arg at sample
  cnt~().when~(c).up~(2).down~(2)
}
"#,
    );
    let plan = |name: &str| a.plan(decl(&a, name)).unwrap();
    for i in 1..=8 {
        let d = decl(&a, &format!("p{i}"));
        let caller = plan(&format!("e{i}a"));
        let id = calls(caller).into_iter().find(|k| k.flow == d.flow).unwrap();
        assert_ne!(id, d);
        let f = a.plan(id).unwrap();
        let t = plan(&format!("twin{i}"));
        let local = *f.inputs.last().unwrap();
        assert_eq!(f.clocks.local_stage(local), Some(Clock::Param));
        assert_eq!(t.let_at(0).stage, Clock::Param);
        assert_eq!(f.clocks.locals[&local], t.let_at(0).clock);
        assert_eq!(f.stages, t.stages);
        assert_eq!(f.time, t.time);
        assert_eq!(f.out_stage, t.out_stage);
        assert_eq!(f.emit, t.emit);
        assert_eq!(f.nodes.len(), t.nodes.len());
        let other = plan(&format!("e{i}{}", if i == 8 { "s" } else { "b" }));
        if i == 8 {
            // S-1421 (2): unlike the twin and e8d, both calls gather c.
            assert_eq!(calls(other), [d]);
            let gathers = |p: &FlowInfo| p.fields.iter().any(|x| matches!(x.of, FieldOf::Node(_, Part::Gather { .. })));
            assert!(gathers(f) && gathers(a.plan(d).unwrap()));
            assert!(!gathers(t) && !gathers(plan("e8d")));
            assert_eq!(caller.nodes[0].entries, other.nodes[0].entries);
            assert_eq!(f.nodes[0].entries, a.plan(d).unwrap().nodes[0].entries);
            assert_ne!(f.nodes[0].entries, t.nodes[0].entries);
            assert_eq!(t.nodes[0].entries, plan("e8d").nodes[0].entries);
            continue;
        }
        // The twin's first let stands for the last input. Remaining locals
        // have one higher id. The fields still have the same names.
        assert_eq!(
            f.fields.iter().map(|x| &x.name).collect::<Vec<_>>(),
            t.fields.iter().map(|x| &x.name).collect::<Vec<_>>(),
            "p{i}"
        );
        assert_eq!(f.all_lets().len() + 1, t.all_lets().len());
        for (l, r) in f.all_lets().iter().zip(&t.all_lets()[1..]) {
            assert_eq!((l.clock, l.stage, l.state), (r.clock, r.stage, r.state));
        }
        for (l, r) in f.nodes.iter().zip(&t.nodes) {
            assert_eq!((&l.entries, &l.read), (&r.entries, &r.read));
        }
        let direct = match i {
            5 => plan("d5"),
            7 => plan("q7"),
            _ => other,
        };
        // The direct forms may rename the last input, but keep its position.
        let fields = |p: &FlowInfo| p.fields.iter().map(|x| x.of).collect::<Vec<_>>();
        assert_eq!(fields(f), fields(direct), "direct p{i}");
        if matches!(i, 5 | 7) {
            assert_eq!(fields(caller), fields(other));
            assert_eq!(caller.nodes.len(), other.nodes.len());
            for (l, r) in caller.nodes.iter().zip(&other.nodes) {
                assert_eq!(l.entries, r.entries);
            }
        }
        let hoists = |p: &FlowInfo| p.hoists.iter().map(|h| h.stage).collect::<Vec<_>>();
        assert_eq!(hoists(f), hoists(t));
        assert_eq!(hoists(f), hoists(direct));
        assert_eq!(f.stages, direct.stages);
        assert_eq!(f.time, direct.time);
        assert_eq!(f.nodes.len(), direct.nodes.len());
        for (l, r) in f.nodes.iter().zip(&direct.nodes) {
            assert_eq!(l.entries, r.entries);
        }
    }
}

#[test]
fn gathered_and_array_inputs_keep_their_declared_stage() {
    let a = good(
        "flow g(x: F32 at sample, y: F32 at (sample / 2)) -> F32 at sample { x + (y at sample) }
flow pair(x: F32 at (sample * 2)) -> F32 at sample { x[0] }
pub flow top(p: F32 at param) -> F32 at sample {
  g~(p, p).up~(2).down~(2) + (pair~(p).down~(2) at sample)
}",
    );
    let f = a.plan(decl(&a, "top")).unwrap();
    let ids = calls(f);
    assert_eq!(a.plan_name(ids[0], "g"), "g.__at_xp");
    assert_eq!(ids[1], decl(&a, "pair"));
    assert_eq!(f.nodes[0].args[0].at, Clock::SAMPLE);
    assert_eq!(f.nodes[0].args[1].at, Clock::Param);
    assert!(f.nodes[0].ring_of(0, Port::Input(0)).is_some());
}

#[test]
fn entire_argument_and_rebased_sample() {
    let a = good(
        "flow g(x: F32 at sample) -> F32 at sample { x }
flow pair(x: F32 at (sample * 2)) -> F32 at sample { x[0] }
pub flow top(p: F32 at param, c: Bool at sample) -> F32 at sample {
  pair~(g~(p).up~(2)) + g~(if c { p } else { 1.0 })
}",
    );
    let f = a.plan(decl(&a, "top")).unwrap();
    assert_eq!(groups(&a), 1);
    assert_eq!(calls(f).last(), Some(&decl(&a, "g")));
    let arg = f.nodes[1].args[0];
    assert_eq!((arg.at, arg.stage), (Clock::Param, None));
}

impl Analysis {
    /// Plans and declaration paths up to the two given table lengths.
    pub(crate) fn plans_text(&self, n: usize, groups: u32) -> String {
        let decls: BTreeMap<_, _> = self.flows.plans.read_all().filter(|(d, _)| (d.0 as usize) < n).collect();
        let paths: BTreeMap<_, _> = self.flows.paths.iter().filter(|(d, _)| (d.0 as usize) < n).collect();
        assert!(decls.keys().eq(paths.keys()));
        let specials: Vec<_> =
            self.flows.specials[..groups as usize].iter().map(|(id, s)| (id, s, self.plan(*id).unwrap())).collect();
        format!("{:?}", (decls, paths, specials))
    }
}

fn pending(pkg: &Package, f: &FlowInfo) -> Option<Reason> {
    pending_inner(&pkg.modules[0].parsed.ast, f, &[], HashMap::default(), &HashMap::default(), None).map(
        |(span, cause)| {
            let d = cause.diagnostic(span);
            assert_eq!(d.notes.is_empty(), cause.reason == Reason::Unplaced);
            cause.reason
        },
    )
}

#[test]
fn inner_placements_need_one_record_and_only_reads_at_that_stage() {
    let pkg = crate::tests::pkg(&[(
        "main",
        "flow f(x: F32 at sample, p: F32 at param) -> F32 at sample {
  let z = prev~(x)
  if x > z {
    let y = p * p
    let _ = x + y
    y + y
  } else { z }
}",
    )]);
    let a = specialized(&pkg);
    assert!(a.diagnostics.is_empty());
    let mut f = a.plan(decl(&a, "f")).unwrap().clone();
    assert!(pending(&pkg, &f).is_none());
    let y = f.let_at(1).locals[0];
    assert_eq!(f.own_stage(y), Some(ClockStage::SAMPLE));
    assert!(!f.let_at(1).state);
    f.read_at.get_mut(&y).unwrap().insert(ClockStage::Param);
    assert_eq!(pending(&pkg, &f), Some(Reason::Unplaced));
    f.read_at.get_mut(&y).unwrap().remove(&ClockStage::Param);
    // Isolate the work checks from the earlier reasons on the same root.
    let e = f.let_at(1).init;
    f.work.insert((f.work_root(1) as u32, ClockStage::Param));
    assert_eq!(pending(&pkg, &f), Some(Reason::Unplaced));
    f.checks.insert(e, ClockStage::Param);
    assert_eq!(pending(&pkg, &f), None);
    f.late.insert(e);
    assert_eq!(pending(&pkg, &f), None);
    f.checks.insert(e, ClockStage::SAMPLE);
    assert_eq!(pending(&pkg, &f), Some(Reason::UnsupportedStage));
    f.late.remove(&e);
    f.checks.remove(&e);
    f.work.clear();
    assert_eq!(pending(&pkg, &f), None);
    let key = (f.let_at(2).init, reads::UseId::Position);
    f.positions.insert(key, None);
    assert_eq!(pending(&pkg, &f), Some(Reason::Unplaced));
    f.positions.remove(&key);
    assert_eq!(pending(&pkg, &f), Some(Reason::Unplaced));
}

#[test]
fn inner_let_discard_after_the_binding_waits() {
    for (rhs, value) in [("100 / p", "a"), ("x + x", "p"), ("m + 1", "p")] {
        let a = analyze(&format!(
            "pub flow f(x: I32 at sample, p: I32 at param, a: I32 at init, m: I32 at event) -> I32 at sample {{
  let o = {{
    let _ = {rhs}
    {value}
  }}
  o + x
}}"
        ));
        assert!(
            matches!(&a.diagnostics[..], [d] if d.feature == Some(Feature::InnerLet)),
            "{rhs}: {:?}",
            a.diagnostics
        );
    }
}

fn later_statement(src: &str, first: &str) {
    let a = analyze(src);
    assert!(
        matches!(&a.diagnostics[..], [d] if d.code == Code::E0200 && d.feature == Some(Feature::InnerLet)
            && d.span.text_in(src).starts_with(first)),
        "{src}: {:?}",
        a.diagnostics
    );
}

#[test]
fn inner_let_later_than_the_value_unit() {
    let head = "flow ev(y: I32 at event) -> I32 at sample { y }
flow id(y: I32 at sample) -> I32 at sample { y }
pub flow f(x: I32 at sample, p: I32 at param, k: I32 at init, m: I32 at event) -> I32 at sample";
    for body in [
        "let g = if p > 0 { let _ = 100 / x\n p } else { 1 }\n x + g",
        "let g = { let _ = 100 / k\n 2 }\n x + g",
        "x + (if p > 0 { let _ = id~(x)\n 1 } else { 2 })",
        "let ys = par i in 0 ..< 2 { x + (({ let a = p+1\n let _ = x/a\n a }) * 3) }\n ys[0]+ys[1]",
        "prev~(x, { let _ = 100 / p\n k })",
        "delay~(x, 4, { let _ = 100 / k\n 3 })",
        "let g = if ((p > 0) at (sample / 2)) { let _ = 100/x\n 1 } else { 0 }\n g at sample",
        "let t = (m,m)\n let g = match t { v => { let _ = x+v.0\n v.1 } }\n g+x",
        "ev~(if m > 0 { let _ = k\n m } else { 0 })",
        "id~(if k > 0 { let _ = x+1\n k } else { 0 })",
        "prev~(x).when~(if p > 0 { let _ = 100/x\n true } else { false })",
    ] {
        later_statement(&format!("{head} {{ {body} }}"), "let _");
    }
    later_statement(
        "pub flow f(x: I32 at sample, k: I32 at init) -> F32 at sample {
  vdelay~(F32.from(x), { let _ = 100/k\n 1.0 }, 8)
}",
        "let _",
    );
    let chain = "let g = if k > 0 { let a = k+1\n let b = p+1\n let _ = 100/b\n a } else { 0 }\n x+g";
    later_statement(&format!("{head} {{ {chain} }}"), "let b");
    let a = analyze(&format!("{head} {{ let unused = x\n {chain} }}"));
    assert!(matches!(&a.diagnostics[..], [d] if d.code == Code::E0309), "{:?}", a.diagnostics);
}

#[test]
fn inner_let_value_unit_changes_on_specialization() {
    let src = "pub flow f(x: I32 at sample, y: I32 at sample) -> I32 at sample {
  let g = { let _ = 100 / x
    y }
  x + g
}";
    good(src);
    later_statement(&format!("{src}\npub flow call(x: I32 at sample) -> I32 at sample {{ f~(x, 1) }}"), "let _");
}

#[test]
fn inner_let_tail_alone_moves_or_the_value_reads_the_statement() {
    for body in [
        "x + ({ let _ = id~(x)\n p * 2 })",
        "x * ({ let _ = 100 / p\n 2 })",
        "prev~(x).when~({ let _ = 100 / p\n k > 0 })",
        "id~(x).reset_if~({ let _ = 100 / x\n p > 0 })",
        "let g = if k > 0 { let a = m\n let _ = a\n k } else { 0 }\n x + g",
        "let g = if p > 0 { let _ = 3\n p } else { 1 }\n x + g",
        "let g = { let a = x+1\n let b = a+2\n mk~(b) }\n g at sample",
        "ev~(if m > 0 { let a = k+1\n m+a } else { 0 })",
    ] {
        good(&format!(
            "flow id(y: I32 at sample) -> I32 at sample {{ y }}
flow ev(y: I32 at event) -> I32 at sample {{ y }}
flow mk(y: I32 at sample) -> I32 at event {{ Some(y) }}
pub flow f(x: I32 at sample, p: I32 at param, k: I32 at init, m: I32 at event) -> I32 at sample {{
  {body}
}}"
        ));
    }
}

#[test]
fn inner_let_outer_mem_needs_an_aggregate() {
    for caller in ["", "pub flow call(j: U32 at sample) -> U32 at sample { table~(j, 2) }"] {
        let src = format!(
            "pub flow table(j: U32 at sample, p: U32 at param) -> U32 at sample {{
  {{ @mem(bulk) let t = [p, p]\n t[j % 2] }}
}}\n{caller}"
        );
        good(&src);
        let a = analyze(&src.replace("t[j % 2]", "t[0] + j"));
        assert!(matches!(&a.diagnostics[..], [d] if d.code == Code::E0818), "{:?}", a.diagnostics);
    }
    let a = analyze(
        "pub flow f(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let o = {
    let y = x + x
    y
  }
  o
}",
    );
    assert_eq!(a.diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(), [Code::E0818]);
}

#[test]
fn inner_let_independent_hoist_in_same_root() {
    good(
        "pub flow f(x: F32 at sample, p: F32 at param) -> F32 at sample {
  let o = {
    let y = x + x
    y + p * p
  }
  o
}",
    );
}

#[test]
fn inner_let_pending_without_block_stage() {
    let src = "pub flow f(x: F32 at sample) -> F32 at sample {
  let o = {
    let _ = x + x
    x
  }
  o
}";
    let pkg = crate::tests::pkg(&[("main", src)]);
    let a = specialized(&pkg);
    assert!(a.diagnostics.is_empty());
    let id = decl(&a, "f");
    let module = crate::module_of_def(&pkg, &a, id.flow).unwrap();
    let mut f = a.plan(id).unwrap().for_plan();
    let block = f.let_at(1).block;
    assert_eq!(Arc::make_mut(&mut f.clocks.exprs).remove(&block), Some(Clock::SAMPLE));
    assert_eq!(build(&a, id.flow, module, &mut f, None, None).unwrap().code, Code::E0200);
}

#[test]
fn inner_let_nonlocal_uses_in_declarations_and_calls() {
    let helpers = "flow ticks() -> I32 at sample { let n: I32 = prev~(^n) + 1\n n }
flow acc(x: I32 at sample) -> I32 at sample { x }
flow scale(x: I32 at sample, c: I32 at param) -> I32 at sample { x * c }
flow mk(x: I32 at sample) -> I32 at event { Some(x) }";
    for body in [
        "if x > 0 { let t = p\n scale~(x, t) } else { x }",
        "prev~({ let t = x + 1\n t })",
        "delay~({ let t = acc~(x)\n t }, 4)",
        "{ let t = 2 * 3\n prev~(x * t) }",
        "{ let t = x * (p + 1)\n prev~(t) }",
        "{ let t = x + 1\n prev~(t) }",
        "{ let t = x + 1\n let u = t\n delay~(u, 4) }",
        "{ let a: I32 = prev~(^b)\n let b = x + a\n b }",
    ] {
        for caller in ["", "pub flow call(x: I32 at sample) -> I32 at sample { f~(x, 2) }"] {
            good(&format!(
                "{helpers}\npub flow f(x: I32 at sample, p: I32 at param) -> I32 at sample {{\n {body}\n}}\n{caller}"
            ));
        }
    }
    for body in [
        "{ let t = 2 * 3\n x * t }",
        "{ let e = mk~(x)\n (e at sample) + x }",
        "{ let t = (p * 2) at sample\n x * t }",
        "{ let t = { p * 2 }\n x * t }",
        "{ let _ = p * 2\n x * (p + 1) }",
        "{ let t = p * 2\n x * (p + 1) + t }",
        "{ let t = p * 2\n t + x }",
        "{ let t = ticks~().down~(2)\n acc~(t).down~(2) at sample }",
    ] {
        good(&format!("{helpers}\npub flow f(x: I32 at sample, p: I32 at param) -> I32 at sample {{\n {body}\n}}"));
    }
    for body in [
        "if x > 0 { let t = 2 * 3\n scale~(x, t) } else { x }",
        "if x > 0 { let t = p * 2\n scale~(x, t) } else { x }",
        "prev~({ let t = x + 1\n acc~({ let _ = 100 / t\n x }) + t })",
        "{ let a = prev~(x + ^b)\n let b: I32 = 3\n a + b }",
        "{ let t = ticks~().down~(2)\n let a = prev~(^b)\n let b = t\n x + (a at sample) + (b at sample) }",
        "if x > 0 { let t = p * 2\n let u = t\n scale~(x, u) } else { x }",
        "{ let t default 0 = mk~(x)\n (t at sample) + x }",
    ] {
        for caller in ["", "pub flow call(x: I32 at sample) -> I32 at sample { f~(x, 2) }"] {
            let src = format!(
                "{helpers}\npub flow f(x: I32 at sample, p: I32 at param) -> I32 at sample {{\n {body}\n}}\n{caller}"
            );
            let a = analyze(&src);
            assert!(matches!(&a.diagnostics[..], [d] if d.code == Code::E0200), "{src}: {:?}", a.diagnostics);
        }
    }
}

#[test]
fn event_computations_in_param_branches_wait_even_through_an_alias() {
    for caller in ["", "pub flow call(p: I32 at param, e: I32 at event) -> I32 at sample { f~(p, e, true) }"] {
        let a = analyze(&format!(
            "flow ev(x: I32 at sample, m: I32 at event) -> I32 at sample {{ x + m }}
pub flow f(x: I32 at sample, m: I32 at event, mode: Bool at param) -> I32 at sample {{
  if mode {{ let v = m + 1\n let w = v\n ev~(x, w) }} else {{ x }}
}}
{caller}"
        ));
        assert!(matches!(&a.diagnostics[..], [d] if d.code == Code::E0200), "{:?}", a.diagnostics);
    }
}

#[test]
fn event_locals_and_held_values_in_declarations_and_calls() {
    let head = "flow ev(x: I32 at sample, m: I32 at event) -> I32 at sample { x + m }
flow acc(x: I32 at sample) -> I32 at sample { x }
pub flow f(x: I32 at sample, m: I32 at event) -> I32 at sample";
    for caller in ["", "pub flow call(p: I32 at param, e: I32 at event) -> I32 at sample { f~(p, e) }"] {
        for body in [
            "if x > 0 { let v = 2 * 3\n x + v } else { x }",
            "{ let v = m + 1\n x + v }",
            "{ let v = m + 1\n ev~(x, v) }",
            "{ let v = m + 1\n let w = v\n ev~(x, w) }",
            "{ let v = m + 1\n ev~(x, v) + v }",
            "ev~(x, { let v = m + 1\n v })",
            "acc~(x).reset_if~({ let r = m > 5\n r })",
            "if x > 0 { let v = m\n x + v } else { x }",
        ] {
            good(&format!("{head} {{ {body} }}\n{caller}"));
        }
    }
}

#[test]
fn a_separate_argument_reads_the_local_at_the_same_slow_tick() {
    // Both t and its read run at sample / 2. The read is in acc's argument.
    good(
        "flow ticks() -> I32 at sample { let n: I32 = prev~(^n) + 1\n n }
flow acc(x: I32 at sample) -> I32 at sample { x }
pub flow f() -> I32 at sample {
  let y = {
    let t = ticks~().down~(2)
    acc~(t).down~(2)
  }
  y at sample
}",
    );
}

#[test]
fn a_specialized_argument_reads_the_inner_binding_at_its_stage() {
    let src = "flow acc(x: I32 at sample) -> I32 at sample { x }
pub flow f(x: I32 at sample) -> I32 at sample {
  {
    let t = x + 1
    acc~(t)
  }
}";
    good(src);
    for at in ["init", "param"] {
        good(&format!("{src}\npub flow call(p: I32 at {at}) -> I32 at sample {{ f~(p) }}"));
    }
}

#[test]
fn a_discard_requires_its_lexical_replica_even_when_the_part_is_omitted() {
    let src = "flow g(x: I32 at sample) -> I32 at sample { x }
pub flow f(x: I32 at sample) -> I32 at sample {
  let ys = par i in 0 ..< 2 {
    let _ = g~(x)
    x
  }
  ys[1]
}";
    let pkg = crate::tests::pkg(&[("main", src)]);
    let a = specialized(&pkg);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let id = decl(&a, "f");
    let mut f = a.plan(id).unwrap().clone();
    let key = (f.let_at(1).init, reads::UseId::Position);
    // pending_inner runs before the callees add their stage work.
    f.work.clear();
    assert!(pending(&pkg, &f).is_none());
    let p = f.positions.get_mut(&key).unwrap().as_mut().unwrap();
    assert_eq!(p.pars.pop(), Some(NodeId(0)));
    assert_eq!(pending(&pkg, &f), Some(Reason::Unplaced));
    let mut inputs = crate::ConstInputs::default();
    inputs.never.insert((id.flow, f.nodes[1].expr));
    let a = crate::fresh(&pkg, &inputs);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    assert!(a.plan(id).unwrap().gone(NodeId(1)));
}

#[test]
fn feedback_across_roots_includes_stateful_bindings() {
    let head = "pub flow acc(x: I32 at sample) -> I32 at sample { x }
pub flow f(x: I32 at sample) -> I32 at sample {
  let a: I32 = prev~(^c)";
    good(&format!("{head}\n let c = {{ let t = x + a\n t }}\n c\n}}"));
    good(&format!("{head}\n let c = x + a\n {{ let t = acc~(c)\n t }}\n}}"));
    good(&format!("{head}\n let b = {{ let t = acc~(a)\n t }}\n let c = x + b\n c\n}}"));
}

#[test]
fn a_specialized_inner_value_under_at_has_its_own_field() {
    let src = "pub flow f(x: I32 at sample, y: I32 at sample) -> I32 at sample {
  {
    let t = (x * 2) at sample
    y + t
  }
}";
    good(src);
    for at in ["init", "param"] {
        let a =
            good(&format!("{src}\npub flow call(p: I32 at {at}, y: I32 at sample) -> I32 at sample {{ f~(p, y) }}"));
        let call = a.plan(decl(&a, "call")).unwrap();
        let f = a.plan(calls(call)[0]).unwrap();
        assert!(f.let_at(0).state && f.hoists.is_empty());
    }
}

thread_local! {
    pub(super) static PENDING: std::cell::RefCell<Vec<(DefId, Reason)>> = const { std::cell::RefCell::new(Vec::new()) };
}

#[test]
fn inner_let_reasons() {
    use Reason::*;
    let expected = [
        ("saved_part", SavedPart),
        ("delay_mod", SavedPart),
        ("saved_stage", SavedStage),
        ("cut", OutOfScope),
        ("cut_alias", OutOfScope),
        ("cut_index", OutOfScope),
        ("cut_name", OutOfScope),
        ("cut_product", OutOfScope),
        ("constant", OutOfScope),
        ("cut_division", OutOfScope),
        ("later", Later),
        ("constant_operand", ConstantBlock),
        ("param_check", ConstantBlock),
        ("event_check", ConstantBlock),
        ("guarded", GuardedField),
        ("unmarked", UnmarkedRead),
        ("hidden", UnmarkedRead),
        ("deeper", UnmarkedRead),
        ("out", ArmReread),
        ("scrutinee", Revisited),
    ];
    let pkg = crate::tests::pkg(&[("main", include_str!("inner_reasons.onsa"))]);
    PENDING.with(|p| p.borrow_mut().clear());
    let a = specialized(&pkg);
    let pending = PENDING.take();
    let actual: BTreeMap<_, _> = pending.iter().map(|&(id, reason)| (a.def(id).name.as_str(), reason)).collect();
    assert_eq!(actual, BTreeMap::from(expected));
    assert_eq!(a.diagnostics.len(), expected.len(), "{:?}", a.diagnostics);
    for d in &a.diagnostics {
        assert_eq!(d.feature, Some(Feature::InnerLet));
        assert!(matches!(&d.notes[..], [n] if n.span.is_some()), "{d:?}");
    }
}

#[test]
fn inner_let_in_kept_distance_roots_and_tick_operands() {
    good(
        "flow ticks() -> I32 at sample {
  let n: I32 = prev~(^n) + 1
  n
}

pub flow kept(x: F32 at sample, d: F32 at param) -> F32 at sample {
  { let a = x * 2.0
    a + vdelay~(x, d, 8) }
}

pub flow event_operand(x: I32 at sample, m: I32 at event) -> I32 at sample {
  { let w = x + 1
    w + (({ let v = m + 1
            v }) * 3) }
}

pub flow slow_operand(x: I32 at sample) -> I32 at sample {
  let t = ticks~().down~(2)
  x + ((({ let a = t + 1
           a }) * 3) at sample)
}",
    );
}

#[test]
fn inner_let_event_sources_have_no_order() {
    for inputs in ["e1: I32 at event, e2: I32 at event", "e2: I32 at event, e1: I32 at event"] {
        let head = format!("pub flow t(p: I32 at param, k: I32 at init, {inputs}) -> I32 at sample");
        let body = "{ let _ = 100 / (e1 - 1)\n e2 + 1 }";
        later_statement(&format!("{head} {{ let g = {body}\n g }}"), "let _");
        later_statement(&format!("{head} {{ let g = if k > 0 {body} else {{ 0 }}\n g }}"), "let _");
        later_statement(&format!("{head} {{ let g = if p > 0 {body} else {{ 0 }}\n g }}"), "let _");
    }
}

#[test]
fn inner_let_in_a_condition_keeps_its_unit_when_a_hoist_reads_it_again() {
    good(
        "pub flow t(x: I32 at sample, p: I32 at param) -> I32 at sample {
  let g = if ({ let _ = 100 / x
    p > 0 }) { x + p * p } else { 0 }
  g
}",
    );
}

#[test]
fn inner_let_unused_has_no_rename_if_the_discard_would_run_later() {
    for (divisor, fixes) in [("x", 0), ("p", 1)] {
        let a = analyze(&format!(
            "pub flow t(x: I32 at sample, p: I32 at param) -> I32 at sample {{
  let g = {{ let u = 100 / {divisor}
    p }}
  x + g
}}"
        ));
        assert!(
            matches!(&a.diagnostics[..], [d] if d.code == Code::E0309 && d.fixes.len() == fixes),
            "{:?}",
            a.diagnostics
        );
    }
}

#[test]
fn inner_let_specialization_points_to_the_first_call() {
    let body = "flow acc(x: U32 at sample) -> U32 at sample { x }
flow inner(x: U32 at sample, a: U32 at sample) -> U32 at sample {
  if x > 3 { let ok = x +% 1
             let v = a +% 1
             acc~(v) +% ok +% v } else { x }
}";
    good(body);
    for at in ["param", "init"] {
        let src = format!(
            "{body}
pub flow outer(x: U32 at sample, p: U32 at {at}) -> U32 at sample {{
  inner~(x, p) +% inner~(x, p)
}}"
        );
        let a = analyze(&src);
        let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
        assert_eq!(d.code, Code::E0200);
        assert!(d.message.contains("this use of a nested flow"));
        assert!(d.span.text_in(&src).starts_with("let ok"));
        let [reason, call] = &d.notes[..] else { panic!("{d:?}") };
        assert_eq!(reason.span.unwrap().start as usize, src.find("v) +% ok").unwrap());
        assert!(reason.message.contains("before the branch"));
        assert_eq!(call.span.unwrap().start as usize, src.find("inner~").unwrap());
        assert!(call.message.contains(&format!("input `a` at `{at}` instead of `sample`")));
        good(&src.replace("let v = a +% 1", "").replace("acc~(v) +% ok +% v", "acc~(a +% 1) +% ok +% (a +% 1)"));
    }
}

#[test]
fn inner_let_argument_in_a_delay_has_two_evaluations() {
    let src = "flow scale(x: I32 at sample, c: I32 at param) -> I32 at sample { x * c }
pub flow f(x: I32 at sample, p: I32 at param) -> I32 at sample {
  { let a = x + 1
    prev~(if x > 0 { let t = p * 2
                      scale~(a, t) } else { x }) }
}";
    PENDING.with(|p| p.borrow_mut().clear());
    let a = analyze(src);
    assert!(matches!(&PENDING.take()[..], [(_, Reason::TwoEvaluations)]), "{:?}", a.diagnostics);
    let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
    assert_eq!(d.notes[0].span.unwrap().text_in(src), "t");
    assert!(d.notes[0].message.contains("at `param` before the branch"));
    good(&src.replace("let t = p * 2", "").replace("scale~(a, t)", "scale~(a, p * 2)"));
}

#[test]
fn inner_let_feedback_notes_the_first_referenced_constant() {
    let src = "pub flow f(x: U32 at sample) -> U32 at sample {
  { let a: U32 = prev~(x +% ^c +% ^b)
    let b: U32 = 2
    let c: U32 = 3
    a +% b +% c }
}";
    let a = analyze(src);
    let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
    assert!(d.span.text_in(src).starts_with("let a"));
    assert!(d.notes[0].span.unwrap().text_in(src).starts_with("let b"));
    assert!(d.notes[0].message.contains("before the delay"));
    good(&src.replace("{ let a", "let a").replace("c }", "c"));
}

#[test]
fn inner_let_in_a_second_group_points_through_the_specialized_parent() {
    let src = "flow scale(x: F32 at sample, c: F32 at sample) -> F32 at sample { x * c }
flow inner(x: F32 at sample, a: F32 at sample) -> F32 at sample {
  if x > 0.0 { let t = a * 2.0
               scale~(x, t) } else { x }
}
flow mid(x: F32 at sample, b: F32 at sample) -> F32 at sample { inner~(x, b) }
pub flow top(x: F32 at sample, p: F32 at param) -> F32 at sample {
  mid~(p, x) + mid~(x, p) + mid~(x, p)
}";
    let a = analyze(src);
    let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
    assert_eq!(d.code, Code::E0200);
    let [_, inner, outer] = &d.notes[..] else { panic!("{d:?}") };
    assert_eq!(inner.span.unwrap().text_in(src), "inner~(x, b)");
    assert_eq!(outer.span.unwrap().start as usize, src.find("mid~(x, p)").unwrap());
    assert!(outer.message.contains("input `b` at `param`"));
}
