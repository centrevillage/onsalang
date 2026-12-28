//! §11.3–6, §11.9–11, §12.4, tools §2. All offsets are local to one body.
use onsa_driver::flow_plan::{Body, FlowPlan, Head, Kind, Link, Stage};
use onsa_driver::{AuditionForm, Loaded, ManifestTarget, PackageInput, Purpose, Spanned, TargetSettings};
use onsa_sema::clock::Ratio;
use onsa_sema::flow::{Counter, Part, Port};
use onsa_sema::flow_names::Modifier;

fn plan(src: &str, bulk: bool) -> FlowPlan {
    let mut loaded = Loaded::from_input(PackageInput::single_file("m.onsa", src)).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let m = if bulk {
        // Audition normally leaves the two regions together. Select a 4-byte pointer here.
        let target =
            ManifestTarget { kind: Spanned::new(onsa_driver::manifest::table::WASM.into()), ..Default::default() };
        let mut t = TargetSettings::from_manifest("test", &target).unwrap();
        t.bulk = true;
        onsa_driver::lower_evaluated(&a, Purpose::Audition(&t, a.analysis.exports[0], false)).unwrap()
    } else {
        onsa_driver::audition(&loaded, &a, "f", AuditionForm::Wasm).unwrap().module
    };
    let [(_, root)] = m.exports.flows[..] else { panic!("one selected flow") };
    let p = onsa_driver::flow_plan(&a, &m, root).unwrap();
    let json = serde_json::to_string(&p).unwrap();
    serde_json::from_str(&json).unwrap()
}

fn rows(body: &Body, counter: Counter, expected: &[(Kind, bool, u32, u32, Option<u32>)]) {
    assert_eq!(body.counter, counter);
    assert!(!expected.is_empty());
    let actual: Vec<_> = body.rows.iter().map(|r| (&r.kind, r.bulk, r.offset, r.size, r.below)).collect();
    let want: Vec<_> = expected.iter().map(|(k, b, o, s, n)| (k, *b, *o, *s, *n)).collect();
    assert_eq!(actual, want);
}

#[test]
fn state_rows() {
    use Head::*;
    use Kind::*;
    let p = plan(
        r#"
flow tap(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 3)
  d + vdelay~(x, x, 4)
}
@export
pub flow f(x: F32 at sample) -> F32 at sample {
  let ys = par i in 0 ..< 2 { tap~(x) }
  let z = tap~(x)
  ys[0] + ys[1] + z
}
"#,
        true,
    );
    let [root, replica, tap] = &p.bodies[..] else { panic!("one shared tap") };
    let plain = |head| Node(head, vec![]);
    rows(
        root,
        Counter::None,
        &[(plain(Par { body: 1, count: 2, state: true }), false, 4, 72, None), (plain(Child(2)), false, 76, 36, None)],
    );
    assert_eq!((root.rows[0].bulk_offset, root.rows[1].bulk_offset), (Some(0), Some(24)));
    assert_eq!((replica.fast, replica.bulk), (36, 12));
    rows(replica, Counter::None, &[(plain(Child(2)), false, 0, 36, None)]);
    assert_eq!(replica.rows[0].bulk_offset, Some(0));
    rows(
        tap,
        Counter::None,
        &[
            (plain(Delay("delay[F32, 3]".into())), true, 0, 12, None),
            (Piece(0, Part::W), false, 4, 4, Some(3)),
            (plain(Vdelay("vdelay[F32, 4]".into())), false, 8, 20, None),
            (Piece(2, Part::W), false, 28, 4, Some(5)),
        ],
    );
    assert_eq!(tap.rows[2].ty, "[F32; 5]");

    let p = plan(
        r#"
flow block4(x: F32 at (sample * 4)) -> F32 at (sample * 4) { x }
flow slow(x: F32 at sample) -> F32 at sample { block4~(x).down~(4) }
flow time() -> F32 at sample { if sample_tick() == 0 { 0.0 } else { 1.0 } }
flow f(x: F32 at sample) -> F32 at sample {
  let a = slow~(x).when~(x > 0.0)
  a + time~()
}
"#,
        false,
    );
    let [root, slow, time, block] = &p.bodies[..] else { panic!("four flows") };
    assert_eq!(block.inputs, [Stage::Tick(Ratio(0))]); // One array per body tick (§11.9).
    // block4 has only the two flags. Pad to 4 before the gather ring.
    rows(
        slow,
        Counter::Tick,
        &[
            (Tick, false, 0, 4, None),
            (
                Node(Child(3), vec![Link::Boundary { bound: 0, modifier: Modifier::Down, ratio: Ratio(-2) }]),
                false,
                4,
                2,
                None,
            ),
            (Piece(1, Part::Gather { bound: 0, port: Port::Input(0) }), false, 8, 16, None),
            (Piece(1, Part::Deal(0)), false, 24, 16, None),
        ],
    );
    rows(time, Counter::Process, &[(Tick, false, 0, 4, None)]);
    // Only the guard owns a slow grid. The outer state counts time in process.
    rows(
        root,
        Counter::Process,
        &[
            (Tick, false, 0, 4, None),
            (Node(Child(1), vec![Link::When(0)]), false, 4, 44, None),
            (Piece(1, Part::Count(0)), false, 48, 4, None),
            (Piece(1, Part::Held(0)), false, 52, 4, None),
            (plain(Child(2)), false, 56, 8, None),
        ],
    );

    let p = plan(
        r#"
flow f(e: F32 at event) -> F32 at sample {
  let h = prev~(e)
  let n = prev~(^m, 0)
  let m: U32 = (n + 1) % 8
  (e at sample) + (h at sample) + F32.from(n) + ((e + 1.0) at sample)
}
"#,
        false,
    );
    rows(
        &p.bodies[0],
        Counter::None,
        &[
            (Input(Stage::Event, true), false, 0, 4, None),
            (Let(Stage::Event, true), false, 4, 4, None),
            (plain(Prev), false, 8, 4, None),
            (plain(Prev), false, 12, 4, Some(8)),
            (Hoist(Stage::Event, true), false, 16, 4, None),
        ],
    );
}

use onsa_driver::flow_plan::{Callee, Key, Step};

fn binding(name: &str) -> Key {
    Key::Let(vec![name.into()])
}

// Compare the table in source order, independent of placement and numbering.
fn sites(body: &Body, expected: &[(Key, Vec<Step>, &str)]) {
    let mut actual = vec![];
    for row in &body.rows {
        if !matches!(row.kind, Kind::Node(..) | Kind::Hoist(..)) {
            continue;
        }
        let (start, len) = row.text.unwrap();
        let spelling = body.tokens[start..start + len].iter().map(|t| t.1.as_str()).collect::<String>();
        actual.push((start, row.key.clone().unwrap(), row.path.clone(), spelling));
    }
    actual.sort_by_key(|r| r.0);
    assert!(!expected.is_empty());
    assert_eq!(
        actual.iter().map(|(_, k, p, s)| (k, p, s.as_str())).collect::<Vec<_>>(),
        expected.iter().map(|(k, p, s)| (k, p, *s)).collect::<Vec<_>>()
    );
}

#[test]
fn positions() {
    use Step::*;
    let src = r#"
rt fn wrap(x: F32) -> F32 { x }
flow g(x: F32 at sample) -> F32 at sample { prev~(x) }
flow h(x: F32 at sample) -> F32 at sample { x }
flow f(x: F32 at sample) -> F32 at sample {
  let a = h~(g~(x)) + g~(x)
  let b = wrap(-g~((x))) * 2.00
  let (_, c, d) = (x, g~(x), g~(x + 1.00))
  let _ = g~(x)
  let _ = prev~(x)
  let z = g~(x).when~(prev~(x) > 0.0).reset_if~(prev~(x) > 0.0).when~(prev~(x) > 0.0)
  a + b + c + d + z + g~(x)
}
"#;
    let p = plan(src, false);
    let r = &p.bodies[0];
    sites(
        r,
        &[
            (binding("a"), vec![], "h~(g~(x))"),
            (binding("a"), vec![Arg(Callee::Flow("m.h".into()), 0)], "g~(x)"),
            (binding("a"), vec![], "g~(x)"),
            (binding("b"), vec![], "g~((x))"),
            (binding("c"), vec![], "g~(x)"),
            (binding("c"), vec![], "g~(x+1.00)"),
            (Key::Unnamed, vec![], "g~(x)"),
            (Key::Unnamed, vec![], "prev~(x)"),
            (binding("z"), vec![], "g~(x)"),
            (binding("z"), vec![Cond(Modifier::When, 0)], "prev~(x)"),
            (binding("z"), vec![Cond(Modifier::ResetIf, 0)], "prev~(x)"),
            (binding("z"), vec![Cond(Modifier::When, 1)], "prev~(x)"),
            (Key::Output, vec![], "g~(x)"),
        ],
    );
    let (a, n) = r.rows[0].text.unwrap();
    let (b, m) = r.rows[1].text.unwrap();
    assert_eq!((b - a, m, n), (3, 5, 9));
    let spaced = src.replace("g~(x)", "g~(  // inside\n    x )");
    assert_eq!(serde_json::to_value(p).unwrap(), serde_json::to_value(plan(&spaced, false)).unwrap());
}

#[test]
fn branches_and_replicas() {
    let p = plan(
        r#"
flow f(x: F32 at sample, p: F32 at param) -> F32 at sample {
  let a = par i in 0 ..< 2 { prev~(prev~(x)) }
  let b = par i in 0 ..< 2 { x * (p * F32.from(i)) }
  let (c, c2) = (prev~(x), prev~(-x))
  let (d, d2) = (prev~(x + x), prev~(x * x))
  let u = if x > 0.0 { c } else { c2 }
  let v = match x > 0.0 { true => d, false => d2 }
  a[0] + b[1] + u + v
}
"#,
        false,
    );
    sites(
        &p.bodies[0],
        &[
            (binding("a"), vec![], "pariin0..<2{prev~(prev~(x))}"),
            (binding("b"), vec![], "pariin0..<2{x*(p*F32.from(i))}"),
            (binding("c"), vec![], "prev~(x)"),
            (binding("c"), vec![], "prev~(-x)"),
            (binding("d"), vec![], "prev~(x+x)"),
            (binding("d"), vec![], "prev~(x*x)"),
        ],
    );
    sites(
        &p.bodies[1],
        &[
            (binding("a"), vec![Step::Par], "prev~(prev~(x))"),
            (
                binding("a"),
                vec![Step::Par, Step::Arg(Callee::Delay(onsa_sema::flow_names::Delay::Prev), 0)],
                "prev~(x)",
            ),
        ],
    );
    sites(&p.bodies[2], &[(binding("b"), vec![], "(p*F32.from(i))"), (binding("b"), vec![], "F32.from(i)")]);
}

#[test]
fn standard_body() {
    let p = plan(
        r#"
use std.dsp.smooth
flow f(x: F32 at sample, p: F32 at param) -> F32 at sample { smooth~(x, p) }
"#,
        false,
    );
    assert_eq!(p.bodies[1].flow.as_deref(), Some("std.dsp.smooth"));
    sites(&p.bodies[1], &[(binding("y"), vec![], "(1.0-k)"), (binding("y"), vec![], "prev~(^y)")]);
}

#[test]
fn definition_order() {
    let src = r#"
enum E { A, B }
struct S { a: E, b: E }
flow f(x: F32 at sample) -> F32 at sample {
  let v = prev~(S { a: E.A, b: E.B } at sample, S { a: E.B, b: E.A })
  match v.a { E.A => x, E.B => -x }
}
"#;
    let shape = |s: &str| {
        let p = plan(s, false);
        p.bodies[0].rows.iter().find(|r| matches!(r.kind, Kind::Node(Head::Prev, _))).unwrap().shape.clone().unwrap()
    };
    assert_ne!(shape(src), shape(&src.replace("A, B", "B, A")));
    assert_ne!(shape(src), shape(&src.replace("a: E, b: E", "b: E, a: E")));
}

#[test]
fn value_keys() {
    let p = plan(
        r#"
flow f(e: F32 at event) -> F32 at sample {
  let (a, b) = (prev~(e), e + 2.0)
  (a at sample) + (b at sample) + (e at sample) + ((e + 1.0) at sample)
}
"#,
        false,
    );
    let body = &p.bodies[0];
    let names: Vec<_> = body
        .rows
        .iter()
        .filter(|r| matches!(r.kind, Kind::Input(..) | Kind::Let(..)))
        .map(|r| {
            assert!(r.path.is_empty() && r.text.is_none());
            r.key.clone().unwrap()
        })
        .collect();
    assert_eq!(names, [Key::Input(vec!["e".into()]), binding("a"), binding("b")]);
    sites(body, &[(binding("a"), vec![], "prev~(e)"), (Key::Output, vec![], "(e+1.0)")]);
}

#[test]
fn event_shape() {
    let src = r#"
flow source(m: U8 at event, n: Bool at event) -> U32 at sample { 0 }
flow f(x: U32 at sample) -> U32 at sample {
  let _ = prev~(source.Event.m(x, 7), source.Event.m(0, 0))
  x
}
"#;
    let shape = |s: &str| plan(s, false).bodies[0].rows[0].shape.clone().unwrap();
    assert_ne!(shape(src), shape(&src.replace("U8", "U16")));
    assert_ne!(shape(src), shape(&src.replace("n: Bool", "q: Bool")));
}

#[test]
fn replica_position_is_local() {
    let p = plan(
        r#"
flow sum(x: [F32; 2] at sample) -> F32 at sample { x[0] + x[1] }
flow f(x: F32 at sample) -> F32 at sample {
  sum~(par i in 0 ..< 2 { prev~(x) })
}
"#,
        false,
    );
    sites(
        &p.bodies[0],
        &[
            (Key::Output, vec![], "sum~(pariin0..<2{prev~(x)})"),
            (Key::Output, vec![Step::Arg(Callee::Flow("m.sum".into()), 0)], "pariin0..<2{prev~(x)}"),
        ],
    );
    sites(p.bodies.iter().find(|b| b.flow.is_none()).unwrap(), &[(Key::Output, vec![Step::Par], "prev~(x)")]);
}

#[test]
fn plan_id() {
    let src = "flow f(x: F32 at sample) -> F32 at sample { prev~(x * 2.0) + delay~(x, 3) }";
    let id = |s: &str| plan(s, false).id;
    let first = id(src);
    assert_eq!(first.len(), 16);
    assert!(first.bytes().all(|c| c.is_ascii_hexdigit()));
    assert_eq!(first, id(&src.replace(" * ", "*")));
    assert_ne!(first, id(&src.replace("2.0", "3.0")));
    for seed in [0, 967] {
        assert_eq!(first, onsa_diag::hash::with_seed(seed, || id(src)));
    }
}

#[test]
fn broken_plan_indices() {
    let src = "flow f(x: F32 at sample) -> F32 at sample { delay~(x, 3) }";
    let mut p = plan(src, false);
    p.check_indices().unwrap();
    let text = p.bodies[0].rows[0].text.take();
    p.bodies[0].rows[0].text = Some((usize::MAX, 1));
    assert!(p.check_indices().is_err());
    p.bodies[0].rows[0].text = text;
    p.bodies[0].rows[1].kind = Kind::Piece(2, Part::W);
    assert!(p.check_indices().is_err());
    p.bodies[0].rows[1].kind = Kind::Node(Head::Par { body: 0, count: 2, state: true }, vec![]);
    assert!(p.check_indices().is_err());
    p.bodies[0].rows[1].kind = Kind::Node(Head::Child(1), vec![]);
    assert!(p.check_indices().is_err());
}
