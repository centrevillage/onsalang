use onsa_diag::{Code, Diagnostic, Span};

use crate::names::body::{Binding, BodyNames, unused_binding};
use onsa_syntax::ast::Ast;

thread_local! {
    /// Every E0309 of the flows a test checked, of which [`super::unused`]
    /// makes the first.
    static UNUSED: std::cell::RefCell<Vec<Diagnostic>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Keeps every E0309 of the flow [`super::unused`] reads, for [`unused`].
pub(super) fn record(names: &BodyNames, unreached: &dyn Fn(&Binding) -> Option<Vec<Span>>, ast: &Ast) {
    let all = crate::names::body::unused(names, unreached).map(|(b, r)| unused_binding(b, ast, r));
    UNUSED.with(|u| u.borrow_mut().extend(all));
}

/// Every E0309 of the flow `f` with the body `body` (its input `x`), in
/// order: the name, whether it has the candidate `_`, and its notes. The
/// flow makes the first only, which the unit reports (§18.1).
fn unused(body: &str) -> Vec<(String, bool, usize)> {
    let src = format!("pub flow f(x: F32 at sample) -> F32 at sample {{\n{body}\n}}\n");
    UNUSED.with(|u| u.borrow_mut().clear());
    let a = crate::tests::check(&src);
    let all = UNUSED.with(|u| u.take());
    let first = all.iter().min_by_key(|d| d.order_in_file());
    assert_eq!(a.diagnostics.iter().collect::<Vec<_>>(), first.into_iter().collect::<Vec<_>>());
    let one = |d: &onsa_diag::Diagnostic| {
        assert_eq!(d.code, Code::E0309, "{d:?}");
        (d.found.clone().unwrap_or_default(), !d.fixes.is_empty(), d.notes.len())
    };
    all.iter().map(one).collect()
}

fn names(body: &str) -> Vec<String> {
    unused(body).into_iter().map(|(n, _, _)| n).collect()
}

#[test]
fn a_chain_nobody_reads_is_unused_and_its_head_has_no_candidate() {
    let chain = unused("  let a = x * 2.0\n  let b = a + 1.0\n  x");
    assert_eq!(chain, vec![("a".to_string(), false, 1), ("b".to_string(), true, 0)]);
    assert_eq!(names("  let a = x * 2.0\n  let b = a + 1.0\n  b"), Vec::<String>::new());
}

#[test]
fn a_diamond_is_reached_through_both_sides() {
    let diamond = "  let a = x * 2.0\n  let b = a + 1.0\n  let c = a - 1.0\n";
    assert_eq!(names(&format!("{diamond}  b * c")), Vec::<String>::new());
    assert_eq!(names(&format!("{diamond}  let d = b * c\n  x")), ["a", "b", "c", "d"]);
}

#[test]
fn a_ring_of_feedback_is_reached_only_from_the_output_or_a_root() {
    let ring = "  let a = prev~(^b)\n  let b = a + x\n";
    assert_eq!(names(&format!("{ring}  x")), ["a", "b"]);
    assert_eq!(names(&format!("{ring}  b")), Vec::<String>::new());
    assert_eq!(names(&format!("{ring}  let _ = a\n  x")), Vec::<String>::new());
}

#[test]
fn a_let_that_binds_no_name_is_a_root() {
    assert_eq!(names("  let a = x * 2.0\n  let _ = a\n  x"), Vec::<String>::new());
    assert_eq!(names("  let a = x * 2.0\n  let (_, _) = (a, x)\n  x"), Vec::<String>::new());
    // A part of a destructuring nothing reached reads.
    assert_eq!(names("  let (a, b) = (x, x * 2.0)\n  a"), ["b"]);
}

#[test]
fn a_read_in_the_body_of_a_par_is_a_read_of_its_let() {
    let par = "  let a = x * 2.0\n  let ys = par i in 0 ..< 2 {\n    a\n  }\n";
    assert_eq!(names(&format!("{par}  ys[0]")), Vec::<String>::new());
    assert_eq!(names(&format!("{par}  x")), ["a", "ys"]);
}

/// R-17, §11.5, S-1157: a call of a function that is not `rt` evaluated
/// after `init` is E0815 when a value is not a constant and a condition
/// decided after `init` selects its place (one at `init` hoists it there);
/// constants alone are allowed. Of a result that is not Copy, the E0805
/// of its type (R-552, S-1043). The body of a `par` is as the rest (S-1140): one at `init`
/// hoists it there in each replica, one in a late branch is E0815.
#[test]
fn a_non_rt_call_in_a_late_branch_requires_constant_arguments() {
    let head = "pub fn make(v: F32) -> F32 { v * 2.0 }
pub fn name_of(n: I32) -> Option[Str] { if n > 0 { Some(\"on\") } else { None } }
pub rt fn pick(o: Option[Str], x: F32) -> F32 { match o { Some(_) => x, None => 0.0 } }
flow gain(x: F32 at sample, g: F32 at param) -> F32 at sample { x * g }
pub flow f(x: F32 at sample, a: F32 at init, b: F32 at init, n: I32 at param, i: I32 at init) -> F32 at sample {\n";
    let cases = [
        ("if n != 0 { x * make(a) } else { x }", Some(Code::E0815)),
        // R-693: only a whole argument of init is read before the param choice.
        ("if n != 0 { gain~(x, make(a)) } else { x }", None),
        ("if n != 0 { gain~(x, make(a) + F32.from(n)) } else { x }", Some(Code::E0815)),
        ("if x > 0.0 { x * make(a) } else { x }", Some(Code::E0815)),
        ("if n != 0 && make(a) > 1.0 { x } else { 0.0 }", Some(Code::E0815)),
        ("if b > 0.0 { x * make(a) } else { x }", None),
        ("if n != 0 { x * make(2.0) } else { x }", None),
        ("pick(name_of(i), x)", Some(Code::E0805)),
        ("(par k in 0 ..< 2 { x * make(a) })[0]", None),
        ("(par k in 0 ..< 2 { x * make(F32.from(k)) })[0]", None),
        ("(par k in 0 ..< 2 { if n != 0 { x * make(a) } else { x } })[0]", Some(Code::E0815)),
        ("(par k in 0 ..< 2 { if b > 0.0 { x * make(F32.from(k)) } else { x } })[0]", None),
    ];
    for (body, code) in cases {
        let a = crate::tests::check(&format!("{head}  {body}\n}}\n"));
        let got: Vec<Code> = a.diagnostics.iter().map(|d| d.code).collect();
        assert_eq!(got, code.into_iter().collect::<Vec<_>>(), "{body}: {:?}", a.diagnostics);
    }
}

#[test]
fn a_sample_binding_read_at_param_is_e0815() {
    let slower = "pub flow lp(x: F32 at sample, g: F32 at param) -> F32 at sample { x * g }
pub flow f(x: F32 at sample, c: Bool at init) -> F32 at sample {
  let o = if x > 0.0 { Some(x) } else { None }
  match o {
    Some(v) if c => lp~(x, v),
    _ => lp~(x, 1.0),
  }
}
";
    let a = crate::tests::check(slower);
    let got: Vec<_> = a.diagnostics.iter().map(|d| d.code).collect();
    assert_eq!(got, [onsa_diag::Code::E0815], "{:?}", a.diagnostics);
}

/// R-682: the condition is periodic even if the part gives an event.
#[test]
fn a_slow_modifier_condition_of_an_event_maker_is_selected_by_the_branch() {
    for modifier in ["when", "reset_if"] {
        let src = format!(
            "flow give(x: U32 at sample) -> U32 at event {{ Some(x) }}
pub flow f(g: Bool at sample, x: U32 at sample) -> U32 at sample {{
  let s = sample_tick() at (sample / 4)
  if g {{ give~(x).{modifier}~(s % 3 == 0) }} else {{ 0 }}
}}"
        );
        let a = crate::tests::check(&src);
        let [d] = &a.diagnostics[..] else { panic!("{modifier}: {:?}", a.diagnostics) };
        assert_eq!((d.code, d.span.text_in(&src)), (Code::E0815, "s % 3 == 0"), "{modifier}");
    }
}

/// R-681: suggest only fixes that apply to the refused expression.
#[test]
fn a_tick_in_a_branch_suggests_wrapping_its_maker_or_retiming_names() {
    for (arg, wrap, names) in [
        ("(every~() + 1) at sample", true, false),
        ("sample_tick() at (sample / 4)", false, false),
        ("(e + 1) at sample", false, true),
    ] {
        let before = if names { "let e = every~()" } else { "" };
        let src = format!(
            "flow every() -> U32 at event {{ Some(sample_tick()) }}
flow sum(x: U32 at sample) -> U32 at sample {{ x + prev~(x) }}
pub flow f(g: Bool at sample) -> U32 at sample {{
  {before}
  if g {{ sum~({arg}) }} else {{ 0 }}
}}"
        );
        let a = crate::tests::check(&src);
        let [d] = &a.diagnostics[..] else { panic!("{arg}: {:?}", a.diagnostics) };
        assert_eq!(d.code, Code::E0815);
        assert_eq!(d.notes.first().is_some_and(|n| n.message.contains("in one flow")), wrap, "{arg}");
        assert_eq!(d.message.contains("`at`"), names, "{arg}");
        assert_eq!(d.notes.iter().any(|n| n.message.contains("`at`")), names, "{arg}");
    }
}

/// §11.5: choosing the inner arm for the event also reads the outer
/// binding in its scrutinee. Both arms must define their bindings there.
#[test]
fn an_event_reads_the_outer_binding_through_the_inner_match() {
    let src = "flow acc(e: U32 at event) -> U32 at sample { e at sample }
flow every() -> U32 at event { Some(sample_tick()) }
pub flow f(p: U32 at param) -> U32 at sample {
  match p { a => match a { b => acc~(every~() + b) } }
}";
    let a = crate::tests::check(src);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let f = a.plan(crate::FlowId::decl(crate::tests::own_def(&a, "f"))).unwrap();
    assert_eq!(f.event_arms.len(), 2);
}

#[test]
fn a_slow_tick_in_the_sample_argument_of_an_event_maker_keeps_the_branch() {
    let src = "flow acc(e: U32 at event) -> U32 at sample { e at sample }
flow mk(x: U32 at sample) -> U32 at event { Some(x) }
pub flow f(x: U32 at sample) -> U32 at sample {
  let s = sample_tick() at (sample / 4)
  if x > 0 { acc~(mk~(x + ((s + 1) at sample))) } else { 0 }
}";
    let a = crate::tests::check(src);
    let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
    assert_eq!((d.code, d.span.text_in(src)), (Code::E0815, "(s + 1)"));
}

/// S-1158 (c), S-1186 #14, S-1195: a computed part of a tick a faster stage
/// reads under a condition decided at `param` or `sample` is E0815 at the
/// part, which names the stage of the condition; a value of a tick of a
/// type that does not satisfy `Default` read from its field at a faster
/// stage is E0816 at the part or the name that reads it; a part that is not
/// Copy is E0200. One read at its own tick, and a name under any condition,
/// is none.
#[test]
fn a_field_of_a_tick_is_refused_under_a_late_condition_and_needs_default() {
    let head = "pub struct N { f: F32 }
pub flow f(x: F32 at sample, p: F32 at param, n: I32 at param, g: Bool at sample) -> F32 at sample {
  let a = prev~(p at (sample / 4))
  let m = N { f: a }\n";
    let cases = [
        ("x * (if n > 0 { (a * 2.0) at sample } else { 0.0 })", Some((Code::E0815, "(a * 2.0)", "`param`"))),
        ("x * (if g { (a * 2.0) at sample } else { 0.0 })", Some((Code::E0815, "(a * 2.0)", "`sample`"))),
        // Of two, the first that refuses it.
        (
            "x * (if n > 0 { if g { (a * 2.0) at sample } else { 1.0 } } else { 0.0 })",
            Some((Code::E0815, "(a * 2.0)", "`param`")),
        ),
        (
            "x * (if g { if n > 0 { (a * 2.0) at sample } else { 1.0 } } else { 0.0 })",
            Some((Code::E0815, "(a * 2.0)", "`sample`")),
        ),
        ("x * (if g { a at sample } else { 0.0 })", None),
        ("x * (m at sample).f", Some((Code::E0816, "m", "`m`"))),
        ("x * ((N { f: a }) at sample).f", Some((Code::E0816, "(N { f: a })", "this value"))),
        ("let h = m.f * 2.0\n  x * (h at sample)", None),
        (
            "match (if a > 0.0 { Some(\"on\") } else { None }) at sample { Some(_) => x, None => 0.0 }",
            Some((Code::E0200, "(if a > 0.0 { Some(\"on\") } else { None })", "not Copy")),
        ),
    ];
    for (body, want) in cases {
        let a = crate::tests::check(&format!("{head}  {body}\n}}\n"));
        // `m` is not read by every body (E0309).
        let ds: Vec<_> = a.diagnostics.iter().filter(|d| d.code != Code::E0309).collect();
        let got: Vec<_> = ds.iter().map(|d| (d.code, d.found.clone().unwrap_or_default())).collect();
        let Some((code, found, text)) = want else {
            assert!(got.is_empty(), "{body}: {ds:?}");
            continue;
        };
        assert_eq!(got, [(code, found.to_string())], "{body}: {ds:?}");
        assert!(ds[0].message.contains(text), "{body}: {ds:?}");
    }
}

thread_local! {
    static BRANCHES: std::cell::RefCell<Vec<(crate::DefId, super::ExprId, bool)>> = Default::default();
}

pub(super) fn branch(def: crate::DefId, e: super::ExprId, inside: bool) {
    BRANCHES.with(|r| r.borrow_mut().push((def, e, inside)));
}

#[test]
fn the_marking_and_the_outer_guard_see_the_same_branch_parts() {
    let src = "flow step(x: F32 at sample) -> F32 at sample { prev~(x) + x }
pub flow f(c: Bool at sample, k: Bool at param, n: Bool at init, x: F32 at sample) -> F32 at sample {
  let a = step~(x).when~(c)
  let b = if c { step~(step~(a)).when~(k) } else { x }
  let d = match k { true => if n { step~(b) } else { x }, _ => x }
  let e = if true { (par i in 0..<2 { step~(d) })[0] } else { x }
  prev~(if c { step~(e).up~(2).down~(2) } else { x })
}";
    BRANCHES.with(|r| r.take());
    let a = crate::tests::check(src);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let id = crate::tests::own_def(&a, "f");
    let f = a.plan(crate::FlowId::decl(id)).unwrap();
    let marked = BRANCHES.with(|r| r.take());
    let mut counts = [0; 2];
    for node in &f.nodes {
        if !matches!(node.kind, super::PlanKind::Instance { .. }) {
            continue;
        }
        let guards: Vec<_> = node.guards.iter().filter(|g| g.cond.is_none()).collect();
        let mut seen = 0;
        for &(_, _, inside) in marked.iter().filter(|&&(d, e, _)| d == id && e == node.expr) {
            assert_eq!(guards.len(), usize::from(inside), "{}", node.path);
            seen += 1;
        }
        assert!(seen > 0);
        counts[guards.len()] += 1;
    }
    assert_eq!(counts, [1, 5]);
}

#[test]
fn an_argument_refusal_stays_at_the_call_inside_an_inner_let() {
    let mut messages = Vec::new();
    for body in ["ss~(x, mk(n))", "let y = ss~(x, mk(n))\n    y"] {
        let src = format!(
            "fn mk(n: U32) -> F32 {{ F32.from(n) }}
flow ss(x: F32 at sample, c: F32 at sample) -> F32 at sample {{ x * c }}
pub flow f(x: F32 at sample, gate: Bool at sample, n: U32 at init) -> F32 at sample {{
  if gate {{ {body} }} else {{ x }}
}}"
        );
        let a = crate::tests::check(&src);
        let [d] = &a.diagnostics[..] else { panic!("{body}: {:?}", a.diagnostics) };
        assert_eq!((d.code, d.span.text_in(&src)), (Code::E0815, "mk(n)"));
        messages.push(d.message.clone());
    }
    assert_eq!(messages[0], messages[1]);
}

#[test]
fn an_event_argument_through_two_lets_keeps_the_branch_error_of_the_part() {
    let src = "flow ev(x: F32 at sample, m: F32 at event) -> F32 at sample { x * m }
pub flow f(x: F32 at sample, gate: Bool at sample, m: F32 at event) -> F32 at sample {
  if gate {
    let v = m * 2.0
    let w = v
    ev~(x, w)
  } else { x }
}";
    let a = crate::tests::check(src);
    let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
    assert_eq!((d.code, d.span.text_in(src)), (Code::E0815, "ev~(x, w)"));
    assert!(d.message.contains("takes events from outside"));
}

#[test]
fn an_event_argument_through_inner_names_needs_no_default_at_sample() {
    let value = "Note { vel: m.vel * 2.0 }";
    let two = format!("let v = {value}\n    let w = v\n    ");
    let three = format!("let v = {value}\n    let u = v\n    let w = u\n    ");
    let mut messages = Vec::new();
    for (outer, inner, arg) in [("", "", value), (&two, "", "w"), ("", &two, "w"), ("", &three, "w")] {
        let call = format!("ev~(x, {arg})");
        let src = format!(
            "pub struct Note {{ vel: F32 }}
flow ev(x: F32 at sample, m: Note at event) -> F32 at sample {{ x * m.vel }}
pub flow f(x: F32 at sample, gate: Bool at sample, m: Note at event) -> F32 at sample {{
  {outer}if gate {{ {inner}{call} }} else {{ x }}
}}"
        );
        let a = crate::tests::check(&src);
        let [d] = &a.diagnostics[..] else { panic!("{src}: {:?}", a.diagnostics) };
        assert_eq!((d.code, d.span.text_in(&src)), (Code::E0815, call.as_str()), "{src}");
        assert!(d.message.contains("takes events from outside"));
        messages.push(d.message.clone());
    }
    assert!(messages.iter().all(|m| m == &messages[0]));
}

#[test]
fn an_ordinary_read_beside_an_event_argument_still_needs_default() {
    let src = "pub struct Note { vel: F32 }
flow ev(x: F32 at sample, m: Note at event) -> F32 at sample { x * m.vel }
pub flow f(x: F32 at sample, gate: Bool at sample, m: Note at event) -> F32 at sample {
  if gate {
    let v = m
    let w = v
    ev~(x, w) + (w at sample).vel
  } else { x }
}";
    let a = crate::tests::check(src);
    let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
    assert_eq!((d.code, d.span.text_in(src)), (Code::E0816, "m"));
}

#[test]
fn an_inner_computation_only_read_at_param_waits_for_argument_evaluation() {
    let src = "fn mk(n: U32) -> F32 { F32.from(n) }
flow pp(x: F32 at sample, c: F32 at param) -> F32 at sample { x * c }
pub flow f(x: F32 at sample, gate: Bool at sample, n: U32 at init) -> F32 at sample {
  if gate {
    let g = mk(n)
    let h = g
    pp~(x, h)
  } else { x }
}";
    let a = crate::tests::check(src);
    let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
    assert_eq!(d.code, Code::E0200);
}

/// S-1636: neither a part outside the arm nor an ordinary read in it
/// raises the binding to the sample clock of the selection.
#[test]
fn only_a_part_inside_the_arm_raises_its_binding() {
    for (body, hoisted) in [
        ("if gate { pp~(x, match E.A(p) { E.A(v) => { let z = v\n z }, _ => 0.0 }) } else { x }", false),
        ("match E.A(p) { E.A(v) if gate => { let y = v\n let c = y at param\n c + x }, _ => x }", true),
    ] {
        let src = format!(
            "flow pp(x: F32 at sample, c: F32 at param) -> F32 at sample {{ x * c }}
enum E {{ A(F32), B }}
pub flow f(x: F32 at sample, gate: Bool at sample, p: F32 at param) -> F32 at sample {{
  {body}
}}"
        );
        let a = crate::tests::check(&src);
        assert!(a.diagnostics.is_empty(), "{src}: {:?}", a.diagnostics);
        // Only the scrutinee moves. The two statements stay under the guard.
        let f = a.plan(crate::FlowId::decl(crate::tests::own_def(&a, "f"))).unwrap();
        let parts: Vec<_> = f.hoists.iter().map(|h| h.span.text_in(&src)).collect();
        assert_eq!(parts, if hoisted { vec!["E.A(p)"] } else { vec![] });
    }
}

#[test]
fn the_first_ordinary_read_reports_the_branch_error() {
    let src = "fn mk(n: U32) -> F32 { F32.from(n) }
pub flow f(x: F32 at sample, gate: Bool at sample, n: U32 at init) -> F32 at sample {
  if gate {
    let c = mk(n)
    let a = c + x
    c + a
  } else { x }
}";
    let a = crate::tests::check(src);
    let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
    assert_eq!((d.code, d.span.text_in(src)), (Code::E0815, "c"));
    assert_eq!(d.span.start as usize, src.find("c + x").unwrap());
}

#[test]
fn feedback_is_an_ordinary_read_even_beside_a_part() {
    let prev = "prev~((^y) at sample)";
    for (delay, tail) in
        [(prev, "pp~(x, y) + a"), (prev, "a"), (prev, "y + a"), ("delay~((^y) at sample, 4)", "pp~(x, y) + a")]
    {
        let src = format!(
            "fn mk(n: U32) -> F32 {{ F32.from(n) }}
flow pp(x: F32 at sample, c: F32 at param) -> F32 at sample {{ x * c }}
pub flow f(x: F32 at sample, gate: Bool at param, n: U32 at init) -> F32 at sample {{
  let o = {{ let a = {delay}
    let y = if gate {{ mk(n) }} else {{ 0.0 }}
    {tail} }}
  o
}}"
        );
        let a = crate::tests::check(&src);
        let [d] = &a.diagnostics[..] else { panic!("{src}: {:?}", a.diagnostics) };
        assert_eq!((d.code, d.span.text_in(&src)), (Code::E0815, "(^y)"), "{src}");
    }
}

#[test]
fn a_branch_error_through_inner_lets_keeps_the_direct_read_and_message() {
    let prev = "let a = prev~((^y) at sample)";
    let part = "pp~(x, y) + a";
    for (before, tail, read) in [
        (prev, part, "(^y)"),
        (prev, "a", "(^y)"),
        (prev, "y + a", "(^y)"),
        ("let a = delay~((^y) at sample, 4)", part, "(^y)"),
        ("", "let z = y\n    pp~(x, z) + y", "y }"),
        ("", "let z = y\n    pp~(x, z) + z", "z }"),
        ("", "let _ = y\n    pp~(x, y)", "y\n"),
        ("", "x", "if gate"),
    ] {
        let mut direct = None;
        for value in ["mk(n)", "let q = mk(n)\n      q", "let q = mk(n)\n      let r = q\n      let s = r\n      s"] {
            let src = format!(
                "fn mk(n: U32) -> F32 {{ F32.from(n) }}
flow pp(x: F32 at sample, c: F32 at param) -> F32 at sample {{ x * c }}
pub flow f(x: F32 at sample, gate: Bool at param, n: U32 at init) -> F32 at sample {{
  let o = {{ {before}
    let y = if gate {{ {value} }} else {{ 0.0 }}
    {tail} }}
  o
}}"
            );
            let a = crate::tests::check(&src);
            let [d] = &a.diagnostics[..] else { panic!("{src}: {:?}", a.diagnostics) };
            assert_eq!(d.code, Code::E0815, "{src}");
            assert_eq!(d.span.start as usize, src.find(read).unwrap(), "{src}");
            let found = if read == "if gate" {
                format!("if gate {{ {value} }} else {{ 0.0 }}")
            } else {
                read.split_whitespace().next().unwrap().to_owned()
            };
            assert_eq!(d.span.text_in(&src), found, "{src}");
            assert_eq!(&d.message, direct.get_or_insert_with(|| d.message.clone()), "{src}");
        }
    }
}

#[test]
fn an_inner_event_value_needs_default_only_for_the_field_read_faster() {
    for tail in ["v.vel + x", "ev~(x, v) + v.vel", "let w = v\n    ev~(x, w) + v.vel"] {
        let src = format!(
            "pub struct Note {{ vel: F32 }}
flow ev(x: F32 at sample, m: Note at event) -> F32 at sample {{ x * m.vel }}
pub flow f(x: F32 at sample, m: Note at event) -> F32 at sample {{
  let o = {{ let v = Note {{ vel: m.vel }}
    {tail} }}
  o
}}"
        );
        let a = crate::tests::check(&src);
        assert!(a.diagnostics.is_empty(), "{src}: {:?}", a.diagnostics);
    }
}

#[test]
fn an_event_argument_has_no_note_about_init_or_param_before_the_branch() {
    use super::{ClockStage, Reason, lets};
    let src = "flow f(m: I32 at event) -> I32 at sample { m }";
    let ast = onsa_syntax::parse(onsa_diag::FileId(0), src).ast;
    let expr = onsa_syntax::ast::ExprId(0);
    let arg = lets::Argument { reach: 0, at: ClockStage::Event(crate::clock::EventSrc::input(0)), expr };
    for reason in [Reason::OutOfScope, Reason::TwoEvaluations] {
        let d = reason.argument(&ast, arg).diagnostic(ast.expr(expr).span);
        assert_eq!(d.code, Code::E0200);
        assert_eq!(d.notes[0].span, Some(ast.expr(expr).span));
        assert_eq!(d.notes[0].message, "write it directly or move the `let` outside the block");
    }
}
