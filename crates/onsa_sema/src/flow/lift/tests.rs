//! Tests of the lift into a `let` (§11.5, S-1172): the name of the new
//! `let`, which no name of the body, of the heading or of the module has;
//! where it is inserted (right before the statement, at the indent of its
//! first line); and which bindings remain visible at the destination.

use onsa_diag::{Code, Diagnostic};

use crate::tests::check;

const HEAD: &str = "pub flow acc(x: F32 at sample) -> F32 at sample {\n  let y = x + prev~(^y)\n  y\n}\n\n\
pub rt fn pair_sum(xs: [F32; 2]) -> F32 {\n  xs[0] + xs[1]\n}\n\n";

/// The one diagnostic of `HEAD` and `src`, and the text of both.
fn the_error(src: &str) -> (Diagnostic, String) {
    let text = format!("{HEAD}{src}");
    let a = check(&text);
    let [d] = &a.diagnostics[..] else { panic!("one diagnostic expected: {:?}\n{text}", a.diagnostics) };
    (d.clone(), text)
}

/// Whether a candidate is the lift into a `let` (the one that inserts a
/// `let`).
fn is_lift(fix: &onsa_diag::Fix) -> bool {
    fix.edits().iter().any(|e| e.replace.starts_with("let "))
}

/// The text after the lift candidate of the one error of `src`, which has
/// the code `code`; and that text has no diagnostic.
fn lifted(src: &str, code: Code) -> String {
    let (d, text) = the_error(src);
    assert_eq!(d.code, code, "{src}");
    let [fix] = &d.fixes.iter().filter(|f| is_lift(f)).collect::<Vec<_>>()[..] else {
        panic!("one lift expected: {:?}", d.fixes)
    };
    let after = onsa_diag::apply_text(&text, &fix.edits().iter().collect::<Vec<_>>()).expect("the candidate applies");
    let again = check(&after);
    assert!(again.diagnostics.is_empty(), "{:?}\n{after}", again.diagnostics);
    after
}

/// The candidates of the one error of `src`: its code, the number of its
/// candidates and of its lifts.
fn kinds(src: &str) -> (Code, usize, usize) {
    let (d, _) = the_error(src);
    (d.code, d.fixes.len(), d.fixes.iter().filter(|f| is_lift(f)).count())
}

#[test]
fn the_name_is_none_of_the_body_the_heading_and_the_module() {
    // `prev_0` a parameter, `prev_1` a `let`, `prev_2` a function of the
    // module, `prev_3` the index of a `par`, `prev_4` a binding of an arm
    let src = "pub fn prev_2(v: F32) -> F32 { v }

pub flow f(prev_0: F32 at sample, c: Bool at sample) -> F32 at sample {
  let prev_1 = prev_0 * 2.0
  let ys = par prev_3 in 0 ..< 2 { prev~(prev_0 * F32.from(prev_3)) }
  let o: Option[F32] = if prev_0 > 2.0 { Some(prev_0) } else { None }
  let z = match o { Some(prev_4) => prev_4, None => 0.0 }
  if c { prev~(prev_1) } else { ys[0] + z }
}
";
    let want = src.replace("  if c { prev~(prev_1) }", "  let prev_5 = prev~(prev_1)\n  if c { prev_5 }");
    assert_eq!(lifted(src, Code::E0811), format!("{HEAD}{want}"));
}

#[test]
fn the_name_is_of_the_kind_of_the_node() {
    // a flow instance is named after its flow, a `par` is `par`
    let src = "pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {
  if c { 0.0 } else if acc~(x) > 0.0 { x } else { 0.0 }
}
";
    let want = src.replace("  if c { 0.0 } else if acc~(x)", "  let acc_0 = acc~(x)\n  if c { 0.0 } else if acc_0");
    assert_eq!(lifted(src, Code::E0811), format!("{HEAD}{want}"));
    let src = "pub flow f(x: F32 at sample) -> Bool at sample {
  x > 0.0 && pair_sum(par i in 0 ..< 2 { prev~(x * F32.from(i)) }) > 1.0
}
";
    let want = "pub flow f(x: F32 at sample) -> Bool at sample {
  let par_0 = par i in 0 ..< 2 { prev~(x * F32.from(i)) }
  x > 0.0 && pair_sum(par_0) > 1.0
}
";
    assert_eq!(lifted(src, Code::E0806), format!("{HEAD}{want}"));
}

#[test]
fn the_let_stands_right_before_the_statement_at_the_indent_of_its_first_line() {
    // the output of several lines, at an indent of 4: the thing is on a
    // later line of the statement, which alone changes
    let src = "pub flow f(x: F32 at sample, k: U32 at sample) -> F32 at sample {
    let a = x * 2.0
    match k {
      0 => a + prev~(x),
      _ => a,
    }
}
";
    let want =
        src.replace("    match k {", "    let prev_0 = prev~(x)\n    match k {").replace("a + prev~(x)", "a + prev_0");
    assert_eq!(lifted(src, Code::E0811), format!("{HEAD}{want}"));
    // a `let` of several lines, after another `let`: before it, not before
    // the first statement
    let src = "pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {
  let b = x * 2.0
  let a = if c {
    prev~(x)
  } else {
    b
  }
  a + b
}
";
    let want = src.replace("  let a = if c {\n    prev~(x)", "  let prev_0 = prev~(x)\n  let a = if c {\n    prev_0");
    assert_eq!(lifted(src, Code::E0811), format!("{HEAD}{want}"));
}

#[test]
fn a_thing_that_reads_a_previous_value_is_moved() {
    // `^y` is read before its `let` too (§11.2)
    let src = "pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {
  let y = if c { prev~(^y) } else { x }
  y
}
";
    let want = src.replace("  let y = if c { prev~(^y) }", "  let prev_0 = prev~(^y)\n  let y = if c { prev_0 }");
    assert_eq!(lifted(src, Code::E0811), format!("{HEAD}{want}"));
}

#[test]
fn no_lift_where_the_let_would_not_see_what_the_thing_reads() {
    let opt = "let o: Option[F32] = if x > 2.0 { Some(x) } else { None }";
    // a branch that reads a binding of its arm: no candidate
    let arm = format!(
        "pub flow f(x: F32 at sample) -> F32 at sample {{\n  {opt}\n  match o {{\n    Some(v) => prev~(v),\n    None => 0.0,\n  }}\n}}\n"
    );
    assert_eq!(kinds(&arm), (Code::E0811, 0, 0));
    // a guard that reads one: no candidate
    let guard = format!(
        "pub flow f(x: F32 at sample) -> F32 at sample {{\n  {opt}\n  match o {{\n    Some(v) if prev~(v) > 0.5 => v,\n    _ => 0.0,\n  }}\n}}\n"
    );
    assert_eq!(kinds(&guard), (Code::E0811, 0, 0));
    let inner = "pub flow f(x: F32 at sample) -> F32 at sample {
  if x > 0.0 { let a = x + 1.0
    { if a > 1.0 { prev~(a) } else { a } } } else { x }
}
";
    assert_eq!(kinds(inner), (Code::E0811, 0, 0));
}

#[test]
fn lifts_stay_in_the_replication() {
    let branch = "pub flow f(x: F32 at sample, c: Bool at sample) -> [F32; 2] at sample {
  par i in 0 ..< 2 { if c { prev~(x) } else { F32.from(i) } }
}
";
    assert!(lifted(branch, Code::E0811).contains("0 ..< 2 { let prev_0 = prev~(x)"));
    let right = "pub flow f(x: F32 at sample) -> [Bool; 2] at sample {
  par i in 0 ..< 2 { x > F32.from(i) && acc~(x) > 1.0 }
}
";
    assert!(lifted(right, Code::E0806).contains("0 ..< 2 { let acc_0 = acc~(x)"));
}

#[test]
fn lift_before_the_inner_let_or_tail_outside_every_forbidden_place() {
    let src = "pub flow f(x: F32 at sample) -> F32 at sample {
  { let a = x + 1.0
    { let b = if x > 0.0 { { if a > 1.0 { prev~(a) } else { x } } } else { a }
      b } }
}
";
    assert!(lifted(src, Code::E0811).contains("{ let prev_0 = prev~(a)\n    let b = if"));
    let src = "pub flow f(x: F32 at sample) -> Bool at sample {
  match x { v => { v > 0.0 && acc~(v) > 1.0 } }
}
";
    assert!(lifted(src, Code::E0806).contains("v => { let acc_0 = acc~(v)"));
    let src = "pub flow f(x: F32 at sample) -> F32 at sample {
  prev~({ let a = x + 1.0
    if x > 0.0 { prev~(a) } else { x } })
}
";
    // The only block that sees a is in the first argument of a delay.
    assert_eq!(kinds(src), (Code::E0811, 0, 0));
}

/// No lift takes a `^name` out of the first argument of the delay around it
/// (§11.2, E0801): in a branch, a guard or the right of `&&`, in the `d` of a
/// delay or out of any delay in a `par`; one in the first argument of a delay
/// lifted with it stays in it.
#[test]
fn no_lift_takes_a_past_value_out_of_its_delay() {
    let flow = |sig: &str, body: &str| {
        format!(
            "pub flow f(x: F32 at sample, c: Bool at sample, k: I32 at sample) -> F32 at sample {{\n  let z = prev~({body})\n  let y{sig} = z + x\n  y\n}}\n"
        )
    };
    let forms = [
        ("if c { vdelay~(x, ^y, 8) } else { 0.0 }", Code::E0811),
        ("if ^y > 0.0 { (par i in 0 ..< 2 { acc~(x) + ^y })[0] } else { 0.0 }", Code::E0811),
        ("match k { 0 if vdelay~(x, ^y, 8) > 0.0 => 1.0, _ => 0.0 }", Code::E0811),
        ("if c && vdelay~(x, ^y, 8) > 0.0 { 1.0 } else { 0.0 }", Code::E0806),
    ];
    for (body, code) in forms {
        assert_eq!(kinds(&flow("", body)), (code, 0, 0), "{body}");
    }
    let src = flow(": F32", "if c { prev~(^y) } else { 0.0 }");
    let want =
        src.replace("  let z = prev~(if c { prev~(^y) }", "  let prev_0 = prev~(^y)\n  let z = prev~(if c { prev_0 }");
    assert_eq!(lifted(&src, Code::E0811), format!("{HEAD}{want}"));
}

#[test]
fn under_a_replication_are_its_body_and_its_range() {
    // of the AST alone: the walk reports the E0811 of a `par` with state
    // before the things of its body
    let text = "pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {
  wrap(prev~(x), par i in 0 ..< acc~(x) { acc~(x) }, par j in 0 ..< 2 { lp~(x) })
}
";
    let parsed = onsa_syntax::parse(onsa_diag::FileId(0), text);
    let ast = &parsed.ast;
    let find = |src: &str, nth: usize| {
        let ids = (0..ast.exprs.len() as u32).map(onsa_syntax::ast::ExprId);
        let mut ids = ids.filter(|&e| ast.expr(e).span.text_in(text) == src);
        ids.nth(nth).unwrap_or_else(|| panic!("no {src} {nth}"))
    };
    let root = find(&text[text.find("wrap(").unwrap()..text.find(" })\n").unwrap() + 3], 0);
    let under_par = |thing| {
        let around = super::around(ast, root, thing);
        assert_eq!(around.first(), Some(&root), "the walk starts at the root");
        around.iter().any(|&x| matches!(ast.expr(x).kind, onsa_syntax::ast::ExprKind::Par { .. }))
    };
    assert!(!under_par(find("prev~(x)", 0)));
    assert!(under_par(find("acc~(x)", 0)), "the range of a `par`");
    assert!(under_par(find("acc~(x)", 1)), "the body of a `par`");
    assert!(under_par(find("lp~(x)", 0)), "the body of a `par`");
    let par = find(&text[text.find("par j").unwrap()..text.find(" })\n").unwrap() + 2], 0);
    assert!(!under_par(par), "a `par` itself is not under it");
}

#[test]
fn the_name_of_a_flow_that_ends_with_an_underscore_has_no_double_underscore() {
    // `foo__0` would be E0320 (§2.3), a name-stage error left by the fix
    let src = "pub flow foo_(x: F32 at sample) -> F32 at sample {\n  x\n}\n\n\
pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {\n  if c { 0.0 } else if foo_~(x) > 0.0 { x } else { 0.0 }\n}\n";
    let after = lifted(src, Code::E0811);
    assert!(after.contains("let foo_0 = foo_~(x)"), "{after}");
}

/// The lift of a chain out of a later condition of a chain computes it on
/// the ticks of its frame (§11.9), which its title names; of the `sample` of
/// the body, as of a call with no modifier, `every sample`.
#[test]
fn the_lift_of_a_chain_names_the_tick_it_runs_on() {
    for (chain, per) in [
        ("lp~(p).down~(2) at sample", "tick of `sample / 2`"),
        ("lp~(p).up~(2).down~(4) at sample", "tick of `sample / 2`"),
        ("lp~(p).down~(2).up~(2)", "sample"),
        ("lp~(p)", "sample"),
    ] {
        let src = format!(
            "pub flow lp(x: F32 at sample) -> F32 at sample {{\n  x\n}}\n\n\
pub flow f(p: F32 at param, c: Bool at sample) -> F32 at sample {{\n  if c {{ 0.0 }} else if ({chain}) > 0.0 {{ 1.0 }} else {{ 0.0 }}\n}}\n"
        );
        let (d, _) = the_error(&src);
        assert_eq!(d.code, Code::E0811, "{chain}");
        let title = format!("compute it on every {per} in a new `let lp_0`");
        assert!(d.fixes.iter().any(|f| f.title().starts_with(&title)), "{chain}: {:?}", d.fixes);
    }
}

/// A delay counts the ticks of its first argument (§11.4), not walked when
/// it is in error (S-1189): its lift names no tick.
#[test]
fn the_lift_of_a_delay_names_no_tick() {
    let src = "pub flow f(p: F32 at param, c: Bool at sample) -> F32 at sample {\n  if c { prev~(p at (sample / 4)) at sample } else { 0.0 }\n}\n";
    let (d, _) = the_error(src);
    assert_eq!(d.code, Code::E0811);
    let title = "compute it in a new `let prev_0` before this statement";
    assert!(d.fixes.iter().any(|f| f.title() == title), "{:?}", d.fixes);
}

#[test]
fn a_lift_out_of_a_delay_must_take_a_delay_with_a_past_read() {
    let src = "pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {
  let y = prev~({
    if c { prev~(^y) } else { x }
  })
  y
}";
    assert!(lifted(src, Code::E0811).contains("let prev_0 = prev~(^y)\n  let y = prev~({"));
    // Only the enclosing delay covers this read, outside the inner delay.
    let src = src.replace("prev~(^y)", "(par i in 0 ..< 2 { prev~(x) + ^y })[0]");
    assert_eq!(kinds(&src), (Code::E0811, 0, 0));
}

#[test]
fn a_branch_lift_does_not_promise_every_sample() {
    let src = "pub flow f(x: F32 at sample) -> Bool at sample {
  if x > 0.0 { x > 1.0 && acc~(x) > 0.0 } else { false }
}";
    let (d, _) = the_error(src);
    assert!(!d.fixes[0].title().contains("every sample"));
    assert!(lifted(src, Code::E0806).contains("{ let acc_0"));
    let lost = "pub flow f(x: F32 at sample) -> Bool at sample {
  x > 0.0 && ({ let t = x * 2.0
               acc~(t) > 0.0 })
}";
    let (d, _) = the_error(lost);
    assert!(d.fixes.is_empty());
    assert!(d.notes.iter().any(|n| n.message.contains("binding") && !n.message.contains("the branch")));
}

#[test]
fn a_reset_moves_out_of_the_branch_and_runs_on_every_sample() {
    let (d, _) = the_error(
        "pub flow f(x: F32 at sample, g: Bool at sample) -> Bool at sample {
  if g { g && acc~(x).reset_if~(g) > 0.0 } else { false }
}",
    );
    assert_eq!(d.code, Code::E0806);
    assert!(d.fixes[0].title().contains("on every sample"));
}

#[test]
fn a_blocked_lift_only_suggests_a_wrapper_where_a_flow_can_run() {
    let local = "{ let t = x * 2.0\n acc~(t) > 0.0 }";
    for (body, code, reason, wrap) in [
        ("if g { let t = x * 2.0\n prev~(t) > 0.0 } else { false }", Code::E0811, "binding", true),
        ("if g { @mem(bulk) let d = delay~(x, 4800)\n d > 0.0 } else { false }", Code::E0811, "@mem(bulk)", true),
        (
            "if g { let t = x\n @mem(bulk) let d = delay~(t, 4800)\n d > 0.0 } else { false }",
            Code::E0811,
            "@mem(bulk)",
            true,
        ),
        ("g && (LOCAL)", Code::E0806, "binding", false),
        ("g || (LOCAL)", Code::E0806, "binding", false),
        ("match g { true if (LOCAL) => true, _ => false }", Code::E0811, "binding", false),
        ("if g { true } else if (LOCAL) { true } else { false }", Code::E0811, "binding", false),
        ("let y = prev~(if ^y { LOCAL } else { g })\n y", Code::E0811, "binding", false),
        (
            "let z = prev~({ if g { 0.0 } else if (par i in 0 ..< 2 { ^y + prev~(x) })[0] > 0.0 { 1.0 } else { 2.0 } })\n let y = z + x\n y > 0.0",
            Code::E0811,
            "^name",
            false,
        ),
    ] {
        let body = body.replace("LOCAL", local);
        let (d, _) =
            the_error(&format!("pub flow f(x: F32 at sample, g: Bool at sample) -> Bool at sample {{\n  {body}\n}}"));
        assert_eq!(d.code, code, "{body}");
        assert!(d.fixes.is_empty(), "{body}");
        let notes = d.notes.iter().map(|n| n.message.as_str()).collect::<Vec<_>>().join(" ");
        assert!(notes.contains(reason) && notes.contains("keep it running"), "{body}: {notes}");
        assert_eq!(notes.contains("in a flow"), wrap, "{body}: {notes}");
    }
}

#[test]
fn the_guard_lift_stays_in_the_branch_only_for_a_plain_call_and_choice() {
    let head = "flow pack(x: F32 at sample) -> F32 at (sample * 2) { [x, x] }
flow take(v: F32 at (sample * 2)) -> [F32; 2] at sample { v }
pub flow f(x: F32 at sample, c: Bool at sample, g: Bool at sample, k: Bool at (sample / 4)) -> F32 at sample {";
    for (choice, expr, inside) in [
        ("k", "acc~(x)", false),
        ("g", "acc~(prev~(x))", false),
        ("g", "acc~(x).when~(c)", true),
        ("g", "take~(pack~(x))[0]", false),
    ] {
        let src = format!(
            "{head}
  let v = if {choice} {{
    let u = match c {{ true if {expr} > 0.0 => x, _ => 0.0 }}
    {choice}
  }} else {{ false }}
  x
}}"
        );
        let (d, text) = the_error(&src);
        assert_eq!(d.code, Code::E0811);
        let [fix] = &d.fixes[..] else { panic!("{d:?}") };
        let insert = fix.edits().iter().find(|e| e.replace.starts_with("let ")).unwrap();
        let before = if inside { "let u =" } else { "let v =" };
        assert_eq!(insert.span.start as usize, text.find(before).unwrap(), "{src}");
        assert_eq!(fix.title().contains("on every sample"), !inside, "{src}");
    }
}

#[test]
fn a_past_choice_suggests_taking_out_the_match_even_without_a_lift() {
    for (mark, expr, blocked) in [
        ("", "acc~(x)", false),
        ("", "acc~(q)", true),
        ("", "(par i in 0 ..< 2 { ^y + acc~(x) })[0]", true),
        ("@mem(bulk) ", "acc~(x)", true),
    ] {
        let (d, _) = the_error(&format!(
            "pub flow f(x: F32 at sample) -> F32 at sample {{
  {mark}let y = prev~(match (^y > 0.0, x) {{ (true, q) => {expr}, _ => x }})
  y
}}"
        ));
        assert_eq!(d.code, Code::E0811);
        assert_eq!(d.fixes.is_empty(), blocked);
        assert!(
            d.notes.iter().any(|n| n.message.starts_with("take the `if` / `match` into a `let` below")
                && n.message.contains("prev~(^t)")),
            "{expr}: {:?}",
            d.notes
        );
    }
}

#[test]
fn only_bulk_blocks_the_lift_of_a_marked_initializer() {
    for attr in ["@mem", "@mem(hot)", "@mem(nope)", "@mem(bulk)"] {
        let (d, _) = the_error(&format!(
            "pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {{
  {attr} let d = if c {{ delay~(x, 4800) }} else {{ x }}
  d
}}"
        ));
        assert_eq!(d.code, Code::E0811);
        assert_eq!(d.fixes.len(), usize::from(attr != "@mem(bulk)"), "{attr}");
        assert_eq!(d.message.contains("Move it to a `let`"), !d.fixes.is_empty(), "{attr}");
    }
}

#[test]
fn a_slow_choice_or_delay_input_precludes_the_wrapper() {
    for expr in [
        "if k { prev~(x) } else { x }",
        "if k { if c { prev~(x) } else { x } } else { x }",
        "if c { prev~(y) at sample } else { x }",
    ] {
        let (d, _) = the_error(&format!(
            "pub flow f(x: F32 at sample, y: F32 at (sample / 4), k: Bool at (sample / 4), c: Bool at sample) -> F32 at sample {{
  {expr}
}}"
        ));
        assert_eq!(d.code, Code::E0811);
        assert_eq!(d.fixes.len(), 1);
        assert!(!d.notes.iter().any(|n| n.message.contains("in a flow")), "{expr}");
    }
}
