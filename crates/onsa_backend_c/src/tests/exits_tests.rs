//! The C of an `Exits` of `()` (W8-06 U4, `emit/fns/stmt.rs`): its arms one
//! after another, each a block of its own, and a `Leave` a forward `goto` to
//! the label after them, which is put out when one goes to it (no
//! `-Wunused-label`). The labels of a function are apart, and no flag is set.
//! Of a value (U5), a `Leave` writes its value where that of its `Exits`
//! goes (`dest.rs`), then goes: no temporary between.

use onsa_core::*;

use super::{body_of_f, e, emit_normal, enum_e, lit_i32, local, one_fn, sp};

fn i32t() -> CTy {
    Types::int(IntKind::I32)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn block(stmts: Vec<Stmt>) -> Block {
    Block { stmts, value: None }
}

/// `l == k` of a local `l` of `I32`.
fn is(l: u32, k: i128) -> Expr {
    e(Types::BOOL, ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(local(l, i32t())), rhs: Box::new(lit_i32(k)) })
}

/// `r = v`, of the local `r` of [`body`].
fn set(v: i128) -> Stmt {
    st(StmtKind::Assign(Place::Local(LocalId(2)), lit_i32(v)))
}

const LEAVE: fn() -> Stmt = || st(StmtKind::Leave(None));

/// The arm `if c { stmts }`.
fn arm(c: Expr, stmts: Vec<Stmt>) -> Block {
    block(vec![st(StmtKind::If(c, block(stmts), block(Vec::new())))])
}

/// The arm `if c { stmts; leave }`.
fn leaving(c: Expr, mut stmts: Vec<Stmt>) -> Block {
    stmts.push(LEAVE());
    arm(c, stmts)
}

fn exits(arms: Vec<Block>) -> Stmt {
    st(StmtKind::exits(sp(), arms))
}

/// The C of the body of `m.f(x: I32, y: I32) -> I32 { var r = 0; stmts; r }`,
/// whose locals after `r` (`LocalId(3)` on) are `more`.
fn body(stmts: Vec<Stmt>, more: Vec<Local>) -> String {
    let mut m = one_fn(i32t(), local(2, i32t()), vec![enum_e()]);
    let f = &mut m.fns[0];
    f.locals.push(Local::value("r", i32t()));
    f.locals.extend(more);
    let b = f.body.as_mut().unwrap();
    b.stmts = std::iter::once(st(StmtKind::Let(LocalId(2), lit_i32(0)))).chain(stmts).collect();
    body_of_f(&emit_normal(m)).to_string()
}

/// The labels of `c` in their order, each with the number of `goto`s to
/// it: each is put out once, after every `goto` to it, and has one; no
/// flag of an `Exits` is set.
fn labels(c: &str) -> Vec<(String, usize)> {
    let lines: Vec<&str> = c.lines().map(str::trim).collect();
    let mut out: Vec<(String, usize)> = Vec::new();
    for (at, l) in lines.iter().enumerate() {
        if let Some(name) = l.strip_suffix(":;") {
            assert!(!out.iter().any(|(n, _)| n == name), "{name} twice:\n{c}");
            let gotos = lines[..at].iter().filter(|g| **g == format!("goto {name};")).count();
            assert!(gotos > 0, "{name} unused:\n{c}");
            out.push((name.to_string(), gotos));
        }
        if let Some(name) = l.strip_prefix("goto ").and_then(|g| g.strip_suffix(';')) {
            assert!(lines[at + 1..].contains(&format!("{name}:;").as_str()), "{name} backward:\n{c}");
        }
    }
    assert!(!c.contains("onsa__done") && !c.contains("bool "), "{c}");
    out
}

fn named(xs: &[(&str, usize)]) -> Vec<(String, usize)> {
    xs.iter().map(|(n, k)| (n.to_string(), *k)).collect()
}

/// Each arm is a block of its own, and its `Leave` the `goto` at its end:
/// an arm of no guard is `if (t) { …; goto … }`, the chain of comparisons
/// with literals C may make a `switch` of.
#[test]
fn each_arm_is_a_block_and_its_leave_a_goto() {
    let c = body(vec![exits(vec![leaving(is(0, 0), vec![set(1)]), leaving(is(0, 1), vec![set(2)])])], vec![]);
    assert_eq!(labels(&c), named(&[("onsa__m1", 2)]));
    let arm = |k: &str, v: &str| {
        format!("{{\n    if (x == INT32_C({k})) {{\n      r = INT32_C({v});\n      goto onsa__m1;\n    }}\n  }}\n")
    };
    assert!(c.contains(&format!("{}  {}  onsa__m1:;", arm("0", "1"), arm("1", "2"))), "{c}");
}

/// An `Exits` in an arm of another has a label of its own, put out inside
/// that arm before the `goto` that leaves it.
#[test]
fn a_nested_exits_has_a_label_of_its_own() {
    let inner = exits(vec![leaving(is(1, 1), vec![set(1)]), leaving(is(1, 2), vec![set(2)])]);
    let c = body(vec![exits(vec![leaving(is(0, 0), vec![inner, set(3)]), leaving(is(0, 4), vec![set(4)])])], vec![]);
    assert_eq!(labels(&c), named(&[("onsa__m1", 2), ("onsa__m2", 2)]));
    assert!(c.find("onsa__m1:;") < c.find("goto onsa__m2;"), "{c}");
}

/// Two `Exits` of a function have two labels.
#[test]
fn two_exits_of_a_function_have_two_labels() {
    let one = || exits(vec![leaving(is(0, 0), vec![set(1)]), leaving(is(0, 1), vec![set(2)])]);
    let c = body(vec![one(), one()], vec![]);
    assert_eq!(labels(&c), named(&[("onsa__m1", 2), ("onsa__m2", 2)]));
}

/// An `Exits` in a loop: its label is in the body of the loop, and a
/// `continue` and a `break` of an arm are of the loop (R-554).
#[test]
fn an_exits_in_a_loop_leaves_the_arm_and_not_the_loop() {
    let arms = vec![
        arm(is(3, 1), vec![st(StmtKind::Continue(0))]),
        arm(is(3, 2), vec![st(StmtKind::Break(0))]),
        leaving(is(3, 3), vec![set(3)]),
        block(vec![set(9), LEAVE()]),
    ];
    let lo = lit_i32(0);
    let hi = lit_i32(4);
    let r#for = StmtKind::for_excluded(LocalId(3), lo, hi, block(vec![exits(arms), set(5)]));
    let c = body(vec![st(r#for)], vec![Local::value("i", i32t())]);
    assert_eq!(labels(&c), named(&[("onsa__m1", 2)]));
    let depth = |at: usize| c[..at].rfind('\n').map_or(0, |n| c[n + 1..].len() - c[n + 1..].trim_start().len());
    let (head, label) = (c.find("for (").unwrap(), c.find("onsa__m1:;").unwrap());
    assert!(depth(label) > depth(head) && c[label..].contains("r = INT32_C(5);"), "{c}");
    assert!(c.contains("continue;") && c.contains("break;") && !c.contains("onsa__break"), "{c}");
}

/// An `Exits` no `Leave` leaves puts out no label: C warns of one no
/// `goto` names.
#[test]
fn an_exits_no_leave_leaves_puts_out_no_label() {
    let ret = arm(is(0, 0), vec![st(StmtKind::Return(Some(lit_i32(7))))]);
    let c = body(vec![exits(vec![ret, block(vec![set(3)])])], vec![]);
    assert_eq!(labels(&c), named(&[]));
    assert!(!c.contains("goto") && c.contains("return INT32_C(7);"), "{c}");
}

/// `leave v` of an `I32`.
fn leave_v(v: i128) -> Stmt {
    st(StmtKind::Leave(Some(lit_i32(v))))
}

/// `exits arms` of `I32`.
fn of_value(arms: Vec<Block>) -> Expr {
    e(i32t(), ExprKind::Exits { arms })
}

/// The `Exits` of a value an assignment writes: each `Leave` writes the
/// local, then its `goto`.
#[test]
fn a_leave_writes_its_value_where_the_exits_goes_then_goes() {
    let v = of_value(vec![arm(is(0, 0), vec![leave_v(1)]), block(vec![leave_v(2)])]);
    let c = body(vec![st(StmtKind::Assign(Place::Local(LocalId(2)), v))], vec![]);
    assert_eq!(labels(&c), named(&[("onsa__m1", 2)]));
    assert!(c.contains("r = INT32_C(1);\n      goto onsa__m1;"), "{c}");
    assert!(c.contains("r = INT32_C(2);\n    goto onsa__m1;"), "{c}");
    assert!(!c.contains("onsa__t"), "{c}");
}

/// The `Exits` of a value a `let` names: declared, then written in its arms;
/// one in an arm of another, of a local of its own, its label apart.
#[test]
fn a_let_of_an_exits_is_written_in_its_arms_and_a_nested_one_in_its_own() {
    let inner = of_value(vec![arm(is(1, 1), vec![leave_v(10)]), block(vec![leave_v(20)])]);
    let t = || local(3, i32t());
    let outer = of_value(vec![
        arm(is(0, 0), vec![st(StmtKind::Let(LocalId(3), inner)), st(StmtKind::Leave(Some(t())))]),
        block(vec![leave_v(2)]),
    ]);
    let set_r = st(StmtKind::Assign(Place::Local(LocalId(2)), outer));
    let c = body(vec![set_r], vec![Local::value("t", i32t())]);
    assert_eq!(labels(&c), named(&[("onsa__m1", 2), ("onsa__m2", 2)]));
    assert!(c.contains("int32_t t;") && c.contains("t = INT32_C(10);") && c.contains("r = t;"), "{c}");
}

/// The `Exits` of a value whose value goes nowhere: a `Leave` evaluates
/// its value for nothing (a literal, nothing), then goes.
#[test]
fn an_exits_of_a_value_that_goes_nowhere_evaluates_its_leaves_alone() {
    let v = of_value(vec![arm(is(0, 0), vec![leave_v(1)]), block(vec![leave_v(2)])]);
    let c = body(vec![st(StmtKind::Expr(v))], vec![]);
    assert_eq!(labels(&c), named(&[("onsa__m1", 2)]));
    assert!(!c.contains("INT32_C(1)") && !c.contains("INT32_C(2)"), "{c}");
}
