//! The tests of the children of an expression (`stage::kids`, W8-06 Uc0/t, §11.3, §11.5): how each child is chosen (`Way`), and the one question that asks the clocks and the stages of a nested expression once (`flow::Asked`). The ways are
//! worked out from the text of §11.3 ("その位置を選ぶ条件") and §11.5 (the arms of a `match`, S-1131 for a `match~`).

use std::collections::HashMap;

use onsa_syntax::ast::{CallKind, ExprId, ExprKind};

use super::expr_tests::{def_named, is, with_checked};
use super::flow::{Asked, Clock, Instance, Known, Seen, clock_in};
use super::flow_tests::with_flow;
use super::sema_view::View;
use super::stage::{Kid, Way, in_branch, kids, stage_in};
use super::value::{IntKind, Value};

fn u32v(v: u32) -> Value {
    Value::int(IntKind::U32, i128::from(v))
}

/// The ways of the children of the output of the flow `f` of `src` (its `sample` input `x`, a `param` input `k` if it has one), in the order `kids` gives them, with the expression the output is.
fn ways_of(src: &'static str) -> (Vec<Option<Way>>, Vec<ExprId>, ExprId) {
    with_flow(src, "f", |view, def| {
        let (body, decl) = (view.body(def).expect("body"), view.flow(def).expect("flow"));
        let ExprKind::Block(b) = &body.ast.expr(decl.body).kind else { panic!("a body") };
        let tail = b.tail.expect("the output");
        let mut known: Known = HashMap::new();
        known.insert(body.input("x").expect("x"), Seen::both(Clock::Sample));
        if let Some(k) = body.input("k") {
            known.insert(k, Seen::both(Clock::Param));
        }
        let all = kids(&body, &known, tail, tail, Clock::Const).expect("kids");
        (all.iter().map(|k| k.way).collect(), all.iter().map(|k| k.expr).collect(), tail)
    })
}

/// The expressions of the output of `f` in `src` that the test names by what they are: the condition and the branches of an `if`, the sides of a binary operator.
fn parts_of(src: &'static str) -> Vec<ExprId> {
    with_flow(src, "f", |view, def| {
        let (body, decl) = (view.body(def).expect("body"), view.flow(def).expect("flow"));
        let ExprKind::Block(b) = &body.ast.expr(decl.body).kind else { panic!("a body") };
        let tail = b.tail.expect("the output");
        match &body.ast.expr(tail).kind {
            ExprKind::If { cond, then, else_, .. } => [*cond, *then].into_iter().chain(*else_).collect(),
            ExprKind::Binary { lhs, rhs, .. } => vec![*lhs, *rhs],
            ExprKind::Match { scrutinee, arms, .. } => std::iter::once(*scrutinee)
                .chain(arms.iter().flat_map(|a| a.guard.into_iter().chain([a.body])))
                .collect(),
            _ => panic!("not a form that has parts"),
        }
    })
}

#[test]
fn the_branches_of_an_if_are_chosen_by_its_condition_and_the_condition_is_not() {
    // §11.3: a branch is under the condition of its `if`: the `then` where it holds, the `else` where it does not. The condition is no position that a condition chooses.
    let src = "flow f(x: U32 at sample) -> U32 at sample { if x > 2 { x } else { 0 } }";
    let (ways, exprs, _) = ways_of(src);
    let p = parts_of(src);
    assert_eq!(exprs, p);
    assert_eq!(ways, [None, Some(Way::If { cond: p[0], want: true }), Some(Way::If { cond: p[0], want: false })]);
}

#[test]
fn the_right_side_of_and_is_chosen_by_the_left_side_true_and_of_or_false() {
    // §11.3: `a && b` evaluates `b` where `a` holds, `a || b` where it does not.
    let and = "flow f(x: U32 at sample) -> Bool at sample { (x > 1) && (x < 5) }";
    let (ways, _, _) = ways_of(and);
    let p = parts_of(and);
    assert_eq!(ways, [None, Some(Way::Short { lhs: p[0], want: true })]);
    let or = "flow f(x: U32 at sample) -> Bool at sample { (x > 1) || (x < 5) }";
    let (ways, _, _) = ways_of(or);
    let p = parts_of(or);
    assert_eq!(ways, [None, Some(Way::Short { lhs: p[0], want: false })]);
}

#[test]
fn the_guard_and_the_body_of_an_arm_of_a_match_are_chosen_by_the_arms_before_and_by_it() {
    // §11.5: the arms are tried from the top. The guard of the arm 0 is read where its pattern matches, the body of the arm 0 where it is taken, and so for the arm 1 (no guard) and the arm 2.
    let src = "flow f(x: U32 at sample) -> U32 at sample { match x { v if v > 3 => 1, 2 => 2, _ => 3 } }";
    let (ways, exprs, m) = ways_of(src);
    assert_eq!(exprs, parts_of(src));
    let want = [
        None,
        Some(Way::Guard { m, n: 0 }),
        Some(Way::Arm { m, n: 0 }),
        Some(Way::Arm { m, n: 1 }),
        Some(Way::Arm { m, n: 2 }),
    ];
    assert_eq!(ways, want);
}

#[test]
fn the_arms_of_a_match_tilde_are_no_condition_position_and_bind_where_taken() {
    // §11.5, S-1131: every arm of a `match~` is evaluated, so the bodies are chosen by no condition but bind (`Binds`); the guard is chosen as in a `match`.
    let src = "flow f(x: U32 at sample) -> U32 at sample { match~ x { v if v > 3 => prev~(v), _ => prev~(x + 1) } }";
    let (ways, exprs, m) = ways_of(src);
    assert_eq!(exprs, parts_of(src));
    assert_eq!(ways, [None, Some(Way::Guard { m, n: 0 }), Some(Way::Binds { m, n: 0 }), Some(Way::Binds { m, n: 1 })]);
}

#[test]
fn a_later_condition_of_an_if_tilde_is_chosen_by_the_ones_before_and_the_branches_by_none() {
    // §11.3: the first condition of an `if~` is read at once, a later one only where the conditions before it are false (S-1094 (1)); the branches are all evaluated.
    let src = "flow f(x: U32 at sample) -> U32 at sample { if~ x > 3 { prev~(x) } else if x > 1 { prev~(x + 1) } else { prev~(x + 2) } }";
    let (ways, _, head) = ways_of(src);
    assert_eq!(ways, [None, None, Some(Way::Link { head, n: 1 }), None, None]);
}

#[test]
fn an_operand_has_no_way() {
    let (ways, ..) = ways_of("flow f(x: U32 at sample) -> U32 at sample { x + 1 }");
    assert_eq!(ways, [None, None]);
}

#[test]
fn an_arm_body_is_clocked_by_the_names_it_is_asked_with_and_one_question_keeps_both() {
    // `v + 1` in the arm of `match k { v => v + 1 }` (k of `param`): with the binding clocked as `k` (what `kids` gives it) the body is of `param`; with the names of the outside only (what `stage_of` walks an arm with) `v` is bound inside the
    // `match` and has no clock of its own, so it is a constant (`seen_local`) and the body is `Const`. One question holds both answers: the second is not the first one again.
    let src = "flow f(x: U32 at sample, k: U32 at param) -> U32 at sample { x + (match k { v => v + 1 }) }";
    with_flow(src, "f", |view, def| {
        let (body, decl) = (view.body(def).expect("body"), view.flow(def).expect("flow"));
        let ExprKind::Block(b) = &body.ast.expr(decl.body).kind else { panic!("a body") };
        let tail = b.tail.expect("the output");
        let ExprKind::Binary { rhs, .. } = &body.ast.expr(tail).kind else { panic!("a sum") };
        let ExprKind::Match { arms, .. } = &body.ast.expr(*rhs).kind else { panic!("a match") };
        let arm_body = arms[0].body;
        let mut outside: Known = HashMap::new();
        outside.insert(body.input("x").expect("x"), Seen::both(Clock::Sample));
        outside.insert(body.input("k").expect("k"), Seen::both(Clock::Param));
        let all: Vec<Kid> = kids(&body, &outside, *rhs, *rhs, Clock::Const).expect("kids");
        let inside = &all.iter().find(|kid| kid.expr == arm_body).expect("the arm").known;
        let mut asked = Asked::default();
        assert_eq!(clock_in(&mut asked, &body, &outside, *rhs, arm_body).expect("outside"), Clock::Const);
        assert_eq!(clock_in(&mut asked, &body, inside, *rhs, arm_body).expect("inside"), Clock::Param);
        assert_eq!(stage_in(&mut asked, &body, &outside, *rhs, arm_body).expect("outside"), Clock::Const);
        assert_eq!(stage_in(&mut asked, &body, inside, *rhs, arm_body).expect("inside"), Clock::Param);
    });
}

#[test]
fn a_match_nested_sixteen_deep_in_the_object_is_clocked_in_no_time() {
    // F4: the clock and the stage of a `match` ask those of its object again for the binding of each arm, so a chain of them was asked three times a level (`3^n`: twelve deep took half a minute, sixteen deep half an hour). Each level adds 1 to `j`
    // (`v0 + 1`, `v1 + 1`, ...), so `j` = 1 gives 17 and the frames x = 1, 2, 3 give 18, 19, 20.
    let mut e = "match j { v0 => v0 + 1 }".to_string();
    for i in 1..16 {
        e = format!("match ({e}) {{ v{i} => v{i} + 1 }}");
    }
    let src = format!("flow f(x: U32 at sample, j: U32 at init) -> U32 at sample {{ ({e}) + x }}");
    let src: &'static str = Box::leak(src.into_boxed_str());
    with_flow(src, "f", |view, def| {
        let mut me = Instance::init(view, def, 8.0, &[("j", u32v(1))], None).expect("init");
        let xs = [u32v(1), u32v(2), u32v(3)];
        let outs = me.process(&[], &[("x", &xs[..])], 3, None).expect("process");
        for (o, want) in outs.iter().zip([18, 19, 20]) {
            assert!(is(&Ok(o.clone()), &u32v(want)), "{outs:?}");
        }
    });
}

#[test]
fn a_call_in_a_branch_of_a_plain_if_or_match_is_in_a_branch_and_one_in_an_if_tilde_or_match_tilde_is_not() {
    // §11.5: `if~` and `match~` evaluate every branch and arm, so a call there is made as any other; the `else if` of the chain carries no `~` of its own and is still of the chain. `nest~(x)` is the call asked about.
    for (body, want) in [
        ("if x > 0.0 { nest~(x) } else { 0.0 }", true),
        ("if x > 0.0 { 0.0 } else if x < -1.0 { nest~(x) } else { 0.0 }", true),
        ("match x > 0.0 { true => nest~(x), false => 0.0 }", true),
        ("if~ x > 0.0 { nest~(x) } else { 0.0 }", false),
        ("if~ x > 0.0 { 0.0 } else if x < -1.0 { nest~(x) } else { 0.0 }", false),
        ("if~ x > 0.0 { 0.0 } else if x < -1.0 { 0.0 } else if x < -2.0 { nest~(x) } else { 0.0 }", false),
        ("if~ x > 0.0 { 0.0 } else if x < -1.0 { 0.0 } else { nest~(x) }", false),
        ("match~ x > 0.0 { true => nest~(x), false => 0.0 }", false),
        ("if x > 0.0 { if~ x > 1.0 { 0.0 } else if x > 2.0 { nest~(x) } else { 0.0 } } else { 0.0 }", true),
    ] {
        let src = format!(
            "flow nest(x: F32 at sample) -> F32 at sample {{ prev~(x) }}\nflow f(x: F32 at sample) -> F32 at sample {{\n{body}\n}}"
        );
        let got = with_checked(&src, false, |a| {
            let (view, def) = (View::new(a), def_named(a, "f"));
            let (b, decl) = (view.body(def).expect("body"), view.flow(def).expect("flow"));
            let mut all = vec![decl.body];
            for i in 0.. {
                let Some(e) = all.get(i).copied() else { break };
                all.extend(b.ast.sub_exprs(e));
            }
            let calls: Vec<ExprId> = all
                .into_iter()
                .filter(|e| matches!(b.ast.expr(*e).kind, ExprKind::Call { kind: CallKind::Flow, .. }))
                .collect();
            assert_eq!(calls.len(), 1, "one call");
            in_branch(&b, calls[0]).expect("in the body")
        });
        assert_eq!(got, want, "{body}");
    }
}
