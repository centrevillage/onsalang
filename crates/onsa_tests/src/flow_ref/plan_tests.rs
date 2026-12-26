//! The tests of the plan of a stage (`plan.rs`, W8-06 Uc1a, §11.3, §11.5): what a stage makes of a `let` and where, worked out from the text of §11.3 ("各式を、部分式も含めて、その値と評価されるかどうかが決まる最も遅い段で評価する"; the table of the order in a
//! stage: "その位置を選ぶ条件に `^名前` を書いたもの" is made at the end of its stage) and §11.5 (the arms of a `match`, S-1131 for a `match~`). A plan is written here as the list of its items in order: `part <text>` (`late` when the end of the stage makes it),
//! `decide <site>` where the stage evaluates a condition, `work <call>`, `arms`, `par { .. }`, each with the steps on the way to it (`@If+` is the `then` branch of an `if`, `@If-` the `else`, `@Short+` the right side of `&&`, `@Link1` the condition 1 of an `if~`,
//! `@Guard0`, `@Arm0` and `@Binds0` those of the arm 0 of a `match` or `match~`). The two invariants of the plan (no work under a condition, no instance in a late part) are what `check` looks at, on plans made by hand.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use onsa_syntax::ast::{ExprId, ExprKind};

use super::flow::{Clock, Inst, Plan, Plans};
use super::flow_tests::with_flow;
use super::hoist::source_clock;
use super::plan::{Item, Node, Site, StagePlan, stage_plan};
use super::sema_view::{Body, Called};
use super::stage::{Way, operands};

/// The clocks of the events that the calls in `e` give.
fn sources(body: &Body, e: ExprId, into: &mut BTreeSet<Clock>) {
    into.extend(source_clock(body, e));
    body.ast.sub_exprs(e).into_iter().for_each(|x| sources(body, x, into));
}

/// The stages that walk the steps of `plan`: those of a flow, and the events that its calls and names give.
fn stages(body: &Body, plan: &Plan) -> BTreeSet<Clock> {
    let mut stages = BTreeSet::from([Clock::Init, Clock::Param, Clock::Sample]);
    stages.extend(plan.slow.iter().map(|r| Clock::Tick(*r)));
    for s in plan.steps.iter() {
        sources(body, s.init, &mut stages);
        let seen = s.known.values().flat_map(|k| [Some(k.stage), k.read].into_iter().flatten());
        stages.extend(seen.filter(|c| matches!(c, Clock::Event(_))));
    }
    stages
}

/// Is a step of the path a position where no call is allowed (a right side, a guard, a later condition of a chain)? A branch of `if` or an arm of `match` holds calls (§11.5), `Binds` chooses nothing.
fn conditional(p: &StagePlan, path: Option<usize>) -> bool {
    std::iter::successors(path, |i| p.ways[*i].up)
        .any(|i| matches!(p.ways[i].way, Way::Short { .. } | Way::Guard { .. } | Way::Link { .. }))
}

/// Does `e` hold a call of an instance of a flow (not a delay)?
fn instance_in(body: &Body, e: ExprId) -> bool {
    matches!(body.ast.expr(e).kind, ExprKind::Call { .. }) && matches!(body.called(e), Ok(Called::Flow(_)))
        || body.ast.sub_exprs(e).into_iter().any(|x| instance_in(body, x))
}

/// I1 and I2 of the items, and their parts into `parts`.
fn check(items: &[Item], p: &StagePlan, body: &Body, parts: &mut BTreeMap<ExprId, bool>, bad: &mut Vec<String>) {
    for item in items {
        match item {
            Item::Part { e, late, .. } => {
                *parts.entry(*e).or_default() |= *late;
                if *late && instance_in(body, *e) {
                    bad.push(format!(
                        "I2: a late part that holds a call of an instance at {:?}",
                        body.ast.expr(*e).span
                    ));
                }
            }
            Item::Work { call, path, .. } if conditional(p, *path) => {
                bad.push(format!("I1: the work of a call under a condition at {:?}", body.ast.expr(*call).span));
            }
            Item::Par { body: each, .. } => check(each, p, body, parts, bad),
            _ => {}
        }
    }
}

/// The items of `plan` as text, the steps and the `late` of each, `keeps` for `Keep` and `Forget` too (they are noise in most tests); `text` is the source of an expression.
fn show(plan: &StagePlan, items: &[Item], text: &dyn Fn(ExprId) -> String, keeps: bool) -> Vec<String> {
    let steps = |path: Option<usize>| -> String {
        let mut out: Vec<String> = std::iter::successors(path, |i| plan.ways[*i].up)
            .map(|i| match plan.ways[i].way {
                Way::If { want, .. } => format!("If{}", if want { '+' } else { '-' }),
                Way::Short { want, .. } => format!("Short{}", if want { '+' } else { '-' }),
                Way::Link { n, .. } => format!("Link{n}"),
                Way::Guard { n, .. } => format!("Guard{n}"),
                Way::Arm { n, .. } => format!("Arm{n}"),
                Way::Binds { n, .. } => format!("Binds{n}"),
            })
            .collect();
        out.reverse();
        if out.is_empty() { String::new() } else { format!(" @{}", out.join("/")) }
    };
    let site = |site: &Site| match site {
        Site::Cond(_) => "cond".to_string(),
        Site::Object(_) => "object".to_string(),
        Site::Arm { n, .. } => format!("arm{n}"),
        Site::Link { n, .. } => format!("link{n}"),
    };
    let shown = |i: &Item| {
        Some(match i {
            Item::Part { e, path, late, .. } => {
                format!("part {}{}{}", text(*e), steps(*path), if *late { " late" } else { "" })
            }
            Item::Decide { site: s, path } => format!("decide {}{}", site(s), steps(*path)),
            Item::Work { call, path, .. } => format!("work {}{}", text(*call), steps(*path)),
            Item::Par { body, .. } => format!("par {{ {} }}", show(plan, body, text, keeps).join("; ")),
            Item::Arms { .. } => "arms".to_string(),
            Item::Keep { i, .. } if keeps => format!("keep {i}"),
            Item::Forget { .. } if keeps => "forget".to_string(),
            _ => return None,
        })
    };
    items.iter().filter_map(shown).collect()
}

/// The plans of the step `step` (the `let`s in order, the output last) of the flow `f` of `src` at the stages `at` takes, each as `show` gives it, the stages in the order of the clocks.
fn plans_of(src: &'static str, step: usize, at: fn(Clock) -> bool, keeps: bool) -> Vec<Vec<String>> {
    with_flow(src, "f", move |view, def| {
        let (body, plans) = (view.body(def).expect("body"), Plans::default());
        let plan = Inst::planned(view, def, &Default::default(), &plans).expect("the plan of the flow");
        let text = |e: ExprId| {
            let s = body.ast.expr(e).span;
            src[s.start as usize..s.end as usize].to_string()
        };
        let s = &plan.steps[step];
        stages(&body, &plan)
            .into_iter()
            .filter(|c| at(*c))
            .map(|here| {
                let p = stage_plan(&plan.stages, (&body, &s.known), (s.init, s.init), (here, false)).expect("the plan");
                show(&p, &p.items, &text, keeps)
            })
            .collect()
    })
}

/// The one plan of the step at the one stage `at` takes.
fn plan_of(src: &'static str, step: usize, at: fn(Clock) -> bool) -> Vec<String> {
    let mut all = plans_of(src, step, at, false);
    assert_eq!(all.len(), 1, "one stage: {all:?}");
    all.remove(0)
}

fn param(c: Clock) -> bool {
    c == Clock::Param
}

fn init(c: Clock) -> bool {
    c == Clock::Init
}

fn event(c: Clock) -> bool {
    matches!(c, Clock::Event(_))
}

#[test]
fn a_part_under_a_condition_of_a_later_stage_is_no_part_of_the_stage() {
    // §11.3: the value of `k * 2` is read where the branch is reached when the condition `x > 2` is of `sample`: `param` makes no part of it.
    let src = "flow f(x: U32 at sample, k: U32 at param) -> U32 at sample { if x > 2 { k * 2 } else { 0 } }";
    assert_eq!(plan_of(src, 0, param), Vec::<String>::new());
}

#[test]
fn a_condition_that_a_stage_decides_is_decided_there_and_the_branch_it_chooses_is_under_it() {
    // §11.3: `j > 2` is of `param`, and `param` decides it; `k * 2` is chosen by it (the `then` branch), and a part of `param`. The `else` branch has none.
    let src = "flow f(x: U32 at sample, k: U32 at param, j: U32 at param) -> U32 at sample { if j > 2 { (k * 2) + x } else { x } }";
    assert_eq!(plan_of(src, 0, param), ["part j > 2", "decide cond", "part (k * 2) @If+"]);
}

#[test]
fn the_right_side_of_and_is_under_the_left_side_true() {
    let src =
        "flow f(x: U32 at sample, k: U32 at param, j: U32 at param) -> Bool at sample { (j > 2) && ((k * 2) > x) }";
    assert_eq!(plan_of(src, 0, param), ["part (j > 2)", "decide cond", "part (k * 2) @Short+"]);
    let or =
        "flow f(x: U32 at sample, k: U32 at param, j: U32 at param) -> Bool at sample { (j > 2) || ((k * 2) > x) }";
    assert_eq!(plan_of(or, 0, param), ["part (j > 2)", "decide cond", "part (k * 2) @Short-"]);
}

#[test]
fn a_constant_condition_is_decided_at_a_stage_that_makes_a_part_under_it() {
    // S-888 (c'): `1 > 0` is evaluated at compile time (the `Init` of the evaluator, §11.3); the stage that makes `k * 2` under it reads it (a `Decide`).
    let src = "flow f(x: U32 at sample, k: U32 at param) -> U32 at sample { if 1 > 0 { (k * 2) + x } else { x } }";
    assert_eq!(plan_of(src, 0, param), ["decide cond", "part (k * 2) @If+"]);
    assert_eq!(plan_of(src, 0, init), ["part 1 > 0"]);
}

#[test]
fn a_part_chosen_by_a_condition_that_reads_a_caret_name_is_late_whatever_stage_the_name_is_of() {
    // §11.3's table: "その位置を選ぶ条件に `^名前` を書いたもの" is made at the end of its stage. `hi` is of `init`, a stage before `param`: R-586 (the stage of the name is not looked at). No `Decide` for a condition the end of the stage decides. `100 / (bl - 6)` is chosen
    // by nothing, so it is made where it is written.
    let src = "flow f(x: U32 at sample, j: U32 at init, bl: U32 at param) -> U32 at sample {
  let q = prev~((if ^hi > 3 { 100 / (bl - 5) } else { x }) + (100 / (bl - 6)) + x)
  let hi: U32 = j
  q + (hi - hi)
}";
    assert_eq!(
        plan_of(src, 0, param),
        [
            "part { 100 / (bl - 5) } @If+ late",
            "part (100 / (bl - 6))",
            "work prev~((if ^hi > 3 { 100 / (bl - 5) } else { x }) + (100 / (bl - 6)) + x)"
        ]
    );
}

#[test]
fn the_arms_of_a_match_are_under_the_guards_before_them() {
    // §11.5: the guard of the arm 1 is read where the pattern matches and the arm 0 is not taken, and the body of an arm where it is taken. `bl` is of `param`.
    let src = "flow f(x: U32 at sample, bl: U32 at param) -> U32 at sample { match bl { v if v > 5 => (100 / (v - 6)) + x, 1 => x, _ => (bl * 2) + x } }";
    assert_eq!(
        plan_of(src, 0, param),
        [
            "decide object",
            "part v > 5 @Guard0",
            "decide arm0 @Guard0",
            "part (100 / (v - 6)) @Arm0",
            "decide arm1",
            "decide arm2",
            "part (bl * 2) @Arm2"
        ]
    );
}

#[test]
fn a_match_tilde_arm_is_chosen_by_no_condition_and_a_part_that_reads_its_binding_is_late_when_a_caret_name_chooses_it()
{
    // §11.5, S-1131: every body of a `match~` is evaluated (`Binds`), the binding is the object where the arm is taken. The guard `^hb > 5` reads a `^name`, so the bindings (`v`) are chosen by it (S-1249): `100 / (v - 12)` is late, and
    // `100 / (bl - 12)`, which does not read `v`, is made where it is written (p1: the walk of the base made both at the end of the stage).
    let src = "flow f(x: U32 at sample, bl: U32 at param) -> U32 at sample {
  let q = prev~((match~ bl { v if ^hb > 5 => prev~((100 / (v - 12)) + x + (100 / (bl - 12))), _ => prev~(x) }) + x)
  let hb: U32 = bl
  q + (hb - hb)
}";
    assert_eq!(
        plan_of(src, 0, param),
        [
            "decide object",
            "part ^hb > 5 @Guard0 late",
            "part (100 / (v - 12)) @Binds0 late",
            "part (100 / (bl - 12)) @Binds0",
            "work prev~((100 / (v - 12)) + x + (100 / (bl - 12))) @Binds0",
            "work prev~(x) @Binds1",
            "work prev~((match~ bl { v if ^hb > 5 => prev~((100 / (v - 12)) + x + (100 / (bl - 12))), _ => prev~(x) }) + x)"
        ]
    );
}

#[test]
fn p3_a_binding_that_a_guard_of_a_later_arm_chooses_is_late_in_the_arm_before() {
    // p3: the guard of the arm 1 reads `^hb`, so the bindings of the arms are chosen by it (S-1249: any arm's guard), `v` of the arm 0 too, whose guard `v > 5` reads none. `100 / (v - 12)` is made at the end of `param` and `100 / (bl - 13)`,
    // written after it, where it is written: the panic of the stage is that of `bl - 13`.
    let src = "flow f(x: U32 at sample, bl: U32 at param) -> U32 at sample {
  let q = prev~((match~ bl { v if v > 5 => prev~((100 / (v - 12)) + x), w if w > ^hb => prev~(x), _ => prev~(x) }) + (100 / (bl - 13)) + x)
  let hb: U32 = bl
  q + (hb - hb)
}";
    let plan = plan_of(src, 0, param);
    assert!(plan.contains(&"part (100 / (v - 12)) @Binds0 late".to_string()), "{plan:?}");
    assert!(plan.contains(&"part (100 / (bl - 13))".to_string()), "{plan:?}");
    let pos = |t: &str| plan.iter().position(|p| p == t);
    assert!(
        pos("part (100 / (v - 12)) @Binds0 late") < pos("part (100 / (bl - 13))"),
        "the part of the arm is written first: {plan:?}"
    );
}

#[test]
fn t12_and_t13_the_arm_taken_is_chosen_by_an_object_that_reads_a_caret_name_so_its_part_is_late_and_nothing_is_decided()
{
    // t12, t13: the object `^hi` reads a `^name`, so the end of `init` decides the arms and `100 / (v - 4)` is made there, at `init` (the guard of the arm 1, which reads `^hs`, is not asked where the arm 0 is taken: a matter of the run). The plan has no `Decide`.
    for guard in ["(w > 2) && (^hs > 1)", "w > ^hs"] {
        let src = format!(
            "flow f(x: U32 at sample, j: U32 at init) -> U32 at sample {{
  let q = prev~((match ^hi {{ v if v > 3 => 100 / (v - 4), w if {guard} => 5, _ => x }}) + x)
  let hi: U32 = j
  let hs: U32 = x + j - x
  q + (hi - hi) + (hs - hs)
}}"
        );
        let src: &'static str = Box::leak(src.into_boxed_str());
        let plan = plan_of(src, 0, init);
        assert!(plan.iter().any(|p| p == "part 100 / (v - 4) @Arm0 late"), "{plan:?}");
        assert!(plan.iter().all(|p| !p.starts_with("decide")), "{plan:?}");
    }
}

#[test]
fn z2_a_delay_that_reads_a_binding_a_caret_name_chooses_is_a_late_part_with_the_delay_in_it() {
    // z2: the delay `prev~(v + d)` of the events of `d` reads the binding `v` of a `match~` on `^hd` in its first argument. It is a part of the event stage, late as a whole (the binding is chosen by a `^name`; a delay's own `^name` in its first argument is
    // the delay's output, but a binding is not): what the end of the stage adds is the save of that delay, after the frame (the second invariant of the plan holds: it holds no instance).
    let src = "flow gen_ev(x: U32 at sample) -> U32 at event {
  if x % 3 != 0 { Some(x) } else { None }
}
flow f(x: U32 at sample) -> U32 at sample {
  let d: U32 = gen_ev~(x)
  let r = prev~(((match~ ^hd { v => prev~(v + d) }) at sample) + x)
  let hd: U32 = d + 1
  r
}";
    let plan = plan_of(src, 1, event);
    assert!(plan.contains(&"part prev~(v + d) @Binds0 late".to_string()), "{plan:?}");
}

#[test]
fn the_work_of_a_call_in_the_arm_of_a_match_tilde_is_where_it_is_written_under_no_condition() {
    // §11.5: the arms of a `match~` are all evaluated (E0811 keeps a call out of a branch of an `if` or an arm of a `match`), so a call in one has its work in the stage whatever `bl` is: `Binds`, not a step of a condition.
    let src = "flow g(y: U32 at sample) -> U32 at sample { prev~(y) }
flow f(x: U32 at sample, bl: U32 at param) -> U32 at sample { match~ bl { v if v > 5 => g~(x), _ => x } }";
    let plan = plan_of(src, 0, param);
    assert!(plan.iter().any(|p| p == "work g~(x) @Binds0"), "{plan:?}");
    assert!(plan.iter().all(|p| !p.contains("@If") && !p.contains("@Arm")), "{plan:?}");
}

#[test]
fn the_conditions_of_an_if_tilde_are_decided_one_by_one_and_every_branch_is_under_none() {
    // §11.3, S-1094 (1): a later condition of an `if~` is asked only where the ones before it are false (`Link`); the branches are all evaluated, under no condition.
    let src = "flow f(x: U32 at sample, k: U32 at param, j: U32 at param) -> U32 at sample {
  if~ j > 2 { prev~(x + (k * 2)) } else if k > 1 { prev~(x) } else { prev~(x + (k * 3)) }
}";
    assert_eq!(
        plan_of(src, 0, param),
        [
            "part j > 2",
            "decide link0",
            "part k > 1 @Link1",
            "decide link1 @Link1",
            "part (k * 2)",
            "work prev~(x + (k * 2))",
            "work prev~(x)",
            "part (k * 3)",
            "work prev~(x + (k * 3))"
        ]
    );
}

#[test]
fn the_body_of_a_par_tilde_is_the_items_for_each_replica() {
    let src = "flow f(x: U32 at sample, k: U32 at param) -> U32 at sample {
  let q = par i in 0 ..< 2 { prev~((k * 2) + x) }
  q[0] + q[1]
}";
    assert_eq!(plan_of(src, 0, param), ["par { part (k * 2); work prev~((k * 2) + x) }"]);
}

#[test]
fn the_operands_before_a_call_with_work_are_kept_until_its_work_is_done() {
    // S-1233: `k * 2`, written before the call `g~(x)`, is evaluated where it is written and kept until the work of the call is done (`Keep`, `Forget`); the call has its work in the stage.
    let src = "flow g(y: U32 at sample) -> U32 at sample { prev~(y) }
flow f(x: U32 at sample, k: U32 at param) -> U32 at sample { (k * 2) + g~(x) }";
    let plans = plans_of(src, 0, param, true);
    assert_eq!(plans, [["part (k * 2)", "keep 0", "work g~(x)", "forget"]]);
}

#[test]
fn a_plan_is_made_once_for_a_flow() {
    let src = "flow f(x: U32 at sample, k: U32 at param) -> U32 at sample { (k * 2) + x }";
    with_flow(src, "f", |view, def| {
        let (body, plans) = (view.body(def).expect("body"), Plans::default());
        let plan = Inst::planned(view, def, &Default::default(), &plans).expect("the plan of the flow");
        let s = &plan.steps[0];
        let ask = |here, source| {
            stage_plan(&plan.stages, (&body, &s.known), (s.init, s.init), (here, source)).expect("the plan")
        };
        let (first, again) = (ask(Clock::Param, false), ask(Clock::Param, false));
        assert!(Rc::ptr_eq(&first, &again), "the same plan");
        assert!(!Rc::ptr_eq(&first, &ask(Clock::Init, false)), "another stage, another plan");
        // The flow's plan, taken again from the plans of the tree, has the same ones.
        let kept = Inst::planned(view, def, &Default::default(), &plans).expect("the plan of the flow");
        assert!(Rc::ptr_eq(
            &first,
            &stage_plan(&kept.stages, (&body, &s.known), (s.init, s.init), (Clock::Param, false)).expect("the plan")
        ));
    });
}

#[test]
fn the_audit_sees_a_late_part_that_holds_an_instance_and_a_work_under_a_condition() {
    // I2 and I1 hold in every flow (the checker keeps a call out of a right side and a guard: E0806, E0811), so the check is shown here on plans made by hand: a late part that is a call of an instance, a work under the
    // step of a right side; the same without the `late` and the step are no problem, and one under a branch of an `if` is none (§11.5).
    let src = "flow g(y: U32 at sample) -> U32 at sample { prev~(y) }\nflow f(x: U32 at sample) -> U32 at sample { g~(x) + 1 }";
    with_flow(src, "f", |view, def| {
        let (body, plans) = (view.body(def).expect("body"), Plans::default());
        let plan = Inst::planned(view, def, &Default::default(), &plans).expect("the plan of the flow");
        let call = operands(&body, plan.steps[0].init)[0];
        let run = |late, path| {
            let known = Rc::<crate::flow_ref::flow::Known>::default();
            let items =
                vec![Item::Part { e: call, path: None, late, known: known.clone() }, Item::Work { call, path, known }];
            let (mut parts, mut bad) = (BTreeMap::new(), Vec::new());
            let node = |way| Node { up: None, way, late: false, cc: Clock::Sample, guard: Clock::Sample, never: None };
            let ways = vec![node(Way::Short { lhs: call, want: true }), node(Way::If { cond: call, want: true })];
            check(&items, &StagePlan { ways, items: Rc::from([]) }, &body, &mut parts, &mut bad);
            bad
        };
        let bad = run(true, Some(0));
        assert!(bad.len() == 2 && bad[0].starts_with("I2") && bad[1].starts_with("I1"), "{bad:?}");
        assert!(run(false, None).is_empty() && run(false, Some(1)).is_empty());
    });
}

#[test]
fn a_gathered_argument_in_a_par_tilde_is_walked_from_where_it_is_with_the_index_bound() {
    // `g2~(..).down~(2)` gathers its argument at the ticks of the chain; the argument reads the index `i` of the `par` it is in (a value of `init`, §11.5). The plan of the argument starts on the clocks of `i` (`enter`), so `prev~(y) + F32.from(i)`
    // is one part of `sample`. (The walk of the base starts from the clocks of the `let`, which have no `i`: in the arm twins of seeds 1241 and 2088 it does not keep the sum and makes the delay chain in it the part; the value is the same.)
    let src = "flow g2(x: F32 at (sample * 2)) -> F32 at sample { x[0] + x[1] * 10.0 }
flow f(y: F32 at sample) -> F32 at sample {
  let ys = par i in 0 ..< 2 { g2~(prev~(y) + F32.from(i)).down~(2) at sample }
  ys[0] + ys[1]
}";
    with_flow(src, "f", |view, def| {
        let (body, plans) = (view.body(def).expect("body"), Plans::default());
        let plan = Inst::planned(view, def, &Default::default(), &plans).expect("the plan of the flow");
        let s = &plan.steps[0];
        // The sum is the argument: the first binary expression whose second operand is a call.
        fn sum_of_call(body: &super::sema_view::Body, e: ExprId) -> Option<ExprId> {
            let kids = body.ast.sub_exprs(e);
            let is_call = |x: ExprId| matches!(body.ast.expr(x).kind, ExprKind::Call { .. });
            if matches!(body.ast.expr(e).kind, ExprKind::Binary { .. }) && kids.len() == 2 && is_call(kids[1]) {
                return Some(e);
            }
            kids.into_iter().find_map(|x| sum_of_call(body, x))
        }
        let arg = sum_of_call(&body, s.init).expect("the argument");
        let p = stage_plan(&plan.stages, (&body, &s.known), (s.init, arg), (Clock::Sample, false)).expect("the plan");
        let text = |e: ExprId| {
            let sp = body.ast.expr(e).span;
            src[sp.start as usize..sp.end as usize].to_string()
        };
        assert_eq!(show(&p, &p.items, &text, false), ["part prev~(y) + F32.from(i)"]);
    });
}
