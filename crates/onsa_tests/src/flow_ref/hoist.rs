//! Hoisting (§11.3): "コンパイラは各式を、部分式も含めて、その値と評価されるかどうかが決まる最も遅い段で評価する". The `let`s and the output
//! of a stage are made in `flow::stage`; this is the other half: the parts of a `let` (or of the output) that are of a slower clock than the
//! `let` itself, which a stage before the one of the `let` evaluates, once, whether the value is read or not. The part is the largest one of
//! the stage that is Copy (S-1046 (a): a part that is not Copy is read where it is written, and the Copy parts in it are hoisted by
//! the same rule; Copy is the checker's judgement of §4.6), and it is not a name, a literal, `sample_rate()` or `sample_tick()` (they have a
//! place already, or none, §11.3). The value is kept, so the `let` reads it where it is written and does not make it again (`Frame::hoisted`;
//! the field of the state of §11.6).
//!
//! The stage a part is made at is [`stage_of`] (S-1196: the stage its values decide, `at` seen through, when they are of the parameter kinds alone), and the
//! clock a condition is decided by is its clock with `at` counted (S-1166: `(d != 0) at sample`, and the name of `let g = (d != 0) at sample`, are `sample`).
//!
//! The parts a stage makes, and where, are the plan of `plan.rs` (the walk down the `let` with a *guard*, the fastest of the clocks of the conditions on the way, S-1157 (D'): the stage that makes a part is the fastest of its clock and its guard, and
//! a constant-clock part (a `panic("…")`) is made by the stage of its guard when it has one, else it stays where it is written, W9-03). This file runs the plan, which has no values: each item is run where the steps that choose it hold (the conditions
//! and the bindings of the arms on the way to it), and a condition that the stage decides is evaluated once and kept for the run of the stage (`Decided`). What is chosen by a condition that reads a `^name`, or a binding that one chooses, is
//! made at the end of the stage with what the delays save (`Frame::defer_part`, S-1244): the steps are decided again then, and what they bind is made again from the path, not read from where it was left (`Frame::late_part`). The order inside a
//! stage is the order the parts are written (S-1233, S-1159): `flow::stage` takes the `let`s in order and each `let` from the left.

use std::collections::HashMap;
use std::rc::Rc;

use onsa_diag::Span;
use onsa_sema::flow_names::{Delay, FlowBuiltin};
use onsa_sema::{LocalId, Target, Ty};
use onsa_syntax::ast::{BinOp, CallKind, ExprId, ExprKind, MatchArm, StmtKind};

use super::arm_reads;
use super::expr::{Frame, LOW_STACK, Stop};
use super::flow::{Asked, Clock, Inst, Known, Seen, clock_in, join, seen_local};
use super::plan::{Item, Node, Path, Site, StagePlan, stage_plan};
use super::rate::{args_of, chain_of, port_exprs};
use super::scalar::Fault;
use super::sema_view::{Body, Called, Stage};
use super::state::NodeKey;
use super::value::Value;

/// `sample_tick()` alone, under parentheses and `at`s (S-1210).
fn tick_alone(body: &Body, e: ExprId) -> bool {
    match &body.ast.expr(e).kind {
        ExprKind::Call { .. } => {
            matches!(body.called(e), Ok(Called::Builtin(FlowBuiltin::SampleTick))) && body.time_call(e)
        }
        ExprKind::At { expr: x, .. } => tick_alone(body, *x),
        _ => false,
    }
}

/// What has a place of its own or none, so it is not hoisted: a literal, a name, `sample_rate()` and `sample_tick()`, and a parenthesis
/// or an `at` over one. `sample_tick()` alone with the `at` of a derived clock (`sample_tick() at (sample / 4)`) is a computed part of that
/// tick, as `(sample_tick() + 0) at (sample / 4)` is (S-1210, §11.3): it is hoisted, and keeps the time of its tick where a faster stage reads it.
fn atom(body: &Body, e: ExprId) -> bool {
    let ast = body.ast;
    match &ast.expr(e).kind {
        ExprKind::Lit(_) | ExprKind::Path(_) => true,
        ExprKind::Field { .. } => body.names(e),
        ExprKind::At { expr: x, clock } if clock.ratio.is_some() && tick_alone(body, *x) => false,
        ExprKind::At { expr: x, .. } => atom(body, *x),
        ExprKind::Unary { .. } => ast.negated_literal(e).is_some(),
        ExprKind::Call { .. } => body.time_call(e),
        _ => false,
    }
}

/// Does `e` hold a `^name` that counts (§11.3, S-1249: "対象とガードの中の、入れ子の遅延の第 1 引数の中の `^名前` は、その遅延の出力なので数えない")? The `^name` in the first argument of a delay inside `e` is the output of that delay, not read by `e`:
/// `prev~(^d)` is a delay of the clock of `d` and holds no `^name` that moves what it is in. (`feedback` is every `^name`, which the loops of the clocks follow.)
pub(super) fn caret(body: &Body, e: ExprId) -> bool {
    if matches!(body.ast.expr(e).kind, ExprKind::Feedback(_)) {
        return true;
    }
    let head = chain_of(body, e).ok().flatten().map_or(e, |c| c.head);
    let first = match (matches!(body.ast.expr(head).kind, ExprKind::Call { .. }), body.called(head)) {
        (true, Ok(Called::Builtin(FlowBuiltin::Delay(_)))) => args_of(body, head).into_iter().nth(Delay::SAVED),
        _ => None,
    };
    body.ast.sub_exprs(e).into_iter().any(|x| Some(x) != first && caret(body, x))
}

pub(super) fn feedback(body: &Body, e: ExprId) -> bool {
    matches!(body.ast.expr(e).kind, ExprKind::Feedback(_))
        || body.ast.sub_exprs(e).into_iter().any(|x| feedback(body, x))
}

/// `panic("…")`: its value is of any type, so it is kept whatever the table says of it.
fn is_panic(body: &Body, e: ExprId) -> bool {
    matches!(body.ast.expr(e).kind, ExprKind::Call { .. }) && matches!(body.target(e), Ok(Target::Panic))
}

/// Does `e` read a `^name` that loops back into it (§11.3, §11.4)? A `^name` in the first argument of a delay is that delay's output when the delay is of the clock of the name (`prev~(^d)` is the delay of `d`, the same as the `let p = prev~(^d)` of it,
/// whatever the expression it is written in; `prev~(x + ^m)` with `m` a loop of the tick of its other operand): it is a delay of its own, which a stage makes. One of another clock than the delay's is the loop of a `let` this expression is in, read where it is written
/// (a loop has the clock that enters it, `ring_clock`, which is not that of the delay it holds). Every other `^name` is read where it is written.
fn reads_loop(body: &Body, known: &Known, e: ExprId) -> Result<bool, Fault> {
    if matches!(body.ast.expr(e).kind, ExprKind::Feedback(_)) {
        return Ok(true);
    }
    let head = chain_of(body, e).ok().flatten().map_or(e, |c| c.head);
    let delay = matches!(body.ast.expr(head).kind, ExprKind::Call { .. })
        && matches!(body.called(head), Ok(Called::Builtin(FlowBuiltin::Delay(_))));
    let first = args_of(body, head).into_iter().nth(Delay::SAVED).filter(|_| delay);
    for x in body.ast.sub_exprs(e) {
        if Some(x) == first {
            if feedback(body, x) && loops_other_than(body, known, x, stage_of(body, known, e, head)?)? {
                return Ok(true);
            }
        } else if reads_loop(body, known, x)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Does `e`, the first argument of a delay of the stage `mine`, hold a `^name` of a stage that is not `mine`?
fn loops_other_than(body: &Body, known: &Known, e: ExprId, mine: Clock) -> Result<bool, Fault> {
    if matches!(body.ast.expr(e).kind, ExprKind::Feedback(_)) {
        return Ok(stage_of(body, known, e, e)? != mine);
    }
    for x in body.ast.sub_exprs(e) {
        if loops_other_than(body, known, x, mine)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Does `x` (in the part `part`) read a local that has no clock in `known` and that `part` does not bind (a name of a block expression
/// that the walk has not made)? Such a part cannot be made before its own stage.
fn reads_unknown(body: &Body, known: &Known, part: ExprId, x: ExprId) -> bool {
    match &body.ast.expr(x).kind {
        ExprKind::Path(_) | ExprKind::Field { .. } if body.names(x) => {
            matches!(body.target(x), Ok(Target::Local(l)) if !known.contains_key(l) && !body.bound_within(*l, part))
        }
        _ => body.ast.sub_exprs(x).into_iter().any(|y| reads_unknown(body, known, part, y)),
    }
}

/// The stage `e` is made in (§11.3, S-1196): that of its values when they are of the parameter kinds alone (a constant, `init`, `block`),
/// whatever clock an `at` in it gives (`at` and a parenthesis are seen through, and so are the names of a `let` of such a value); the
/// clock of the expression when it reads a value of a tick (a delay, the output of an instance, a `sample` input: `(lf at sample) * 2.0`
/// is of `sample`). A conditional form (`if`, `match`, `&&` / `||`, and `if~` / `match~`) is made at the stage of the clock of its conditions
/// too, `at` counted ("条件に `at` を書いた式は、全体がパラメータの種類の値でも、条件が決まる段で選ぶ"), but a condition is made at its own stage:
/// `d != 0` of `(d != 0) at sample` is a part of `block`, and what `sample` decides is the choice.
pub(super) fn stage_of(body: &Body, known: &Known, root: ExprId, e: ExprId) -> Result<Clock, Fault> {
    stage_in(&mut Asked::default(), body, known, root, e)
}

/// [`stage_of`] in the question `asked` (`flow::Asked`).
pub(super) fn stage_in(asked: &mut Asked, body: &Body, known: &Known, root: ExprId, e: ExprId) -> Result<Clock, Fault> {
    let key = (e, Asked::scope(body, known, root));
    if let Some(stage) = asked.stages.get(&key) {
        return Ok(*stage);
    }
    let stage = stage_of_new(asked, body, known, root, e)?;
    asked.stages.insert(key, stage);
    Ok(stage)
}

fn stage_of_new(asked: &mut Asked, body: &Body, known: &Known, root: ExprId, e: ExprId) -> Result<Clock, Fault> {
    use ExprKind as K;
    match &body.ast.expr(e).kind {
        // An instance, a delay and the builtin clocks of a flow: a call that has the clock of what it makes (as `clock_of` has it).
        K::Call { kind, .. } if matches!(kind, CallKind::Flow) || body.time_call(e) => {
            clock_in(asked, body, known, root, e)
        }
        K::Par { var, body: inner, .. } => {
            let inside = with_index(body, known, var.span)?;
            stage_in(asked, body, &inside, root, *inner)
        }
        // A tick is read at the clock `at` gives (`(lf at sample) * 2.0` is of `sample`); a value of the parameter kinds is made at its own stage.
        K::At { expr, .. } => match stage_in(asked, body, known, root, *expr)? {
            Clock::Tick(_) | Clock::Event(_) => clock_in(asked, body, known, root, e),
            parameter => Ok(parameter),
        },
        K::Path(_) | K::Field { .. } if body.names(e) => match body.target(e)? {
            Target::Local(l) => Ok(seen_local(body, known, root, *l)?.stage),
            _ => Ok(Clock::Const),
        },
        // S-1244 (§11.2, §11.3): `^name` is of the stage its name is made at (`clock_of` gives the clock it is read at), so a part of it in the first argument of a delay is made by that stage.
        // SPEC-GAP(S-1326): the stage of a part that reads `^y` of a `let y = k at sample` (a value of `init` that `at` gives the clock `sample`, with no tick read): here the stage of the `let` (`init`), where the interpreter takes the clock `^y` is read at (`sample`).
        K::Feedback(_) => match body.target(e) {
            Ok(Target::Local(l)) => Ok(seen_local(body, known, root, *l)?.stage),
            _ => Ok(Clock::Const),
        },
        _ => {
            let mut stage = Clock::Const;
            for x in body.ast.sub_exprs(e) {
                stage = join(stage, stage_in(asked, body, known, root, x)?).unwrap_or(stage);
            }
            for c in conditions(body, e) {
                stage = join(stage, clock_in(asked, body, known, root, c)?).unwrap_or(stage);
            }
            // R-517 (§11.3, §11.4): `sample_tick()` reads the clock of the place that uses it, and an expression that reads it with a value of the parameter kinds that `at` gave a tick
            // (`sample_tick() % 8 == 4 && (p at (sample / 4))`) is of that tick: its time is the time of the tick, not of each `sample`.
            //
            // R-528 (§11.3, §11.11): an event value with a value of the parameter kinds that `at` gave a tick (`d * (r at sample)`, `d` of an event, `r` of `block`) is of that tick as well: the
            // operand of a tick is in it, so it is not "an expression of the event with no operand of a tick", and `d` is read as the last value at the tick (as in `(d at sample) * r`).
            if stage == Clock::AMBIENT || matches!(stage, Clock::Event(_)) {
                match clock_in(asked, body, known, root, e) {
                    Ok(read @ Clock::Tick(_)) => stage = read,
                    Ok(read) if stage == Clock::AMBIENT => stage = read,
                    Ok(_) => {}
                    Err(Fault::Unavailable(_)) => {}
                    Err(fault) => return Err(fault),
                }
            }
            Ok(stage)
        }
    }
}

/// The conditions of a conditional form (those that choose a position, and the first one of a chain of `if~`): the condition of an `if`,
/// the conditions of the chain of an `if~`, the left side of `&&` / `||`, the object and the guards of a `match` / `match~`.
fn conditions(body: &Body, e: ExprId) -> Vec<ExprId> {
    use ExprKind as K;
    match &body.ast.expr(e).kind {
        K::If { cond, tilde: None, .. } => vec![*cond],
        K::If { tilde: Some(_), .. } => {
            let mut out = Vec::new();
            let mut at = e;
            while let K::If { cond, else_, .. } = &body.ast.expr(at).kind {
                out.push(*cond);
                match else_ {
                    Some(rest) if matches!(body.ast.expr(*rest).kind, K::If { .. }) => at = *rest,
                    _ => break,
                }
            }
            out
        }
        K::Binary { op: BinOp::And | BinOp::Or, lhs, .. } => vec![*lhs],
        K::Match { scrutinee, arms, .. } => {
            std::iter::once(*scrutinee).chain(arms.iter().filter_map(|a| a.guard)).collect()
        }
        _ => Vec::new(),
    }
}

/// The clock a condition `c` is decided by: the clock of the expression it is, `at` counted (S-1166: `(d != 0) at sample`, and the name of
/// a `let g = (d != 0) at sample`, are decided at `sample`; §11.3: "条件が決まる段は、その条件を評価する段と、条件の式のクロック（`at` で
/// 付けたクロックを含む）の段のうち速い方"), and the stage of the reader (`sample`) for a value that is not Copy, which is not hoisted
/// (S-1046 (a)), in the question `asked`.
pub(super) fn cond_clock_in(
    asked: &mut Asked,
    body: &Body,
    known: &Known,
    root: ExprId,
    c: ExprId,
) -> Result<Clock, Fault> {
    if !body.view.is_copy(body.ty_id(c)?) {
        return Ok(Clock::Sample);
    }
    clock_in(asked, body, known, root, c)
}

/// The guard under a condition of the clock `cc`: the slower of the two. A constant condition is decided before `init` (S-888 (c'): W9-03
/// evaluates it at compile time and takes its branch as if `constexpr`, whose `block` part is then made at `block`), so it adds nothing.
pub(super) fn after(guard: Clock, cc: Clock) -> Clock {
    guard.max(cc)
}

/// The stage that makes the part `e` of the clock `clock` under the guard `guard`: the later of the two. A value of the parameter kinds under a condition of a tick or an event is no part (§11.3: it makes no field of its
/// own, and is evaluated where the branch is reached): `Clock::Const`, no stage. A `panic` is the exception, which the stage of its guard makes. the plan and `default_parts` read this one judgment.
pub(super) fn made_at(body: &Body, e: ExprId, (clock, guard): (Clock, Clock)) -> Clock {
    if clock <= Clock::Block && guard > Clock::Block && !is_panic(body, e) { Clock::Const } else { clock.max(guard) }
}

/// The operands that are in a position that is not a condition: the parts the plan goes on into (the conditional forms and the block
/// expression are walked by themselves; `if`, `if~`, `match` and `match~` are not here).
pub(super) fn operands(body: &Body, e: ExprId) -> Vec<ExprId> {
    use ExprKind as K;
    let ast = body.ast;
    match &ast.expr(e).kind {
        K::At { expr: x, .. } | K::Unary { expr: x, .. } | K::Cast { expr: x, .. } => vec![*x],
        K::TupleIndex { base, .. } => vec![*base],
        K::Field { base, .. } if !body.names(e) => vec![*base],
        K::Binary { op: BinOp::And | BinOp::Or, lhs, .. } => vec![*lhs],
        K::Binary { lhs, rhs, .. } => vec![*lhs, *rhs],
        K::Index { base, index } => vec![*base, *index],
        K::Tuple(xs) | K::Array(xs) => xs.clone(),
        K::Repeat { elem, len } => vec![*elem, *len],
        K::Struct { fields, .. } => fields.iter().map(|(_, x)| *x).collect(),
        // A chain of modifiers is made by its head's arguments and the conditions of its `when~`s: the head is no part that a stage makes (it runs in a frame of its own, `rate.rs`).
        K::Call { .. } if matches!(chain_of(body, e), Ok(Some(_))) => chain_of(body, e)
            .ok()
            .flatten()
            .map(|c| args_of(body, c.head).into_iter().chain(c.conds()).collect())
            .unwrap_or_default(),
        K::Call { callee, args, .. } => {
            let mut out = Vec::new();
            if let K::Field { base, .. } = &ast.expr(*callee).kind {
                // A method call has a receiver that is a value; `util.lp~(x)` has a module (no type) before the name.
                if !body.names(*callee) && body.ty_id(*base).is_ok() {
                    out.push(*base);
                }
            }
            out.extend(args.iter().map(|a| a.expr));
            out
        }
        _ => Vec::new(),
    }
}

/// Whether a part that a stage makes is kept: Copy (or a `panic`), and none of an atom, a part that reads what is not made, and a part that reads a `^name` and holds a call (it is read where it is written). A part that reads a `^name` is kept too, but made at the end of
/// its stage (S-1244, `Frame::defer_part`): the name is below.
pub(super) fn kept(body: &Body, known: &Known, e: ExprId) -> Result<bool, Fault> {
    let copy = body.view.is_copy(body.ty_id(e)?) || is_panic(body, e);
    let read_in_place = has_state(body, e) && reads_loop(body, known, e)?;
    // A name of an event read at a tick (`d at (sample / 4)`) is the last value at that tick, so it is a part of its own, which a name of the parameter kinds is not (§11.3).
    let slow_event = match &body.ast.expr(e).kind {
        ExprKind::At { expr, clock } if clock.ratio.is_some() => {
            matches!(stage_of(body, known, e, *expr)?, Clock::Event(_)) && atom(body, *expr)
        }
        _ => false,
    };
    Ok(copy && (!atom(body, e) || slow_event) && !read_in_place && !reads_unknown(body, known, e, e))
}

/// The clocks of the names in scope in the body of a `par~` whose variable is written at `at`: the index is of `init` (§11.5).
pub(super) fn with_index(body: &Body, known: &Known, at: Span) -> Result<Known, Fault> {
    let mut inside = known.clone();
    inside.insert(body.par_var(at)?, Seen::both(Clock::Init));
    Ok(inside)
}

/// The chain of an `if~` (`tilde` is on the head only; the later `if`s of `else if` are in it): the `(condition, branch)` of each link
/// in the order written and the `else`. The condition of a link is of the select side (the later ones only until a true one, S-1094
/// (1)); the branches are all evaluated, so they are not under a condition (§11.3).
pub(super) fn tilde_chain(body: &Body, head: ExprId) -> Result<(Vec<(ExprId, ExprId)>, ExprId), Fault> {
    let (ast, mut at, mut links) = (body.ast, head, Vec::new());
    loop {
        let ExprKind::If { cond, then, else_, .. } = &ast.expr(at).kind else {
            return Err(Fault::Internal("not an `if~`"));
        };
        links.push((*cond, *then));
        let Some(rest) = *else_ else { return Err(Fault::Internal("an `if~` with no `else`")) };
        if !matches!(ast.expr(rest).kind, ExprKind::If { .. }) {
            return Ok((links, rest));
        }
        at = rest;
    }
}

/// How a child is chosen (§11.3, S-1131): the condition that holds on the way to it, which the child is under when it is not an operand. A condition that is not itself under one (the condition of an `if`, the left side of `&&`, the object of a
/// `match`, the first condition of an `if~`) and what is not under a condition (a branch of an `if~`) have none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Way {
    /// The branch of the `if` `cond` that is taken when `cond` is `want`.
    If { cond: ExprId, want: bool },
    /// The right side of the `&&` (`want`) or `||` (not `want`) whose left side is `lhs`: it is evaluated when `lhs` is `want`.
    Short { lhs: ExprId, want: bool },
    /// The condition `n` (from 1) of the `if~` `head`: it is chosen when the conditions before it are all false.
    Link { head: ExprId, n: usize },
    /// The guard of the arm `n` of the `match` or `match~` `m`: no arm before is taken and the pattern `n` matches (§11.5).
    Guard { m: ExprId, n: usize },
    /// The body of the arm `n` of the `match` `m`: that arm is taken.
    Arm { m: ExprId, n: usize },
    /// The body of the arm `n` of the `match~` `m`, which is no condition position: its binding is the object where the arm is taken and `T.default()` where it is not (S-1131).
    Binds { m: ExprId, n: usize },
}

/// A child of an expression: the clocks of the names in scope there, the guard on the way to it, and how it is chosen.
pub(super) struct Kid {
    pub(super) expr: ExprId,
    pub(super) known: Known,
    pub(super) guard: Clock,
    pub(super) way: Option<Way>,
}

/// The children of `e` with the guard on the way to each and the clocks of the names that are in scope there (an arm binding has the
/// clock of the object): the operands, and for a conditional form its branches, arms and right side under the conditions up to them.
/// This is the walk of the plan without the values, for the stage a place is in.
pub(super) fn kids(body: &Body, known: &Known, root: ExprId, e: ExprId, guard: Clock) -> Result<Vec<Kid>, Fault> {
    kids_in(&mut Asked::default(), body, known, root, e, guard)
}

/// [`kids`] in the question `asked`.
pub(super) fn kids_in(
    asked: &mut Asked,
    body: &Body,
    known: &Known,
    root: ExprId,
    e: ExprId,
    guard: Clock,
) -> Result<Vec<Kid>, Fault> {
    use ExprKind as K;
    let kid = |expr, known: &Known, guard, way| Kid { expr, known: known.clone(), guard, way };
    let own = |xs: Vec<ExprId>| xs.into_iter().map(|x| kid(x, known, guard, None)).collect::<Vec<_>>();
    Ok(match &body.ast.expr(e).kind {
        K::If { cond, then, else_, tilde: None } => {
            let g = after(guard, cond_clock_in(asked, body, known, root, *cond)?);
            let mut out = own(vec![*cond]);
            out.push(kid(*then, known, g, Some(Way::If { cond: *cond, want: true })));
            out.extend(else_.map(|x| kid(x, known, g, Some(Way::If { cond: *cond, want: false }))));
            out
        }
        K::If { tilde: Some(_), .. } => {
            // The first condition and every branch are not under a condition; each later condition is under those before it.
            let (links, last) = tilde_chain(body, e)?;
            let (mut out, mut g) = (Vec::new(), guard);
            for (n, (c, then)) in links.into_iter().enumerate() {
                out.push(kid(c, known, g, (n > 0).then_some(Way::Link { head: e, n })));
                out.push(kid(then, known, guard, None));
                g = after(g, cond_clock_in(asked, body, known, root, c)?);
            }
            out.push(kid(last, known, guard, None));
            out
        }
        K::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
            let g = after(guard, cond_clock_in(asked, body, known, root, *lhs)?);
            vec![
                kid(*lhs, known, guard, None),
                kid(*rhs, known, g, Some(Way::Short { lhs: *lhs, want: *op == BinOp::And })),
            ]
        }
        K::Match { scrutinee, arms, tilde: None } => {
            let sc = seen_of_in(asked, body, known, root, *scrutinee)?;
            let mut acc = after(guard, cond_clock_in(asked, body, known, root, *scrutinee)?);
            let mut out = own(vec![*scrutinee]);
            for (n, arm) in arms.iter().enumerate() {
                let mut inner = known.clone();
                for l in body.pat_locals(arm.pat)? {
                    inner.insert(l, sc);
                }
                let mut at_body = acc;
                if let Some(g) = arm.guard {
                    out.push(kid(g, &inner, acc, Some(Way::Guard { m: e, n })));
                    at_body = after(acc, cond_clock_in(asked, body, &inner, root, g)?);
                }
                out.push(kid(arm.body, &inner, at_body, Some(Way::Arm { m: e, n })));
                acc = at_body;
            }
            out
        }
        K::Match { scrutinee, arms, tilde: Some(_) } => {
            // The side that selects goes first, under the object and the guards before it; the bodies are not under a condition (the arms of a
            // `match~` are not condition positions, §11.3). The guard sees the clock of the object; the body binds the clock of the object
            // and of the guards from the first arm to its own, the fastest of them (S-1131).
            // (A binding is of the clock the choice is decided by, here: `at` in the object or a guard makes the binding of that clock, the
            // stage included, which is more than S-1196 asks for a `match~`; no case reads the difference.)
            let sc = seen_of_in(asked, body, known, root, *scrutinee)?;
            let mut acc = after(guard, cond_clock_in(asked, body, known, root, *scrutinee)?);
            let (mut out, mut bound) = (own(vec![*scrutinee]), clock_in(asked, body, known, root, *scrutinee)?);
            for (n, arm) in arms.iter().enumerate() {
                let locals = body.pat_locals(arm.pat)?;
                if let Some(g) = arm.guard {
                    let mut seen = known.clone();
                    seen.extend(locals.iter().map(|l| (*l, sc)));
                    out.push(kid(g, &seen, acc, Some(Way::Guard { m: e, n })));
                    let gc = cond_clock_in(asked, body, &seen, root, g)?;
                    (acc, bound) = (after(acc, gc), bound.max(gc));
                }
                let mut inner = known.clone();
                inner.extend(locals.iter().map(|l| (*l, Seen::both(bound))));
                out.push(kid(arm.body, &inner, guard, Some(Way::Binds { m: e, n })));
            }
            out
        }
        K::Block(b) => {
            let inits = b.stmts.iter().filter_map(|s| match &body.ast.stmt(*s).kind {
                StmtKind::Let { init, .. } => Some(*init),
                _ => None,
            });
            own(inits.chain(b.tail).collect())
        }
        K::Par { var, body: inner, .. } => vec![kid(*inner, &with_index(body, known, var.span)?, guard, None)],
        _ => own(operands(body, e)),
    })
}

/// The clock of the part of `root` (a `let` of the body; `known` as in [`pre`]) that holds `at` and that the stage of its clock
/// makes, as [`pre`] chooses it: the innermost, as a part of `init` in a part of `block` is made at `init`, and a part under a condition of
/// `block` is made at `block` whatever its own clock is. `None` when no part of `init` or `block` holds `at` (it is made with its `let`).
pub(super) fn part_clock(body: &Body, known: &Known, root: ExprId, at: Span) -> Result<Option<Clock>, Fault> {
    let holds = |x: ExprId| {
        let s = body.ast.expr(x).span;
        s.file == at.file && s.start <= at.start && at.end <= s.end
    };
    let (mut e, mut known, mut guard, mut found) = (root, known.clone(), Clock::Const, None);
    loop {
        let clock = stage_of(body, &known, root, e)?;
        if clock == Clock::Const && guard == Clock::Const {
            return Ok(found);
        }
        let made = clock.max(guard);
        if matches!(made, Clock::Init | Clock::Block) && kept(body, &known, e)? {
            found = Some(made);
        }
        match kids(body, &known, root, e, guard)?.into_iter().find(|kid| holds(kid.expr)) {
            Some(Kid { expr: x, known: k, guard: g, .. }) if g < Clock::Sample => (e, known, guard) = (x, k, g),
            _ => return Ok(found),
        }
    }
}

/// The parts of `e` (a `let` of the body, `root` its value; `known` the clocks of the locals before it) that the stage `at` makes, in the
/// order they are written: each is evaluated and kept in `f.hoisted`, and a panic of one is the panic of the stage.
pub(super) fn pre(f: &mut Frame, known: &Known, root: ExprId, e: ExprId, at: Stage) -> Result<(), Stop> {
    free(f, known, (root, e), e, Clock::from(at))?;
    run_plan(f, known, (root, e), (Clock::from(at), false))
}

/// The name that `e` takes a field or an element of (of a field of it, and so on), and nothing more, past parentheses (S-1197).
pub(super) fn field_of(body: &Body, e: ExprId) -> Option<ExprId> {
    match &body.ast.expr(e).kind {
        ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } if !body.names(e) => {
            let base = *base;
            if body.names(base) { Some(base) } else { field_of(body, base) }
        }
        _ => None,
    }
}

/// The field reads of a name in `e` that the tick `here` makes (§11.3, S-1197: "条件によらず、守りを付けずに刻みごとに読む"): each is read and kept, whatever the conditions on the way to it say; the plan goes into the conditions that this stage decides only.
/// The name of an arm inside `top` (an expression of `root`) has its value where the arm is taken: the plan reads it there.
fn free(f: &mut Frame, known: &Known, (root, top): (ExprId, ExprId), e: ExprId, here: Clock) -> Result<(), Stop> {
    let body = f.body;
    let stop = |fault| Stop { fault, at: body.ast.expr(e).span };
    if !matches!(here, Clock::Tick(_) | Clock::Event(_)) || !reads_field(&body, e) {
        return Ok(());
    }
    if f.low_stack() {
        return Err(stop(LOW_STACK));
    }
    if let Some(name) = field_of(&body, e) {
        let within = matches!(body.target(name), Ok(Target::Local(l)) if body.bound_within(*l, top));
        if within || stage_of(&body, known, root, e).map_err(stop)? != here {
            return Ok(());
        }
        return make_field(f, known, root, e, here);
    }
    if let ExprKind::Par { var, body: inner, .. } = &body.ast.expr(e).kind {
        let inside = with_index(&body, known, var.span).map_err(stop)?;
        return f.replicate(e, |_: &()| 0, |f| free(f, &inside, (root, top), *inner, here)).map(drop);
    }
    for Kid { expr: x, known: k, .. } in kids(&body, known, root, e, Clock::Const).map_err(stop)? {
        free(f, &k, (root, top), x, here)?;
    }
    // The reads of the bindings of the arms of a `match` of a name are made at each tick too, where the pattern of the arm matches (S-1247, `arm_reads`), after the object's own read.
    if matches!(body.ast.expr(e).kind, ExprKind::Match { .. }) {
        arm_reads::from_free(f, known, (root, top), e, here)?;
    }
    Ok(())
}

/// Does `e` hold a field read of a name?
fn reads_field(body: &Body, e: ExprId) -> bool {
    field_of(body, e).is_some() || body.ast.sub_exprs(e).into_iter().any(|x| reads_field(body, x))
}

/// The clock of the events the call `e` gives when `e` is a call (of an instance, with its chain of modifiers) of a flow that gives events, else `None`: the clock of a step that is that call.
pub(super) fn source_clock(body: &Body, e: ExprId) -> Option<Clock> {
    let head = chain_of(body, e).ok().flatten().map_or(e, |c| c.head);
    let call = matches!(body.ast.expr(head).kind, ExprKind::Call { .. });
    (call && matches!(body.called(head), Ok(Called::Flow(_)))).then(|| super::events::call_src(head))
}

/// `ops[i]`, an operand of a call or an operator, evaluated where it is written and kept until the work of the call is done (`forget_early`), when a call written after it has work of its own (S-1233, §11.3: "引数と修飾子の条件を字面の順に評価
/// してから"): a value with no work, a division or the read of an event that the work of the call after it can change, is read before it, and a panic of it comes before one of that call.
pub(super) fn keep_early(
    f: &mut Frame,
    call: ExprId,
    ops: &[ExprId],
    i: usize,
    early: &mut Vec<ExprId>,
) -> Result<(), Stop> {
    let body = f.body;
    let lit = matches!(body.ast.expr(ops[i]).kind, ExprKind::Lit(_));
    let after = ops[i + 1..].iter().any(|y| has_state(&body, *y));
    // A chain reads its arguments and conditions at the ticks of its own boundaries (`feed`), and a stage that is no tick has no `sample` value.
    let ticking = matches!(f.run.as_ref().map(|r| r.stage), Some(Stage::Tick(_) | Stage::Event(_)));
    let chain = !matches!(chain_of(&body, call), Ok(None));
    if lit
        || !after
        || !ticking
        || chain
        || has_state(&body, ops[i])
        || caret(&body, ops[i])
        || f.hoisted.contains_key(&ops[i])
    {
        return Ok(());
    }
    let replicas = f.run.as_ref().map(|r| r.replicas.clone()).unwrap_or_default();
    let v = f.eval(ops[i])?;
    f.hoisted.insert(ops[i], (Clock::Const, HashMap::from([(replicas, v)])));
    early.push(ops[i]);
    Ok(())
}

/// The values `keep_early` kept, taken away.
pub(super) fn forget_early(f: &mut Frame, early: Vec<ExprId>) {
    let replicas = f.run.as_ref().map(|r| r.replicas.clone()).unwrap_or_default();
    for x in early {
        let empty = f.hoisted.get_mut(&x).is_some_and(|k| k.1.remove(&replicas).is_some() && k.1.is_empty());
        if empty {
            f.hoisted.remove(&x);
        }
    }
}

/// May `x`, an operand that a stage written before a call (`keep_early`), be evaluated by the stage `here`: it is of this stage or an earlier one, and reads only what is made. It is what the plan decides (`plan.rs` registers an `Item::Keep` for the
/// operand where it holds), the judgment that the run does not make again: `keep_early` asks only what the values of the run say.
pub(super) fn early_ok(
    body: &Body,
    known: &Known,
    root: ExprId,
    x: ExprId,
    (here, guard): (Clock, Clock),
) -> Result<bool, Fault> {
    Ok(stage_of(body, known, root, x)?.max(guard) <= here && !reads_unknown(body, known, x, x))
}

/// The calls in a part that a stage before made and a faster one reads (its value kept, `Frame::eval`): each does the work it has in the stage this one is in, in the order they are written (S-1233), the part not made again.
pub(super) fn hoisted_calls(f: &mut Frame, e: ExprId) -> Result<(), Stop> {
    let body = f.body;
    if !has_state(&body, e) {
        return Ok(());
    }
    if f.low_stack() {
        return Err(Stop { fault: LOW_STACK, at: body.ast.expr(e).span });
    }
    match &body.ast.expr(e).kind {
        ExprKind::Par { body: inner, .. } => return f.replicate(e, |_: &()| 0, |f| hoisted_calls(f, *inner)).map(drop),
        // The calls of the lets and the tail of a block (an arm of an `if~` is one) that read none of what the block binds do their work as any other; one that reads a name of the block is reached where the block is evaluated.
        ExprKind::Block(b) => {
            let inits = b.stmts.iter().filter_map(|s| match &body.ast.stmt(*s).kind {
                StmtKind::Let { init, .. } => Some(*init),
                _ => None,
            });
            let inits: Vec<ExprId> = inits.chain(b.tail).filter(|x| !reads_bound_within(&body, *x, e)).collect();
            return inits.into_iter().try_for_each(|x| hoisted_calls(f, x));
        }
        // The bindings of an arm are made where the expression is evaluated: what is in them is reached there.
        ExprKind::Match { .. } => return Ok(()),
        _ => {}
    }
    let called = matches!(body.ast.expr(e).kind, ExprKind::Call { .. });
    let kids = if called { operands(&body, e) } else { body.ast.sub_exprs(e) };
    kids.into_iter().try_for_each(|x| hoisted_calls(f, x))?;
    match f.run.as_ref().map(|r| r.stage) {
        Some(Stage::Tick(r)) => {
            let step = f.run.as_ref().and_then(|run| run.step.clone());
            f.work_of(e, Clock::Tick(r), step.as_ref().map(|(known, root)| (&**known, *root)))
        }
        Some(Stage::Event(k)) => {
            let step = f.run.as_ref().and_then(|run| run.step.clone());
            f.work_of(e, Clock::Event(k), step.as_ref().map(|(known, root)| (&**known, *root)))
        }
        _ => Ok(()),
    }
}

/// Does `x` read a name that is bound inside `within`?
fn reads_bound_within(body: &Body, x: ExprId, within: ExprId) -> bool {
    matches!(body.target(x), Ok(Target::Local(l)) if body.names(x) && body.bound_within(*l, within))
        || body.ast.sub_exprs(x).into_iter().any(|y| reads_bound_within(body, y, within))
}

/// Does `e` hold a call of an instance or a delay (what has state, §11.5)?
pub(super) fn has_state(body: &Body, e: ExprId) -> bool {
    matches!(body.ast.expr(e).kind, ExprKind::Call { kind: CallKind::Flow, .. })
        || body.ast.sub_exprs(e).into_iter().any(|x| has_state(body, x))
}

/// The parts of the arguments that the chain at `key` gathers that `here` makes, once in a stage (`Run::gathered`): where the call is written, before its work in the stage (S-1233), and `read_call` does it for a call that an expression reads.
pub(super) fn gather_args(
    f: &mut Frame,
    key: &NodeKey,
    replicas: &[u32],
    known: &Known,
    root: ExprId,
    here: Clock,
) -> Result<(), Stop> {
    let span = f.body.ast.expr(key.call).span;
    let stop = |fault| Stop { fault, at: span };
    let Some(run) = f.run.as_mut() else { return Ok(()) };
    let Some(child) = run.state.children.get(key) else { return Ok(()) };
    let Some(top) = child.levels.last().filter(|t| !t.gathers.is_empty() && Clock::Tick(t.made) <= here) else {
        return Ok(());
    };
    let (gathers, scope, levels) = (top.gathers.clone(), child.scope.clone(), child.levels.clone());
    if !run.gathered.insert(key.clone()) {
        return Ok(());
    }
    let body = f.body;
    let args = port_exprs(args_of(&body, key.call), &levels);
    f.with_bindings(replicas, scope, |f| {
        gathers.iter().try_for_each(|n| {
            let arg = args.get(*n).ok_or(stop(Fault::Internal("a gathered input with no argument")))?;
            free(f, known, (root, *arg), *arg, here)?;
            run_plan(f, known, (root, *arg), (here, false))
        })
    })
}

/// What a name that stands for `e` is (a `let` of it, an arm binding of it as an object): the stage its value is made in (S-1196) and the clock
/// it is read at. A derived clock has no read clock here (an error only where a condition reads it).
pub(super) fn seen_of(body: &Body, known: &Known, root: ExprId, e: ExprId) -> Result<Seen, Fault> {
    seen_of_in(&mut Asked::default(), body, known, root, e)
}

/// [`seen_of`] in the question `asked`.
pub(super) fn seen_of_in(
    asked: &mut Asked,
    body: &Body,
    known: &Known,
    root: ExprId,
    e: ExprId,
) -> Result<Seen, Fault> {
    let stage = stage_in(asked, body, known, root, e)?.rooted();
    let read = match clock_in(asked, body, known, root, e).map(Clock::rooted) {
        Ok(c) => Some(c),
        Err(Fault::Unavailable(_)) => None,
        Err(fault) => return Err(fault),
    };
    Ok(Seen { stage, read })
}

/// What a run of a stage has decided (§11.3: a condition is decided once, where the stage meets it), by the expression, what of it (0 a condition, `n + 1` the condition `n` of an `if~`, `usize::MAX` the object of a `match`) and the replicas.
#[derive(Default)]
pub(super) struct Decided(HashMap<(ExprId, usize, Vec<u32>), Memo>);

type Taken = Option<(usize, Vec<(LocalId, Value)>)>;

enum Memo {
    Truth(bool),
    /// The value of the object, how many arms have been asked (the first that matches is the one taken), and what its pattern binds.
    Object {
        value: Value,
        asked: usize,
        taken: Taken,
    },
}

/// What the end of a stage needs to make a part that reads a `^name` (`Frame::defer_part`): the plan it is of, the steps that choose it (decided again then), and the clocks of the names where it is and the stage that makes it.
#[derive(Clone)]
pub(super) struct Late {
    pub(super) plan: Rc<StagePlan>,
    pub(super) path: Path,
    pub(super) known: Rc<Known>,
    pub(super) here: Clock,
}

type Go<'g> = &'g mut dyn FnMut(&mut Frame) -> Result<(), Stop>;

/// The plan of `top` (a part of `root`, `known` the clocks of its locals) for the stage `here`, run: the parts it makes, the work of its calls, in the order the plan has them (`plan.rs`). `source` is the walk of the call that gives the events of `here`.
pub(super) fn run_plan(
    f: &mut Frame,
    known: &Known,
    (root, top): (ExprId, ExprId),
    (here, source): (Clock, bool),
) -> Result<(), Stop> {
    let stop = |fault| Stop { fault, at: f.body.ast.expr(top).span };
    let plans = f.run.as_ref().map(|r| r.plans.clone()).ok_or(stop(Fault::Internal("no run")))?;
    let stages = Inst::planned(f.body.view, f.body.def, &plans)?.stages;
    let plan = stage_plan(&stages, (&f.body, known), (root, top), (here, source)).map_err(stop)?;
    f.items(&plan, (root, here), None, &plan.items)
}

/// The read of a field of a name (`e`) that the tick `here` makes, where `free` and `arm_reads` reach it, whatever conditions stand round it (S-1197): one that reads a `^name` is made at the end of the stage.
/// Only a `^name` in it defers it, not `reads_late`'s other half: a read of a binding that a `^name` chooses (`v.a` of the arm of a `match` whose guard reads `^hk`) is read only where a late step chooses it, which the end of the stage makes, so making it
/// now or then is the same (`late_part_values_s1244`: f1 to f5 give the same values deferred).
pub(super) fn make_field(f: &mut Frame, known: &Known, root: ExprId, e: ExprId, here: Clock) -> Result<(), Stop> {
    let stop = |fault| Stop { fault, at: f.body.ast.expr(e).span };
    if stage_of(&f.body, known, root, e).map_err(stop)? != here || !kept(&f.body, known, e).map_err(stop)? {
        return Ok(());
    }
    if caret(&f.body, e) { f.defer_part(e, here, known, None) } else { f.make(e, here) }
}

impl<'a> Frame<'a> {
    /// The part `e` made by the stage `here`, kept in its field (the value of the stage before is stale: made again).
    fn make(&mut self, e: ExprId, here: Clock) -> Result<(), Stop> {
        let replicas = self.run.as_ref().map(|r| r.replicas.clone()).unwrap_or_default();
        self.hoisted.entry(e).or_insert((here, HashMap::new())).1.remove(&replicas);
        let v = self.eval(e)?;
        self.hoisted.entry(e).or_insert((here, HashMap::new())).1.insert(replicas, v);
        Ok(())
    }

    /// The part of a late item, made at the end of its stage (`state::commit_from`): when the steps that choose it hold, decided now what the stage could not before, with what they bind.
    pub(super) fn late_part(&mut self, late: &Late, e: ExprId) -> Result<Option<Value>, Stop> {
        let mut made = None;
        self.under(&late.plan, None, late.path, Some((&late.known, late.here)), &mut |f| {
            f.eval(e).map(|v| drop(made.replace(v)))
        })?;
        Ok(made)
    }

    /// The items in order. Each is under its steps (`under`; `base` is the one that all of them are under already: the `par~` they are the body of), and the operands that `Keep` kept are taken away at `Forget` or at the end.
    fn items(&mut self, plan: &Rc<StagePlan>, at: (ExprId, Clock), base: Path, items: &[Item]) -> Result<(), Stop> {
        let mut kept = Vec::new();
        let done = self.run_items(plan, at, base, items, &mut kept);
        forget_early(self, kept.into_iter().map(|(_, x)| x).collect());
        done
    }

    fn run_items(
        &mut self,
        rc: &Rc<StagePlan>,
        (root, here): (ExprId, Clock),
        base: Path,
        items: &[Item],
        kept: &mut Vec<(ExprId, ExprId)>,
    ) -> Result<(), Stop> {
        let plan = &**rc;
        // The steps before the first late one: what the stage decides itself.
        let first = |path: Path| std::iter::successors(path, |i| plan.ways[*i].up).find(|i| !plan.ways[*i].late);
        for item in items {
            match item {
                // What a late step chooses is not met here (the parts under it are made at the end of the stage).
                Item::Decide { path, .. }
                | Item::Work { path, .. }
                | Item::Arms { path, .. }
                | Item::Keep { path, .. }
                    if first(*path) != *path => {}
                Item::Part { e, path, late: false, .. } => {
                    self.under(plan, base, *path, None, &mut |f| f.make(*e, here))?
                }
                // A late part: its place is reserved among what the delays save if the steps before the first late one hold; the end of the stage decides the rest.
                Item::Part { e, path, known, .. } => {
                    let late = Late { plan: rc.clone(), path: *path, known: known.clone(), here };
                    self.under(plan, base, first(*path), None, &mut |f| {
                        f.defer_part(*e, here, known, Some(late.clone()))
                    })?;
                }
                Item::Decide { site, path } => self.under(plan, base, *path, None, &mut |f| f.decide(*site))?,
                Item::Work { call, path, known } => {
                    self.under(plan, base, *path, None, &mut |f| f.work_of(*call, here, Some((&**known, root))))?
                }
                Item::Arms { m, path, known } => self.under(plan, base, *path, None, &mut |f| {
                    let v = f.object(*m)?;
                    arm_reads::arm_reads(f, known, root, *m, &v, here)
                })?,
                Item::Keep { call, ops, i, path } => self.under(plan, base, *path, None, &mut |f| {
                    let mut now = Vec::new();
                    let done = keep_early(f, *call, ops, *i, &mut now);
                    kept.extend(now.into_iter().map(|x| (*call, x)));
                    done
                })?,
                Item::Forget { call } => {
                    let from = kept.iter().rposition(|(c, _)| c != call).map_or(0, |i| i + 1);
                    forget_early(self, kept.drain(from..).map(|(_, x)| x).collect());
                }
                Item::Par { par, path, body } => self.under(plan, base, first(*path), None, &mut |f| {
                    f.replicate(*par, |_: &()| 0, |f| f.items(rc, (root, here), *path, body)).map(drop)
                })?,
            }
        }
        Ok(())
    }

    /// `go` where the steps of `path` below `base` hold, with the bindings they make. At the end of the stage (`late`: the clocks of the names there and the stage) a binding of an arm that the stage did not ask is made when it is of this stage or one before.
    fn under(
        &mut self,
        plan: &StagePlan,
        base: Path,
        path: Path,
        end: Option<(&Known, Clock)>,
        go: Go,
    ) -> Result<(), Stop> {
        match path.filter(|_| path != base) {
            None => go(self),
            Some(i) => {
                let node: &Node = &plan.ways[i];
                self.under(plan, base, node.up, end, &mut |f| f.step(node, end, go))
            }
        }
    }

    fn step(&mut self, node: &Node, end: Option<(&Known, Clock)>, go: Go) -> Result<(), Stop> {
        match node.way {
            Way::If { cond: c, want } | Way::Short { lhs: c, want } => {
                if self.truth_at((c, 0), c)? == want {
                    go(self)
                } else {
                    Ok(())
                }
            }
            // Chosen when the conditions before it are all false.
            Way::Link { head, n } => {
                for k in 0..n {
                    if self.link(head, k)? {
                        return Ok(());
                    }
                }
                go(self)
            }
            // The pattern `n` matches and no arm before it is taken.
            Way::Guard { m, n } => {
                if self.ask(m, n)?.is_some_and(|(t, _)| t < n) {
                    return Ok(());
                }
                let v = self.object(m)?;
                if !self.takes(m, n, &v, false)? {
                    return Ok(());
                }
                let binds = self.pat_values(self.match_of(m)?.0[n].pat)?;
                self.with_bindings(&[], binds, |f| go(f))
            }
            Way::Arm { m, n } => match self.ask(m, n + 1)? {
                Some((t, binds)) if t == n => self.with_bindings(&[], binds, |f| go(f)),
                _ => Ok(()),
            },
            // No condition: the object where the arm is taken and `T.default()` where it is not (S-1131), when the arms up to it have been asked.
            Way::Binds { m, n } => {
                let (arms, _, at) = self.match_of(m)?;
                let locals = self.body.pat_locals(arms[n].pat).map_err(|fault| Stop { fault, at })?;
                let asked = matches!(self.decided.0.get(&self.memo_key(m, usize::MAX)), Some(Memo::Object { asked, .. }) if *asked > n);
                // `s.stage <= here` never sets the numbers of two event sources against each other (`Clock::Event(k)` is a source, not an order): the binding is of the clock of the object and the guards, which is `init` or `block` (below every
                // event), a tick (above every one) or an event of the source the whole `match~` is of, since two sources in one `match~` meet only with a tick (E0815 else, §11.3), and then the binding is the tick's.
                let bound = end.is_some_and(|(known, here)| {
                    locals.first().is_some_and(|l| known.get(l).is_some_and(|s| s.stage <= here))
                });
                if !asked && !bound {
                    return go(self);
                }
                let binds = match self.ask(m, n + 1)? {
                    Some((t, binds)) if t == n => binds,
                    _ => self.default_values(arms[n].pat, at)?,
                };
                self.with_bindings(&[], binds, |f| go(f))
            }
        }
    }

    fn memo_key(&self, e: ExprId, n: usize) -> (ExprId, usize, Vec<u32>) {
        (e, n, self.run.as_ref().map(|r| r.replicas.clone()).unwrap_or_default())
    }

    fn decide(&mut self, site: Site) -> Result<(), Stop> {
        match site {
            Site::Cond(c) => self.truth_at((c, 0), c).map(drop),
            Site::Link { head, n } => self.link(head, n).map(drop),
            Site::Object(m) => self.object(m).map(drop),
            Site::Arm { m, n } => self.ask(m, n + 1).map(drop),
        }
    }

    /// The truth of the condition `c`, decided the first time it is asked.
    fn truth_at(&mut self, (id, n): (ExprId, usize), c: ExprId) -> Result<bool, Stop> {
        let key = self.memo_key(id, n);
        if let Some(Memo::Truth(b)) = self.decided.0.get(&key) {
            return Ok(*b);
        }
        let b = self.truth(c, self.body.ast.expr(c).span)?;
        self.decided.0.insert(key, Memo::Truth(b));
        Ok(b)
    }

    /// The condition `n` of the `if~` `head`.
    fn link(&mut self, head: ExprId, n: usize) -> Result<bool, Stop> {
        // The chain is walked only where the condition is not decided yet (the step `Link` asks all the conditions before it for each item under it).
        if let Some(Memo::Truth(b)) = self.decided.0.get(&self.memo_key(head, n + 1)) {
            return Ok(*b);
        }
        let (links, _) =
            tilde_chain(&self.body, head).map_err(|fault| Stop { fault, at: self.body.ast.expr(head).span })?;
        self.truth_at((head, n + 1), links[n].0)
    }

    fn match_of(&self, m: ExprId) -> Result<(&'a [MatchArm], &'a Ty, Span), Stop> {
        let (ast, at) = (self.body.ast, self.body.ast.expr(m).span);
        let ExprKind::Match { scrutinee, arms, .. } = &ast.expr(m).kind else {
            return Err(Stop { fault: Fault::Internal("not a match"), at });
        };
        Ok((arms, self.body.ty(*scrutinee).map_err(|fault| Stop { fault, at })?, at))
    }

    /// The value of the object of the `match` `m`, evaluated the first time it is asked.
    fn object(&mut self, m: ExprId) -> Result<Value, Stop> {
        let key = self.memo_key(m, usize::MAX);
        if let Some(Memo::Object { value, .. }) = self.decided.0.get(&key) {
            return Ok(value.clone());
        }
        let ExprKind::Match { scrutinee, .. } = &self.body.ast.expr(m).kind else {
            return Err(Stop { fault: Fault::Internal("not a match"), at: self.body.ast.expr(m).span });
        };
        let value = self.eval(*scrutinee)?;
        self.decided.0.insert(key, Memo::Object { value: value.clone(), asked: 0, taken: None });
        Ok(value)
    }

    /// Does the arm `n` of the `match` `m` take the object `v`: its pattern matches (what it binds is put to the locals), and its guard holds when `guard`? The one place of the question for `ask` (the pattern and the guard) and the step `Guard` (the
    /// pattern: the guard is what is under that step).
    fn takes(&mut self, m: ExprId, n: usize, v: &Value, guard: bool) -> Result<bool, Stop> {
        let (arms, ty, at) = self.match_of(m)?;
        self.arm(arms[n].pat, v, ty, arms[n].guard.filter(|_| guard), at)
    }

    /// The arms of the `match` `m` asked from the top up to the first `count` or the first that matches (the pattern, and the guard: S-623, S-1094 (1)): the arm taken so far, with what its pattern binds.
    fn ask(&mut self, m: ExprId, count: usize) -> Result<Taken, Stop> {
        let (arms, _, at) = self.match_of(m)?;
        let key = self.memo_key(m, usize::MAX);
        self.object(m)?;
        loop {
            let Some(Memo::Object { value, asked, taken }) = self.decided.0.get_mut(&key) else {
                return Err(Stop { fault: Fault::Internal("an object that is not kept"), at });
            };
            if taken.is_some() || *asked >= count.min(arms.len()) {
                *asked = (*asked).max(count);
                return Ok(taken.clone());
            }
            let (n, v) = (*asked, value.clone());
            let hit = self.takes(m, n, &v, true)?;
            let found = if hit { Some((n, self.pat_values(arms[n].pat)?)) } else { None };
            if let Some(Memo::Object { asked, taken, .. }) = self.decided.0.get_mut(&key) {
                (*asked, *taken) = (n + 1, found);
            }
        }
    }
}
