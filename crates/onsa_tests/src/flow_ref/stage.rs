//! The stage a part is made at, and the children of an expression (§11.3, S-1196, S-1157): the judgments that `plan.rs` (which parts a stage makes, and where) and `hoist.rs` (which runs the plan) both ask, so neither uses the other.
//! The stage of an expression ([`stage_of`]), the guard under a condition ([`cond_clock_in`], [`after`], [`made_at`]), the children of an expression with the way each is chosen ([`kids`], [`Way`]), and whether a part is kept ([`kept`]).

use std::collections::HashSet;

use onsa_diag::Span;
use onsa_sema::flow_names::{Delay, FlowBuiltin};
use onsa_sema::{LocalId, Target};
use onsa_syntax::ast::{BinOp, CallKind, ExprId, ExprKind, PatId, StmtKind};

use super::flow::{Asked, Clock, Known, Seen, clock_in, clock_lets, join, seen_local};
use super::rate::{args_of, chain_of};
use super::scalar::Fault;
use super::sema_view::{Body, Called};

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
pub(super) fn atom(body: &Body, e: ExprId) -> bool {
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

pub(super) fn feedback(body: &Body, e: ExprId) -> bool {
    matches!(body.ast.expr(e).kind, ExprKind::Feedback(_))
        || body.ast.value_exprs(e).into_iter().any(|x| feedback(body, x))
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
    for x in body.ast.value_exprs(e) {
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
    for x in body.ast.value_exprs(e) {
        if loops_other_than(body, known, x, mine)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Does `x` (in the part `part`) read a local that has no clock in `known` and that `part` does not bind (a name of a block expression
/// that the walk has not made)? Such a part cannot be made before its own stage.
fn reads_unknown(body: &Body, known: &Known, part: ExprId, x: ExprId) -> bool {
    reads_outer(body, x, &|l| !known.contains_key(&l) && !body.bound_within(l, part))
}

/// Does `x` (in the part `part`) read a name of a let of a block that `part` does not hold? Its value is there only while its block is walked or evaluated, not where the end of a stage or the second phase reads.
pub(super) fn reads_block_let(body: &Body, known: &Known, part: ExprId, x: ExprId) -> bool {
    reads_outer(body, x, &|l| known.get(&l).is_some_and(|s| s.in_block) && !body.bound_within(l, part))
}

/// Does `x` read a local that `which` picks?
pub(super) fn reads_outer(body: &Body, x: ExprId, which: &dyn Fn(LocalId) -> bool) -> bool {
    match &body.ast.expr(x).kind {
        ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::Feedback(_) if body.names(x) => {
            matches!(body.target(x), Ok(Target::Local(l)) if which(*l))
        }
        _ => body.ast.work_exprs(x).into_iter().any(|y| reads_outer(body, y, which)),
    }
}

/// The stage `e` is made in (§11.3, S-1196): that of its values when they are of the tickless clocks alone (a constant, `init`, `param`),
/// whatever clock an `at` in it gives (`at` and a parenthesis are seen through, and so are the names of a `let` of such a value); the
/// clock of the expression when it reads a value of a tick (a delay, the output of an instance, a `sample` input: `(lf at sample) * 2.0`
/// is of `sample`). A conditional form (`if`, `match`, `&&` / `||`) is made at the stage of the clock of its conditions
/// too, `at` counted ("条件に `at` を書いた式は、全体が刻まない値でも、条件が決まる段で選ぶ"), but a condition is made at its own stage:
/// `d != 0` of `(d != 0) at sample` is a part of `param`, and what `sample` decides is the choice.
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
        // A tick is read at the clock `at` gives (`(lf at sample) * 2.0` is of `sample`); a tickless value is made at its own stage.
        K::At { expr, .. } => match stage_in(asked, body, known, root, *expr)? {
            Clock::Tick(_) | Clock::Event(_) => clock_in(asked, body, known, root, e),
            parameter => Ok(parameter),
        },
        K::Path(_) | K::Field { .. } if body.names(e) => match body.target(e)? {
            Target::Local(l) => Ok(seen_local(body, known, root, *l)?.stage),
            _ => Ok(Clock::Const),
        },
        // S-1244 (§11.2, §11.3): `^name` is of the stage its name is made at (`clock_of` gives the clock it is read at), so a part of it in the first argument of a delay is made by that stage.
        // S-1326 (§11.3: the names of a `let` that are counted include those read through `^名前`): the stage of a part that reads `^y` of a `let y = k at sample` (a value of `init` that `at` gives the clock `sample`, with no tick read) is the stage of the `let` (`init`), as when `y` is read; the clock `^y` is read at (`sample`) is the clock of `clock_of`, not the stage.
        K::Feedback(_) => match body.target(e) {
            Ok(Target::Local(l)) => Ok(seen_local(body, known, root, *l)?.stage),
            _ => Ok(Clock::Const),
        },
        _ => {
            let mut stage = Clock::Const;
            for x in body.ast.value_exprs(e) {
                stage = join(stage, stage_in(asked, body, known, root, x)?).unwrap_or(stage);
            }
            for c in conditions(body, e) {
                stage = join(stage, clock_in(asked, body, known, root, c)?).unwrap_or(stage);
            }
            // R-517 (§11.3, §11.4): `sample_tick()` reads the clock of the place that uses it, and an expression that reads it with a tickless value that `at` gave a tick
            // (`sample_tick() % 8 == 4 && (p at (sample / 4))`) is of that tick: its time is the time of the tick, not of each `sample`.
            //
            // R-528 (§11.3, §11.11): an event value with a tickless value that `at` gave a tick (`d * (r at sample)`, `d` of an event, `r` of `param`) is of that tick as well: the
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

/// What chooses a branch, an arm or the right side of a short-circuit operator.
fn conditions(body: &Body, e: ExprId) -> Vec<ExprId> {
    use ExprKind as K;
    match &body.ast.expr(e).kind {
        K::If { cond, .. } => vec![*cond],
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
/// evaluates it at compile time and takes its branch as if `constexpr`, whose `param` part is then made at `param`), so it adds nothing.
pub(super) fn after(guard: Clock, cc: Clock) -> Clock {
    guard.max(cc)
}

/// The stage that makes the part `e` of the clock `clock` under the guard `guard`: the later of the two. A tickless value under a condition of a tick or an event is no part (§11.3: it makes no field of its
/// own, and is evaluated where the branch is reached): `Clock::Const`, no stage. A `panic` is the exception, which the stage of its guard makes. the plan and `default_parts` read this one judgment.
pub(super) fn made_at(body: &Body, e: ExprId, (clock, guard): (Clock, Clock)) -> Clock {
    if clock <= Clock::Param && guard > Clock::Param && !is_panic(body, e) { Clock::Const } else { clock.max(guard) }
}

/// The operands that are in a position that is not a condition: the parts the plan goes on into (the conditional forms and the block
/// expression are walked by themselves; `if` and `match` are not here).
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
    // A name of an event read at a tick (`d at (sample / 4)`) is the last value at that tick, so it is a part of its own, which a name of the tickless clocks is not (§11.3).
    let slow_event = match &body.ast.expr(e).kind {
        ExprKind::At { expr, clock } if clock.ratio.is_some() => {
            matches!(stage_of(body, known, e, *expr)?, Clock::Event(_)) && atom(body, *expr)
        }
        _ => false,
    };
    Ok(copy && (!atom(body, e) || slow_event) && !read_in_place && !reads_unknown(body, known, e, e))
}

/// Is `e` (a part of `root`), of the constant clock where every condition on the way to it is a constant (the callers ask only then), a part of its own that the `init` stage makes, whatever part is around it (§11.3, S-888 (c'))? `plan.rs` makes it
/// and `hoist::part_clock` gives its stage.
pub(super) fn const_part(body: &Body, known: &Known, root: ExprId, e: ExprId) -> Result<bool, Fault> {
    Ok(e != root && kept(body, known, e)?)
}

/// Is the call `call` in a branch of an `if` or an arm of a `match` of its flow (§11.5)? What chooses (a condition, an object, a guard) is not in one.
pub(super) fn in_branch(body: &Body, call: ExprId) -> Result<bool, Fault> {
    fn find(body: &Body, e: ExprId, call: ExprId, inside: bool) -> Option<bool> {
        if e == call {
            return Some(inside);
        }
        let go = |x: ExprId, inside: bool| find(body, x, call, inside);
        match &body.ast.expr(e).kind {
            ExprKind::If { cond, then, else_, .. } => {
                go(*cond, inside).or_else(|| go(*then, true)).or_else(|| else_.and_then(|x| go(x, true)))
            }
            ExprKind::Match { scrutinee, arms, .. } => go(*scrutinee, inside)
                .or_else(|| arms.iter().find_map(|a| a.guard.and_then(|g| go(g, inside)).or_else(|| go(a.body, true)))),
            _ => body.ast.work_exprs(e).into_iter().find_map(|x| go(x, inside)),
        }
    }
    let root = body.view.flow(body.def)?.body;
    find(body, root, call, false).ok_or(Fault::Internal("a call that is not in the body of its flow"))
}

/// The clocks of the names where `call` (a part of `root`) is written, the bindings of the arms of the `match`es that hold it at the fastest clock of what chooses their arm (§11.5: "状態を持つものが読む腕の束縛のクロックは、
/// その束縛の腕の選ぶ側のクロックのうち最も速いもの", the choosing sides of the branches around included, those inside the arm not). What a call and its modifiers read is asked with these.
pub(super) fn arm_clocks(
    asked: &mut Asked,
    body: &Body,
    known: &Known,
    root: ExprId,
    call: ExprId,
) -> Result<Known, Fault> {
    fn holds(body: &Body, x: ExprId, call: ExprId) -> bool {
        let (s, t) = (body.ast.expr(x).span, body.ast.expr(call).span);
        s.file == t.file && s.start <= t.start && t.end <= s.end
    }
    let (mut known, mut e, mut guard, mut raised) = (known.clone(), root, Clock::Const, false);
    while e != call {
        // A let that reads a raised binding has its clock (§11.5: "中の `let` を通して読むものを含む").
        if raised && matches!(body.ast.expr(e).kind, ExprKind::Block(_)) {
            block_lets(body, &mut known, root, e, guard)?;
        }
        let kids = kids_in(asked, body, &known, root, e, guard)?;
        let Some(kid) = kids.into_iter().find(|k| holds(body, k.expr, call)) else { break };
        let mut inner = kid.known;
        if let (Some(Way::Arm { m, n }), ExprKind::Match { arms, .. }) = (kid.way, &body.ast.expr(e).kind) {
            debug_assert_eq!(m, e);
            for l in body.pat_locals(arms[n].pat)? {
                if inner.get(&l).is_some_and(|s| kid.guard > s.stage) {
                    inner.insert(l, Seen::both(kid.guard));
                    raised = true;
                }
            }
        }
        (known, e, guard) = (inner, kid.expr, kid.guard);
    }
    Ok(known)
}

/// The clocks of the names in scope in the body of a `par` whose variable is written at `at`: the index is a constant, one of each replica (§11.3, §11.5, S-1581).
pub(super) fn with_index(body: &Body, known: &Known, at: Span) -> Result<Known, Fault> {
    let mut inside = known.clone();
    inside.insert(body.par_var(at)?, Seen::both(Clock::Const));
    Ok(inside)
}

/// How a child is chosen (§11.3, S-1131): the condition that holds on the way to it, which the child is under when it is not an operand. A condition that is not itself under one (the condition of an `if`, the left side of `&&`, the object of a
/// `match`) has none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Way {
    /// The branch of the `if` `cond` that is taken when `cond` is `want`.
    If { cond: ExprId, want: bool },
    /// The right side of the `&&` (`want`) or `||` (not `want`) whose left side is `lhs`: it is evaluated when `lhs` is `want`.
    Short { lhs: ExprId, want: bool },
    /// The guard of the arm `n` of the `match` `m`: no arm before is taken and the pattern `n` matches (§11.5).
    Guard { m: ExprId, n: usize },
    /// The body of the arm `n` of the `match` `m`: that arm is taken.
    Arm { m: ExprId, n: usize },
}

/// A child of an expression: the clocks of the names in scope there, the guard on the way to it, and how it is chosen.
pub(super) struct Kid {
    pub(super) expr: ExprId,
    pub(super) known: Known,
    pub(super) guard: Clock,
    pub(super) way: Option<Way>,
}

/// Puts in `known` the clocks of the names of the lets of the blocks in `e` (a part of `root`, under the guard `guard`). §11.3: "ブロックの式のクロックと段の数え方は、最後の値の式で決まる", so what reads such a name asks its right side. The evaluator
/// has the lets of every stage, each made in its own (M11-06 A, Ba and C, S-1513): an earlier one than the value of its block is held (`plan.rs` makes it there), a later one is made where it is written (`@mem` moves a value and changes none). The others
/// are `Unavailable`, not a guess: `default` on a let, and what [`later_read`] and `plan.rs` refuse where they meet it.
pub(super) fn block_lets(body: &Body, known: &mut Known, root: ExprId, e: ExprId, guard: Clock) -> Result<(), Fault> {
    // Nothing is asked of an expression with no such let (the object of a `match` may read a `^name` of a loop).
    if !holds_lets(body, e) {
        return Ok(());
    }
    let later = Fault::Unavailable("a let of a block of a later unit");
    let merge = |known: &mut Known, inner: Known| known.extend(inner.into_iter().filter(|(_, s)| s.in_block));
    let chosen =
        |known: &Known, c| cond_clock_in(&mut Asked::default(), body, known, root, c).map(|cc| after(guard, cc));
    match &body.ast.expr(e).kind {
        ExprKind::Block(b) => {
            let mut lets = Vec::new();
            for s in &b.stmts {
                let StmtKind::Let { attrs, pat, default, init, .. } = &body.ast.stmt(*s).kind else {
                    return Err(later);
                };
                if attrs.iter().any(|a| a.name.name != onsa_syntax::attrs::MEM) || default.is_some() {
                    return Err(later);
                }
                lets.push((*pat, *init));
            }
            clock_lets(body, known, &lets, Some(root), guard).map_err(|(_, fault)| fault)?;
            if slow_alias_ahead(body, known, &lets)? {
                return Err(later);
            }
            if let Some(t) = b.tail {
                block_lets(body, known, root, t, guard)?;
            }
        }
        ExprKind::If { cond, then, else_, .. } => {
            block_lets(body, known, root, *cond, guard)?;
            let g = chosen(known, *cond)?;
            std::iter::once(*then).chain(*else_).try_for_each(|x| block_lets(body, known, root, x, g))?;
        }
        ExprKind::Binary { op: BinOp::And | BinOp::Or, lhs, rhs, .. } => {
            block_lets(body, known, root, *lhs, guard)?;
            let g = chosen(known, *lhs)?;
            block_lets(body, known, root, *rhs, g)?;
        }
        ExprKind::Match { scrutinee, arms, .. } => {
            block_lets(body, known, root, *scrutinee, guard)?;
            let object = seen_of(body, known, root, *scrutinee)?;
            let mut acc = chosen(known, *scrutinee)?;
            for arm in arms {
                let mut inner = known.clone();
                inner.extend(body.pat_locals(arm.pat)?.into_iter().map(|l| (l, object)));
                if let Some(g) = arm.guard {
                    block_lets(body, &mut inner, root, g, acc)?;
                    acc = after(acc, cond_clock_in(&mut Asked::default(), body, &inner, root, g)?);
                }
                block_lets(body, &mut inner, root, arm.body, acc)?;
                merge(known, inner);
            }
        }
        ExprKind::Par { var, body: each, .. } => {
            let mut inner = with_index(body, known, var.span)?;
            block_lets(body, &mut inner, root, *each, guard)?;
            merge(known, inner);
        }
        _ => body.ast.work_exprs(e).into_iter().try_for_each(|x| block_lets(body, known, root, x, guard))?,
    }
    Ok(())
}

/// Is there a `^name` (a read of a later `let`) of a `let` of a slow tick or an event that only takes a name or is a constant with `at`? This version has none (E0200).
fn slow_alias_ahead(body: &Body, known: &Known, lets: &[(PatId, ExprId)]) -> Result<bool, Fault> {
    use ExprKind as K;
    for (n, (pat, x)) in lets.iter().enumerate() {
        let names = body.pat_locals(*pat)?;
        let slow = |l| known.get(l).is_some_and(|s| matches!(s.read, Some(Clock::Event(_) | Clock::Tick(..0))));
        let alias =
            matches!(body.ast.expr(*x).kind, K::Path(_) | K::Field { .. } | K::TupleIndex { .. } | K::At { .. });
        if alias && names.iter().any(slow) && lets[..n].iter().any(|l| reads_outer(body, l.1, &|l| names.contains(&l)))
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The values of the lets of the blocks in the arguments and conditions of the parts in `e` that no argument or condition of a part reads (§11.5: "引数と条件の値が読まない `let` は、引数の一部に数えない"): each is made only where it is written.
pub(super) fn unread_lets(body: &Body, e: ExprId, out: &mut HashSet<ExprId>) {
    let (mut read, mut left) = (HashSet::new(), Vec::new());
    part_reads(body, e, &mut read, &mut left);
    reached(body, &mut read, &mut left);
    out.extend(left.into_iter().map(|(_, init)| init));
}

/// The lets of `left` whose names are in `read`, through the other lets taken so; they are taken out of `left`.
fn reached(body: &Body, read: &mut HashSet<LocalId>, left: &mut Vec<(PatId, ExprId)>) -> Vec<(PatId, ExprId)> {
    let mut taken = Vec::new();
    while let Some(i) =
        left.iter().position(|(pat, _)| body.pat_locals(*pat).is_ok_and(|l| l.iter().any(|l| read.contains(l))))
    {
        let (pat, init) = left.swap_remove(i);
        value_reads(body, init, read, left);
        taken.push((pat, init));
    }
    taken
}

/// The lets of blocks that the values of `es` read.
pub(super) fn value_lets(body: &Body, es: impl Iterator<Item = ExprId>) -> Vec<(PatId, ExprId)> {
    let (mut read, mut left) = (HashSet::new(), Vec::new());
    es.for_each(|e| value_reads(body, e, &mut read, &mut left));
    reached(body, &mut read, &mut left)
}

/// [`value_reads`] of the arguments and conditions of each part in `e`.
fn part_reads(body: &Body, e: ExprId, read: &mut HashSet<LocalId>, left: &mut Vec<(PatId, ExprId)>) {
    let head = chain_of(body, e).ok().flatten().map_or(e, |c| c.head);
    if matches!(body.ast.expr(head).kind, ExprKind::Call { .. }) && matches!(body.called(head), Ok(Called::Flow(_))) {
        operands(body, e).into_iter().for_each(|x| value_reads(body, x, read, left));
    }
    body.ast.work_exprs(e).into_iter().for_each(|x| part_reads(body, x, read, left));
}

/// Puts in `read` the locals that the value of `e` reads itself, and in `left` the lets of the blocks of that value.
fn value_reads(body: &Body, e: ExprId, read: &mut HashSet<LocalId>, left: &mut Vec<(PatId, ExprId)>) {
    let ExprKind::Block(b) = &body.ast.expr(e).kind else {
        if let Ok(Target::Local(l)) = body.target(e) {
            read.insert(*l);
        }
        return body.ast.work_exprs(e).into_iter().for_each(|x| value_reads(body, x, read, left));
    };
    left.extend(b.stmts.iter().filter_map(|s| match &body.ast.stmt(*s).kind {
        StmtKind::Let { pat, init, .. } => Some((*pat, *init)),
        _ => None,
    }));
    b.tail.into_iter().for_each(|t| value_reads(body, t, read, left));
}

/// The first argument of `e` if it is a call of a delay, what the delay saves.
pub(super) fn saved_arg(body: &Body, e: ExprId) -> Option<ExprId> {
    let call = matches!(body.ast.expr(e).kind, ExprKind::Call { .. });
    (call && matches!(body.called(e), Ok(Called::Builtin(FlowBuiltin::Delay(_)))))
        .then(|| args_of(body, e).into_iter().nth(Delay::SAVED))
        .flatten()
}

/// Is there a let in the first argument `x` of a delay (of the stage `mine`) that the compiler stops (S-1513 K2, K3) and that the evaluator does not make: one that a part reads and that is not made in its place (`early_let`), or one of
/// another stage in an argument with state or a `^name`?
pub(super) fn closed_lets(body: &Body, known: &Known, root: ExprId, x: ExprId, mine: Clock) -> Result<bool, Fault> {
    let (mut read, mut within, mut lets) = (HashSet::new(), Vec::new(), Vec::new());
    part_reads(body, x, &mut read, &mut within);
    block_stmts(body, x, &mut lets);
    // A let in an argument of a part is made with the argument, wherever the argument is.
    lets.retain(|l| !within.contains(l));
    let stated = has_state(body, x) || loops(body, x);
    for &(pat, init) in &lets {
        if !stated || early_let(body, Some(known), (pat, init), |_| true)? {
            continue;
        }
        // The clock of the names (`block_lets`); a `let _` has none.
        let stage = match body.pat_locals(pat)?.first().and_then(|l| known.get(l)) {
            Some(seen) => seen.stage,
            None => seen_of(body, known, root, init)?.stage,
        };
        if stage != mine {
            return Ok(true);
        }
    }
    for (pat, init) in reached(body, &mut read, &mut lets) {
        if !early_let(body, Some(known), (pat, init), |_| true)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The lets of the blocks in `e`.
fn block_stmts(body: &Body, e: ExprId, out: &mut Vec<(PatId, ExprId)>) {
    if let ExprKind::Block(b) = &body.ast.expr(e).kind {
        out.extend(b.stmts.iter().filter_map(|s| match &body.ast.stmt(*s).kind {
            StmtKind::Let { pat, init, .. } => Some((*pat, *init)),
            _ => None,
        }));
    }
    body.ast.work_exprs(e).into_iter().for_each(|x| block_stmts(body, x, out));
}

/// Is there a `^name` anywhere in `e`, the statements of its blocks too?
fn loops(body: &Body, e: ExprId) -> bool {
    matches!(body.ast.expr(e).kind, ExprKind::Feedback(_)) || body.ast.work_exprs(e).into_iter().any(|x| loops(body, x))
}

/// Is the let `pat = init` of a block in the first argument of a delay made where it is written? Only one that takes a name, a field or an element of a name that has its value (`ready`), and one of a constant: a part or a choice there
/// reads no other let of the argument (S-1513 K2, a check of the compiler), and the rest are made at the end of the stage with what the delay saves (§11.3). Not a `^name`.
pub(super) fn early_let(
    body: &Body,
    known: Option<&Known>,
    (pat, init): (PatId, ExprId),
    ready: impl Fn(LocalId) -> bool,
) -> Result<bool, Fault> {
    let constant = |l| known.and_then(|k| k.get(l)).is_some_and(|s| s.stage == Clock::Const);
    Ok(taken_from(body, init).is_some_and(ready) || body.pat_locals(pat)?.iter().all(constant))
}

/// The local `e` takes, or takes a field or an element of, and nothing more.
pub(super) fn taken_from(body: &Body, e: ExprId) -> Option<LocalId> {
    match &body.ast.expr(e).kind {
        ExprKind::Feedback(_) => None,
        _ if body.names(e) => match body.target(e) {
            Ok(Target::Local(l)) => Some(*l),
            _ => None,
        },
        ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => taken_from(body, *base),
        _ => None,
    }
}

/// Is there a let in a block in `e` (or `e` itself)?
pub(super) fn holds_lets(body: &Body, e: ExprId) -> bool {
    matches!(&body.ast.expr(e).kind, ExprKind::Block(b) if !b.stmts.is_empty())
        || body.ast.work_exprs(e).into_iter().any(|x| holds_lets(body, x))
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
        K::If { cond, then, else_, .. } => {
            let g = after(guard, cond_clock_in(asked, body, known, root, *cond)?);
            let mut out = own(vec![*cond]);
            out.push(kid(*then, known, g, Some(Way::If { cond: *cond, want: true })));
            out.extend(else_.map(|x| kid(x, known, g, Some(Way::If { cond: *cond, want: false }))));
            out
        }
        K::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
            let g = after(guard, cond_clock_in(asked, body, known, root, *lhs)?);
            vec![
                kid(*lhs, known, guard, None),
                kid(*rhs, known, g, Some(Way::Short { lhs: *lhs, want: *op == BinOp::And })),
            ]
        }
        K::Match { scrutinee, arms, .. } => {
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

/// Does `e` hold a call of an instance or a delay (what has state, §11.5)?
pub(super) fn has_state(body: &Body, e: ExprId) -> bool {
    matches!(body.ast.expr(e).kind, ExprKind::Call { kind: CallKind::Flow, .. })
        || body.ast.work_exprs(e).into_iter().any(|x| has_state(body, x))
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
    Ok(Seen { stage, read, rewritten: false, in_block: false })
}
