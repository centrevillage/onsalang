//! The stage a part is made at, and the children of an expression (§11.3, S-1196, S-1157): the judgments that `plan.rs` (which parts a stage makes, and where) and `hoist.rs` (which runs the plan) both ask, so neither uses the other.
//! The stage of an expression ([`stage_of`]), the guard under a condition ([`cond_clock_in`], [`after`], [`made_at`]), the children of an expression with the way each is chosen ([`kids`], [`Way`]), and whether a part is kept ([`kept`]).

use onsa_diag::Span;
use onsa_sema::Target;
use onsa_sema::flow_names::{Delay, FlowBuiltin};
use onsa_syntax::ast::{BinOp, CallKind, ExprId, ExprKind, StmtKind};

use super::flow::{Asked, Clock, Known, Seen, clock_in, join, seen_local};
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

/// The stage `e` is made in (§11.3, S-1196): that of its values when they are of the tickless clocks alone (a constant, `init`, `param`),
/// whatever clock an `at` in it gives (`at` and a parenthesis are seen through, and so are the names of a `let` of such a value); the
/// clock of the expression when it reads a value of a tick (a delay, the output of an instance, a `sample` input: `(lf at sample) * 2.0`
/// is of `sample`). A conditional form (`if`, `match`, `&&` / `||`, and `if~` / `match~`) is made at the stage of the clock of its conditions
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
            for x in body.ast.sub_exprs(e) {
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
    // A name of an event read at a tick (`d at (sample / 4)`) is the last value at that tick, so it is a part of its own, which a name of the tickless clocks is not (§11.3).
    let slow_event = match &body.ast.expr(e).kind {
        ExprKind::At { expr, clock } if clock.ratio.is_some() => {
            matches!(stage_of(body, known, e, *expr)?, Clock::Event(_)) && atom(body, *expr)
        }
        _ => false,
    };
    Ok(copy && (!atom(body, e) || slow_event) && !read_in_place && !reads_unknown(body, known, e, e))
}

/// Is the call `call` in a branch of an `if` or an arm of a `match` of its flow (§11.5)? What chooses (a condition, an object, a guard) is not in one, and the branches of an `if~` and the arms of a `match~` are all made.
pub(super) fn in_branch(body: &Body, call: ExprId) -> Result<bool, Fault> {
    fn find(body: &Body, e: ExprId, call: ExprId, inside: bool) -> Option<bool> {
        if e == call {
            return Some(inside);
        }
        let go = |x: ExprId, inside: bool| find(body, x, call, inside);
        match &body.ast.expr(e).kind {
            ExprKind::If { tilde: Some(_), .. } => chain_exprs(body, e).into_iter().find_map(|x| go(x, inside)),
            ExprKind::If { cond, then, else_, tilde: None } => {
                go(*cond, inside).or_else(|| go(*then, true)).or_else(|| else_.and_then(|x| go(x, true)))
            }
            ExprKind::Match { scrutinee, arms, tilde: None } => go(*scrutinee, inside)
                .or_else(|| arms.iter().find_map(|a| a.guard.and_then(|g| go(g, inside)).or_else(|| go(a.body, true)))),
            _ => body.ast.sub_exprs(e).into_iter().find_map(|x| go(x, inside)),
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
    let (mut known, mut e, mut guard) = (known.clone(), root, Clock::Const);
    while e != call {
        let kids = kids_in(asked, body, &known, root, e, guard)?;
        let Some(kid) = kids.into_iter().find(|k| holds(body, k.expr, call)) else { break };
        let mut inner = kid.known;
        if let (Some(Way::Arm { m, n }), ExprKind::Match { arms, .. }) = (kid.way, &body.ast.expr(e).kind) {
            debug_assert_eq!(m, e);
            for l in body.pat_locals(arms[n].pat)? {
                if inner.get(&l).is_some_and(|s| kid.guard > s.stage) {
                    inner.insert(l, Seen::both(kid.guard));
                }
            }
        }
        (known, e, guard) = (inner, kid.expr, kid.guard);
    }
    Ok(known)
}

/// The clocks of the names in scope in the body of a `par` whose variable is written at `at`: the index is of `init` (§11.5).
pub(super) fn with_index(body: &Body, known: &Known, at: Span) -> Result<Known, Fault> {
    let mut inside = known.clone();
    inside.insert(body.par_var(at)?, Seen::both(Clock::Init));
    Ok(inside)
}

/// The conditions and branches of the `if~` `head` in the order written (the `else` last). The `if` of an `else if` of the chain carries no `~` and is no `if` of its own: a walk over the sub-expressions that takes a plain `if` for a branch
/// goes through these.
pub(super) fn chain_exprs(body: &Body, head: ExprId) -> Vec<ExprId> {
    let (mut out, mut at) = (Vec::new(), head);
    while let ExprKind::If { cond, then, else_, .. } = &body.ast.expr(at).kind {
        out.extend([*cond, *then]);
        match else_ {
            Some(rest) if matches!(body.ast.expr(*rest).kind, ExprKind::If { .. }) => at = *rest,
            rest => {
                out.extend(*rest);
                break;
            }
        }
    }
    out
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
        || body.ast.sub_exprs(e).into_iter().any(|x| has_state(body, x))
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
    Ok(Seen { stage, read, rewritten: false })
}
