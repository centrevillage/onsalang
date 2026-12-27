//! Hoisting (§11.3): "コンパイラは各式を、部分式も含めて、その値と評価されるかどうかが決まる最も遅い段で評価する". The `let`s and the output
//! of a stage are made in `flow::stage`; this is the other half: the parts of a `let` (or of the output) that are of a slower clock than the
//! `let` itself, which a stage before the one of the `let` evaluates, once, whether the value is read or not. The part is the largest one of
//! the stage that is Copy (S-1046 (a): a part that is not Copy is read where it is written, and the Copy parts in it are hoisted by
//! the same rule; Copy is the checker's judgement of §4.6), and it is not a name, a literal, `sample_rate()` or `sample_tick()` (they have a
//! place already, or none, §11.3). The value is kept, so the `let` reads it where it is written and does not make it again (`Frame::hoisted`;
//! the field of the state of §11.6).
//!
//! The stage a part is made at is [`super::stage::stage_of`] (S-1196: the stage its values decide, `at` seen through, when they are of the tickless clocks alone), and the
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
use onsa_syntax::ast::{ExprId, ExprKind, MatchArm, StmtKind};

use super::arm_reads;
use super::events::{chosen_bindings, reads_late};
use super::expr::{Frame, LOW_STACK, Stop};
use super::flow::{Asked, Clock, Inst, Known};
use super::plan::{Item, Node, Path, Site, StagePlan, decided_by, early_reads, event_reads, stage_plan};
use super::rate::{args_of, chain_of, port_exprs};
use super::scalar::Fault;
use super::sema_view::{Body, Called, Stage};
use super::stage::{
    Kid, Way, arm_clocks, chain_exprs, cond_clock_in, has_state, kept, kids, operands, stage_of, tilde_chain,
    with_index,
};
use super::state::NodeKey;
use super::value::Value;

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

/// The clock of the part of `root` (a `let` of the body; `known` as in [`pre`]) that holds `at` and that the stage of its clock
/// makes, as [`pre`] chooses it: the innermost, as a part of `init` in a part of `param` is made at `init`, and a part under a condition of
/// `param` is made at `param` whatever its own clock is. An argument of `init` or `param` of a call in a branch is under the sides decided by its stage alone (`plan::early_reads`, §11.5).
/// `None` when no part of `init` or `param` holds `at` (it is made with its `let`).
pub(super) fn part_clock(body: &Body, known: &Known, root: ExprId, at: Span) -> Result<Option<Clock>, Fault> {
    let holds = |x: ExprId| {
        let s = body.ast.expr(x).span;
        s.file == at.file && s.start <= at.start && at.end <= s.end
    };
    let (mut e, mut known, mut guard, mut found) = (root, known.clone(), Clock::Const, None);
    // The choosing sides on the way, each with those around it.
    let mut sides = Vec::new();
    loop {
        let clock = stage_of(body, &known, root, e)?;
        if clock == Clock::Const && guard == Clock::Const {
            return Ok(found);
        }
        let made = clock.max(guard);
        if matches!(made, Clock::Init | Clock::Param) && kept(body, &known, e)? {
            found = Some(made);
        }
        let mut reads = Vec::new();
        if !sides.is_empty() && matches!(body.ast.expr(e).kind, ExprKind::Call { .. }) {
            known = arm_clocks(&mut Asked::default(), body, &known, root, e)?;
            reads = early_reads(&mut Asked::default(), body, &known, root, e)?;
        }
        let Some(Kid { expr: x, known: k, guard: g, way }) =
            kids(body, &known, root, e, guard)?.into_iter().find(|kid| holds(kid.expr))
        else {
            return Ok(found);
        };
        if way.is_some() {
            sides.push(g);
        }
        // An argument of an event needs no change: `stage_at` reads its clock as `sample` whatever the sides are.
        let early = reads.iter().find(|(y, at)| *y == x && matches!(at, Clock::Init | Clock::Param));
        let g = early
            .map_or(g, |(_, at)| sides.iter().copied().filter(|s| decided_by(*s, *at)).max().unwrap_or(Clock::Const));
        (e, known, guard) = (x, k, g);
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
        if within {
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
        // The calls of the branch taken do their work here (`chosen_branch`); what an event of another source would choose is reached where it is evaluated.
        ExprKind::If { tilde: None, .. } | ExprKind::Match { tilde: None, .. } => {
            let choice = match &body.ast.expr(e).kind {
                ExprKind::If { cond, .. } => *cond,
                ExprKind::Match { scrutinee, .. } => *scrutinee,
                _ => return Err(Stop { fault: Fault::Internal("not a branch"), at: body.ast.expr(e).span }),
            };
            hoisted_calls(f, choice)?;
            return match f.run.as_ref().map(|r| r.stage) {
                Some(Stage::Tick(_) | Stage::Event(_)) if f.choice_read(e)? => f.chosen_branch(e, hoisted_calls),
                _ => Ok(()),
            };
        }
        // The bindings of an arm of a `match~` are made where the expression is evaluated: what is in them is reached there.
        ExprKind::Match { .. } => return Ok(()),
        _ => {}
    }
    let called = matches!(body.ast.expr(e).kind, ExprKind::Call { .. });
    let kids = match &body.ast.expr(e).kind {
        ExprKind::If { tilde: Some(_), .. } => chain_exprs(&body, e),
        _ if called => operands(&body, e),
        _ => body.ast.sub_exprs(e),
    };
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

/// What a run of a stage has decided (§11.3: a condition is decided once, where the stage meets it), by the expression, what of it (0 a condition, `n + 1` the condition `n` of an `if~`, `usize::MAX` the object of a `match`, `usize::MAX - 1` the folded value of a `let`, with no replicas) and the replicas.
#[derive(Default)]
pub(super) struct Decided(HashMap<(ExprId, usize, Vec<u32>), Memo>);

type Taken = Option<(usize, Vec<(LocalId, Value)>)>;

enum Memo {
    Truth(bool),
    Folded(Option<Value>),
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
    let mine = f.run.as_ref().map(|r| r.stages.clone()).ok_or(stop(Fault::Internal("no run")))?;
    let stages = Inst::planned(f.body.view, f.body.def, &mine, &plans)?.stages;
    let plan = stage_plan(&stages, (&f.body, known), (root, top), (here, source)).map_err(stop)?;
    f.items(&plan, (root, here), None, &plan.items)
}

/// The read of a field of a name (`e`) that the tick `here` makes, where `free` and `arm_reads` reach it, whatever conditions stand round it (S-1197): one that the end of the stage decides (`reads_late`) is made there.
pub(super) fn make_field(f: &mut Frame, known: &Known, root: ExprId, e: ExprId, here: Clock) -> Result<(), Stop> {
    let stop = |fault| Stop { fault, at: f.body.ast.expr(e).span };
    if stage_of(&f.body, known, root, e).map_err(stop)? != here || !kept(&f.body, known, e).map_err(stop)? {
        return Ok(());
    }
    let mut chosen = Vec::new();
    chosen_bindings(&f.body, root, &mut chosen);
    if reads_late(&f.body, e, &chosen) { f.defer_part(e, here, known, None) } else { f.make(e, here) }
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

    /// The items in order. Each is under its steps (`under`; `base` is the one that all of them are under already: the `par` they are the body of), and the operands that `Keep` kept are taken away at `Forget` or at the end.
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
                // A step the stage does not read is no reason to stop (§11.5, `Node::read_by`).
                let read = self.run.as_ref().is_none_or(|r| node.read_by(Clock::from(r.stage)));
                self.under(plan, base, node.up, end, &mut |f| {
                    // A branch that no run takes runs no part, whatever the stage reads (S-1555).
                    if node.never.as_ref().map(|n| f.never(n)).transpose()? == Some(true) {
                        Ok(())
                    } else if read {
                        f.step(node, end, go)
                    } else {
                        go(f)
                    }
                })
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
                // `s.stage <= here` never sets the numbers of two event sources against each other (`Clock::Event(k)` is a source, not an order): the binding is of the clock of the object and the guards, which is `init` or `param` (below every
                // event), a tick (above every one) or an event of the source the whole `match~` is of, since two sources in one `match~` meet only with a tick (E0815 else, §11.3), and then the binding is the tick's.
                let bound = end.is_some_and(|(known, here)| {
                    locals.first().is_some_and(|l| known.get(l).is_some_and(|s| s.stage <= here))
                });
                if !asked && !bound {
                    return go(self);
                }
                let binds = match self.ask(m, n + 1)? {
                    Some((t, binds)) if t == n => binds,
                    _ => self.default_values(&arms[n], at)?,
                };
                self.with_bindings(&[], binds, |f| go(f))
            }
        }
    }

    /// Does the stage read what chooses in the `if` or `match` `e`? A tick reads all of it, an event what is of it or before (`Node::read_by`).
    pub(super) fn choice_read(&mut self, e: ExprId) -> Result<bool, Stop> {
        let (body, at) = (self.body, self.body.ast.expr(e).span);
        let stop = |fault| Stop { fault, at };
        let Some((Stage::Event(k), Some((known, root)))) = self.run.as_ref().map(|r| (r.stage, r.step.clone())) else {
            return Ok(true);
        };
        let conds = match &body.ast.expr(e).kind {
            ExprKind::If { cond, .. } => vec![*cond],
            ExprKind::Match { scrutinee, arms, .. } => {
                std::iter::once(*scrutinee).chain(arms.iter().filter_map(|a| a.guard)).collect()
            }
            _ => return Err(stop(Fault::Internal("not a branch"))),
        };
        for c in conds {
            let cc = cond_clock_in(&mut Asked::default(), &body, &known, root, c).map_err(stop)?;
            if !event_reads(cc, Clock::Event(k)) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `go` on the branch of the `if` or `match` `e` that is taken, with the bindings of its arm: the choice is made once where it is written and kept (`Decided`), so the second phase reads the same (§11.3).
    pub(super) fn chosen_branch(
        &mut self,
        e: ExprId,
        go: impl FnOnce(&mut Self, ExprId) -> Result<(), Stop>,
    ) -> Result<(), Stop> {
        let (body, at) = (self.body, self.body.ast.expr(e).span);
        match &body.ast.expr(e).kind {
            ExprKind::If { cond, then, else_, .. } => {
                if self.truth_at((*cond, 0), *cond)? {
                    go(self, *then)
                } else {
                    else_.map_or(Ok(()), |x| go(self, x))
                }
            }
            ExprKind::Match { arms, .. } => match self.ask(e, arms.len())? {
                Some((n, binds)) => self.with_bindings(&[], binds, |f| go(f, arms[n].body)),
                None => Ok(()),
            },
            _ => Err(Stop { fault: Fault::Internal("not a branch"), at }),
        }
    }

    /// What the stage chose for the condition `c`, if it has.
    pub(super) fn chosen_truth(&self, c: ExprId) -> Option<bool> {
        match self.decided.0.get(&self.memo_key(c, 0)) {
            Some(Memo::Truth(b)) => Some(*b),
            _ => None,
        }
    }

    /// Has the stage kept the object of the `match` `m`?
    pub(super) fn has_object(&self, m: ExprId) -> bool {
        self.decided.0.contains_key(&self.memo_key(m, usize::MAX))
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

    /// The value of the tree of the `let` whose value is `init` (`never::Fold`), asked the first time in a run.
    pub(super) fn folded_once(
        &mut self,
        init: ExprId,
        make: impl FnOnce(&mut Self) -> Result<Option<Value>, Stop>,
    ) -> Result<Option<Value>, Stop> {
        let key = (init, usize::MAX - 1, Vec::new());
        if let Some(Memo::Folded(v)) = self.decided.0.get(&key) {
            return Ok(v.clone());
        }
        let v = make(self)?;
        self.decided.0.insert(key, Memo::Folded(v.clone()));
        Ok(v)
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
    pub(super) fn takes(&mut self, m: ExprId, n: usize, v: &Value, guard: bool) -> Result<bool, Stop> {
        let (arms, ty, at) = self.match_of(m)?;
        self.arm(arms[n].pat, v, ty, arms[n].guard.filter(|_| guard), at)
    }

    /// The arms of the `match` `m` asked from the top up to the first `count` or the first that matches (the pattern, and the guard: S-623, S-1094 (1)): the arm taken so far, with what its pattern binds.
    pub(super) fn ask(&mut self, m: ExprId, count: usize) -> Result<Taken, Stop> {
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
