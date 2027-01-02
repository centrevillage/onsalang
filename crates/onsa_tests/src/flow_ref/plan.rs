//! The plan of a stage (W8-06 Uc1a, §11.3): what a stage `here` does where it reaches a `let` or the output, as a list of items made once for a flow, with no values. A part that the stage makes (`Part`), the work a call has (`Work`,
//! S-1233), the operands kept before a call (`Keep`, `Forget`), the bodies of a `par` (`Par`), and the places that a condition or an object decides (`Decide`, `Arms`), in the order the stage meets them. Each item has its *path*: the steps of the
//! conditions and the bindings on the way to it from the top (`Way`, as a chain of [`Node`]s that shares what is common), and a step is *late* when the condition that chooses it reads a `^name` or a binding that a `^name` chooses, so what is under it is
//! made at the end of its stage (§11.3: "その位置を選ぶ条件に `^名前` を書いたもの"); the name's own stage is not looked at (R-586). Two invariants (`plan_tests`):
//! (I1) no `Work` is under a step of a right side or a guard (E0806, E0811); a call in a branch of `if` or an arm of `match` does its work where the steps that choose it hold, at `init`, `param` and an event only
//! the steps that the stage reads (`Node::read_by`), the rest being no reason to stop the part's stage (§11.5);
//! (I2) a late part holds no call of an instance: what the end of the stage adds is the saves of delays, which follow the frame of the part (S-1244). `hoist::run_plan` runs it.
//!
//! The items are in the order of the evaluation of a stage (§3.5, S-1233), with the conditions that a stage decides placed as `Decide` where the stage evaluates them.
//! `hoist::free` and `arm_reads` (the field reads that are made at each tick whatever the conditions say) are no part of a plan: they stay as they are.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;

use onsa_sema::LocalId;
use onsa_syntax::ast::{BinOp, CallKind, ExprId, ExprKind, MatchArm, PatId, StmtKind};

use super::events::{chosen_bindings, reads_late};
use super::flow::{Asked, Clock, Known};
use super::hoist::field_of;
use super::never::{Lets, Never, fold};
use super::rate::{Chain, args_of, chain_of};
use super::reread::stages_of;
use super::scalar::Fault;
use super::sema_view::{Body, Called, input_clock};
use super::stage::{
    Way, after, arm_clocks, cond_clock_in, const_part, early_let, early_ok, has_state, holds_lets, kept, kids_in,
    made_at, operands, reads_outer, saved_arg, seen_of_in, stage_in, taken_from, unread_lets, with_index,
};

/// A path: the last node of the steps on the way to an item, or none (nothing chooses it).
pub(super) type Path = Option<usize>;

/// A step on the way to an item: the way it is chosen, the step before it, and whether the end of the stage decides it (this step or one before it is chosen by a condition that is late).
#[derive(Debug)]
pub(super) struct Node {
    pub(super) up: Path,
    pub(super) way: Way,
    pub(super) late: bool,
    /// The clock of what chooses this step (for a `match` the object and the guards up to it), and with the choosing sides around (`after`), for `read_by`.
    pub(super) cc: Clock,
    pub(super) guard: Clock,
    /// The branch of the step is one that no run takes, when this says so (S-1555).
    pub(super) never: Option<Never>,
}

impl Node {
    /// Is the step one the stage `here` reads (§11.5: "部品の `init`・`param` の段と、その段で読む引数は、囲む枝のうち、選ぶ側の全てがその段までに決まるものが取られないときは動かず")? At `init` and `param` the sides of this branch and of those around are decided by then; at an event the side of this one is of
    /// the event or before, or `sample_tick()` alone (§11.5 the E0815 of an event from outside is per branch: "`sample_tick()` は読める"). A step a stage does not read is no reason for the part not to run.
    pub(super) fn read_by(&self, here: Clock) -> bool {
        match here {
            Clock::Init | Clock::Param => decided_by(self.guard, here),
            Clock::Event(_) => event_reads(self.cc, here),
            _ => true,
        }
    }
}

/// Is a choosing side whose guard (with the sides around it) is `guard` decided by the stage `at` (`init` or `param`, §11.5)?
pub(super) fn decided_by(guard: Clock, at: Clock) -> bool {
    guard <= at
}

/// The arguments and conditions of the call `e` that the part reads at `init`, `param` or an event (after `reread::stages_of`), each with that stage (§11.5): empty when `e` is no call of a flow.
pub(super) fn early_reads(
    asked: &mut Asked,
    body: &Body,
    known: &Known,
    root: ExprId,
    e: ExprId,
) -> Result<Vec<(ExprId, Clock)>, Fault> {
    let chain = chain_of(body, e)?;
    let (head, bounds) = chain.as_ref().map_or((e, &[][..]), |c| (c.head, &c.bounds[..]));
    if !matches!(body.ast.expr(head).kind, ExprKind::Call { kind: CallKind::Flow, .. }) {
        return Ok(Vec::new());
    }
    let Called::Flow(def) = body.called(head)? else { return Ok(Vec::new()) };
    let decl = body.view.flow(def)?;
    let stages = stages_of(body, known, root, (decl, head, bounds))?;
    let mut read = Vec::new();
    for (n, arg) in args_of(body, head).into_iter().enumerate() {
        let at = match (stages.get(n).copied().flatten(), input_clock(decl, n)?) {
            (Some(stage), _) => stage,
            (None, Clock::Event(_)) => stage_in(asked, body, known, root, arg)?,
            (None, declared) => declared,
        };
        read.push((arg, at));
    }
    for c in chain.iter().flat_map(Chain::conds) {
        let cc = cond_clock_in(asked, body, known, root, c)?;
        if matches!(cc, Clock::Event(_)) {
            read.push((c, cc));
        }
    }
    read.retain(|(_, at)| matches!(at, Clock::Init | Clock::Param | Clock::Event(_)));
    Ok(read)
}

/// Is a choosing side of the clock `cc` one that the event stage `here` reads (§11.5: the tickless values, the values of its event, "`sample_tick()` は読める")?
pub(super) fn event_reads(cc: Clock, here: Clock) -> bool {
    cc <= Clock::Param || cc == here || cc == Clock::AMBIENT
}

/// What a condition decides, kept where the stage evaluates it (S-1157).
#[derive(Debug, Clone, Copy)]
pub(super) enum Site {
    Cond(ExprId),
    /// The object of the `match` `m`.
    Object(ExprId),
    Arm {
        m: ExprId,
        n: usize,
    },
}

/// An item of a plan, in the order the stage meets them. Each says where it is (`path`) when it is chosen by a condition or binds; `known` is the clocks of the names in scope there (a `Part`, a `Work` and the `Arms` read them).
#[derive(Debug)]
pub(super) enum Item {
    /// The part `e` that the stage makes: at its place, or at the end of the stage when `late`.
    Part {
        e: ExprId,
        path: Path,
        late: bool,
        known: Rc<Known>,
    },
    /// A condition that the stage decides here, to be kept for the items under it.
    Decide {
        site: Site,
        path: Path,
    },
    /// The work of the call `call` in the stage (S-1233).
    Work {
        call: ExprId,
        path: Path,
        known: Rc<Known>,
    },
    /// `ops[i]`, an operand of `call`, is evaluated where it is written and kept until the work of the call is done (`hoist::keep_early`), and `Forget` takes the kept ones away.
    Keep {
        call: ExprId,
        ops: Rc<[ExprId]>,
        i: usize,
        path: Path,
    },
    Forget {
        call: ExprId,
    },
    /// The items of the body of the `par` `par`, once for each replica.
    Par {
        par: ExprId,
        path: Path,
        body: Rc<[Item]>,
    },
    /// The names of a let of a block, for the items after it: made by its parts before, or read where it is a name (`Frame::bind`).
    Bind {
        pat: PatId,
        init: ExprId,
        path: Path,
    },
    /// The reads of the bindings of the arms of the `match` `m` (`arm_reads`), after its object is decided.
    Arms {
        m: ExprId,
        path: Path,
        known: Rc<Known>,
    },
}

/// The items of a plan and the steps they are on.
#[derive(Debug)]
pub(super) struct StagePlan {
    pub(super) ways: Vec<Node>,
    pub(super) items: Rc<[Item]>,
}

/// The plans made for a flow, by (the `let` they are of, where they start, the stage, a source): one for each, made at the first ask.
pub(super) type Stages = Rc<RefCell<BTreeMap<(ExprId, ExprId, Clock, bool), Rc<StagePlan>>>>;

/// The plan of the walk of `top` (a part of `root`, a `let` of the body) by the stage `here`, or of the parts of the call that gives the events of `here` (`source`), with `known` the clocks of the locals of the `let`. Made once for each flow (`stages`).
pub(super) fn stage_plan(
    stages: &Stages,
    (body, known): (&Body, &Known),
    (root, top): (ExprId, ExprId),
    (here, source): (Clock, bool),
) -> Result<Rc<StagePlan>, Fault> {
    let key = (root, top, here, source);
    if let Some(plan) = stages.borrow().get(&key) {
        return Ok(plan.clone());
    }
    let (mut chosen, mut out) = (Vec::new(), Vec::new());
    chosen_bindings(body, root, &mut chosen);
    let mut reg = Reg {
        body: *body,
        root,
        here,
        asked: Asked::default(),
        chosen,
        event_args: Vec::new(),
        event_guard: None,
        closed: Vec::new(),
        indexes: Vec::new(),
        unread: HashSet::new(),
        floor: Clock::Const,
        ways: Vec::new(),
        shared: None,
        lets: Lets::new(),
        saves: Vec::new(),
        later: Vec::new(),
    };
    saves_with_lets(body, root, &mut reg.saves);
    par_vars(body, root, &mut reg.indexes)?;
    unread_lets(body, root, &mut reg.unread);
    let known = reg.enter(known, root, top)?;
    if source {
        reg.source(&known, top, true, None, &mut out)?;
    } else {
        reg.walk(&known, top, Clock::Const, None, &mut out)?;
    }
    let plan = Rc::new(StagePlan { ways: reg.ways, items: out.into() });
    stages.borrow_mut().insert(key, plan.clone());
    Ok(plan)
}

struct Reg<'a> {
    body: Body<'a>,
    root: ExprId,
    here: Clock,
    asked: Asked,
    /// The bindings of the arms that a `^name` chooses (`events::chosen_bindings`), in the whole `let`.
    chosen: Vec<LocalId>,
    ways: Vec<Node>,
    /// The last set of clocks that an item was given, shared by the items that follow with the same.
    shared: Option<Rc<Known>>,
    lets: Lets,
    /// The arguments and conditions of the calls in branches that the part reads at an event, and, while one is walked, all the choosing sides around it (S-1571 (c)).
    event_args: Vec<ExprId>,
    event_guard: Option<Clock>,
    /// The names of the lets of blocks that the arguments of a part may not read at this stage (`block_let`).
    closed: Vec<LocalId>,
    /// The indexes of the `par`s, and the names that only take them: their stage is the constant one, but they are no constant `let` (S-1644).
    indexes: Vec<LocalId>,
    /// The lets of the arguments of parts that the values do not read (`stage::unread_lets`), and the guard of the calls around the argument that is walked, which they are under.
    unread: HashSet<ExprId>,
    floor: Clock,
    /// The first arguments with lets of the delays in `root`, each with its delay, and the names of the lets in them that this stage leaves to the end of the stage (`block_let`).
    saves: Vec<(ExprId, ExprId)>,
    later: Vec<LocalId>,
}

impl Reg<'_> {
    /// Is `e` in the first argument of a delay that this stage stores (the innermost one with lets)? What such a delay saves is made at the end of its stage (§11.3): the stage makes none of it here, the calls and what a part takes of it excepted.
    fn saved(&mut self, known: &Known, e: ExprId) -> Result<bool, Fault> {
        let Some(delay) = self.save_of(e) else { return Ok(false) };
        Ok(stage_in(&mut self.asked, &self.body, known, self.root, delay)? <= self.here)
    }

    /// The delay whose first argument with lets holds `e`, the innermost.
    fn save_of(&self, e: ExprId) -> Option<ExprId> {
        let at = self.body.ast.expr(e).span;
        let holding = self.saves.iter().filter_map(|&(x, delay)| {
            let s = self.body.ast.expr(x).span;
            (s.file == at.file && s.start <= at.start && at.end <= s.end).then_some((s.end - s.start, delay))
        });
        holding.min_by_key(|(len, _)| *len).map(|(_, delay)| delay)
    }

    fn rc(&mut self, known: &Known) -> Rc<Known> {
        match &self.shared {
            Some(k) if **k == *known => k.clone(),
            _ => self.shared.insert(Rc::new(known.clone())).clone(),
        }
    }

    fn step(&mut self, up: Path, way: Way, late: bool, (cc, guard): (Clock, Clock)) -> Path {
        let late = late || self.late(up);
        self.ways.push(Node { up, way, late, cc, guard, never: None });
        Some(self.ways.len() - 1)
    }

    fn mark(&mut self, path: Path, never: Never) {
        if let Some(i) = path {
            self.ways[i].never = Some(never);
        }
    }

    fn late(&self, path: Path) -> bool {
        path.is_some_and(|i| self.ways[i].late)
    }

    /// Does the end of the stage decide `x` (a condition or a part)?
    fn is_late(&self, x: ExprId) -> bool {
        reads_late(&self.body, x, &self.chosen)
    }

    /// The call `e` has work of its own (an instance, or a chain on one: `Frame::work_of`).
    fn works(&self, e: ExprId) -> bool {
        let head = chain_of(&self.body, e).ok().flatten().map_or(e, |c| c.head);
        matches!(self.body.ast.expr(head).kind, ExprKind::Call { kind: CallKind::Flow, .. })
    }

    /// The clocks at `top`, a part of `e`, including the index of each enclosing `par`.
    fn enter(&mut self, known: &Known, e: ExprId, top: ExprId) -> Result<Known, Fault> {
        let holds = |x: ExprId| {
            let (s, t) = (self.body.ast.expr(x).span, self.body.ast.expr(top).span);
            s.file == t.file && s.start <= t.start && t.end <= s.end
        };
        if e == top {
            return Ok(known.clone());
        }
        let kids = kids_in(&mut self.asked, &self.body, known, self.root, e, Clock::Const)?;
        match kids.into_iter().find(|kid| holds(kid.expr)) {
            Some(kid) => self.enter(&kid.known, kid.expr, top),
            None => Ok(known.clone()),
        }
    }

    /// The parts of a call (an argument and the like) that the stage of its events makes where it meets the call, in the order of the kids. `lets` is false where the walk of `e` that follows (`visit`) goes through the lets of its blocks, so
    /// that the parts and the calls in them are met once.
    fn source(&mut self, known: &Known, e: ExprId, lets: bool, path: Path, out: &mut Vec<Item>) -> Result<(), Fault> {
        for kid in kids_in(&mut self.asked, &self.body, known, self.root, e, Clock::Const)? {
            // A block, or a conditional form with lets (their places are under its conditions).
            let blocks = block_with_lets(&self.body, kid.expr)
                || (conditional(&self.body, kid.expr) && holds_lets(&self.body, kid.expr));
            if blocks {
                if lets {
                    self.descend(&kid.known, kid.expr, Clock::Const, path, out)?;
                }
            } else if stage_in(&mut self.asked, &self.body, &kid.known, self.root, kid.expr)? == self.here {
                self.walk(&kid.known, kid.expr, kid.guard, path, out)?;
            } else {
                self.source(&kid.known, kid.expr, lets, path, out)?;
            }
        }
        Ok(())
    }

    /// What the stage does at `e`, under the guard `guard` and the steps `path`.
    fn walk(&mut self, known: &Known, e: ExprId, guard: Clock, path: Path, out: &mut Vec<Item>) -> Result<(), Fault> {
        let clock = stage_in(&mut self.asked, &self.body, known, self.root, e)?;
        // S-1571 (c): an `init` or `param` part of an argument read at an event is under all the sides around the call. A side later than `param` leaves it to be evaluated where the argument is read.
        let mut guard = guard;
        if let Some(call) = self.event_guard.filter(|_| matches!(clock, Clock::Init | Clock::Param)) {
            guard = guard.max(call);
            if guard > Clock::Param && !has_state(&self.body, e) {
                return Ok(());
            }
        }
        if clock == Clock::Const && guard == Clock::Const {
            // The lets of a block of a constant value are each of their own stage (§11.3).
            if holds_lets(&self.body, e) {
                self.descend(known, e, guard, path, out)?;
            }
            // A part of the constant clock inside a bigger expression is evaluated at compile time, once, where the conditions on the way to it (all constants, S-888 (c')) take it (§11.3): the `Init` stage is the one the evaluator has for it.
            if self.here == Clock::Init && const_part(&self.body, known, self.root, e)? {
                let late = self.late(path) || self.is_late(e);
                out.push(Item::Part { e, path, late, known: self.rc(known) });
            }
            return Ok(());
        }
        let made = made_at(&self.body, e, (clock, guard));
        if made < self.here {
            if matches!(self.here, Clock::Event(_)) && has_state(&self.body, e) && !block_with_lets(&self.body, e) {
                self.source(known, e, false, path, out)?;
            }
            return self.visit(known, e, guard, path, out);
        }
        if made == self.here && !self.saved(known, e)? && kept(&self.body, known, e)? {
            // The lets of the blocks in it are made first, each in its place, so that each has its own value for the stages after (a value of a slow tick is not computed again).
            if holds_lets(&self.body, e) && !self.works(e) {
                self.descend(known, e, guard, path, out)?;
            }
            let late = self.late(path) || self.is_late(e);
            out.push(Item::Part { e, path, late, known: self.rc(known) });
            return Ok(());
        }
        if made == self.here && chain_of(&self.body, e)?.is_some() {
            out.push(Item::Work { call: e, path, known: self.rc(known) });
            return Ok(());
        }
        let start = out.len();
        self.descend(known, e, guard, path, out)?;
        let keeps = out[start..].iter().any(|i| matches!(i, Item::Keep { call, .. } if *call == e));
        if self.works(e) {
            out.push(Item::Work { call: e, path, known: self.rc(known) });
        }
        if keeps {
            out.push(Item::Forget { call: e });
        }
        Ok(())
    }

    /// The work of the calls and the lets of the blocks in `e`, a part that a stage before made (the calls take no condition).
    fn visit(&mut self, known: &Known, e: ExprId, guard: Clock, path: Path, out: &mut Vec<Item>) -> Result<(), Fault> {
        if !has_state(&self.body, e) && !holds_lets(&self.body, e) {
            return Ok(());
        }
        // The calls and the lets of a branch are under the steps that choose it here too.
        if block_with_lets(&self.body, e) || conditional(&self.body, e) {
            return self.descend(known, e, guard, path, out);
        }
        if let ExprKind::Par { var, body: inner, .. } = &self.body.ast.expr(e).kind {
            let (inside, mut each) = (with_index(&self.body, known, var.span)?, Vec::new());
            self.visit(&inside, *inner, guard, path, &mut each)?;
            if !each.is_empty() {
                out.push(Item::Par { par: e, path, body: each.into() });
            }
            return Ok(());
        }
        let ops: Rc<[ExprId]> = operands(&self.body, e).into();
        let mut keeps = false;
        for kid in kids_in(&mut self.asked, &self.body, known, self.root, e, guard)? {
            self.visit(&kid.known, kid.expr, kid.guard, path, out)?;
            if let Some(i) = ops.iter().position(|o| *o == kid.expr) {
                if early_ok(&self.body, &kid.known, self.root, kid.expr, (self.here, kid.guard))?
                    && !self.saved(&kid.known, kid.expr)?
                {
                    out.push(Item::Keep { call: e, ops: ops.clone(), i, path });
                    keeps = true;
                }
            }
        }
        if self.works(e) {
            out.push(Item::Work { call: e, path, known: self.rc(known) });
        }
        if keeps {
            out.push(Item::Forget { call: e });
        }
        Ok(())
    }

    /// The branches `under` of a conditional form that `site` decides, after its condition (`cc`, the guard `g` counted in): none when a later stage decides it (`g > here`) or when a constant one has no part under it; else the `Decide` first, if this
    /// stage evaluates it (not a late one), and the branches.
    fn decide(
        &mut self,
        (site, path, late): (Site, Path, bool),
        (cc, g): (Clock, Clock),
        saved: bool,
        under: Vec<Item>,
        out: &mut Vec<Item>,
    ) {
        if (cc == Clock::Const && !has_part(&under) && !has_call(&under))
            || (g > self.here && !self.runs_later_sides())
            || (saved && !has_call(&under))
        {
            return;
        }
        // Where a later stage chooses, `under` holds the calls and what they read, which the stage does whatever the choice (`Node::read_by`).
        if g <= self.here && !late && !self.late(path) {
            out.push(Item::Decide { site, path });
        }
        out.extend(under);
    }

    /// Does the stage run the parts whose choice it does not read (§11.5)? A tick does not: the slower ticks of a part in a branch are run in the `sample` of the part (`rate::branch_level`).
    fn runs_later_sides(&self) -> bool {
        matches!(self.here, Clock::Init | Clock::Param | Clock::Event(_))
    }

    /// The guard the arguments and conditions of the call `e` are walked under, where it is not the guard of the call (§11.5): those the part reads at `init`, `param` or an event (after `reread::stages_of`) are not under the choosing
    /// sides that are later than that stage.
    fn read_guards(&mut self, known: &Known, e: ExprId, path: Path) -> Result<Vec<(ExprId, Clock)>, Fault> {
        let (body, root) = (self.body, self.root);
        if path.is_none() {
            return Ok(Vec::new());
        }
        let read = early_reads(&mut self.asked, &body, known, root, e)?;
        if read.iter().any(|(x, at)| *at == self.here && reads_outer(&body, *x, &|l| self.closed.contains(&l))) {
            return Err(Fault::Unavailable("a let of a block of a later unit"));
        }
        self.event_args.extend(read.iter().filter(|(_, at)| matches!(at, Clock::Event(_))).map(|(x, _)| *x));
        let below = |(x, at): (ExprId, Clock)| {
            let steps = std::iter::successors(path, |i| self.ways[*i].up).map(|i| &self.ways[i]);
            let guard = steps
                .filter(|n| n.read_by(at))
                .map(|n| if matches!(at, Clock::Event(_)) { n.cc } else { n.guard })
                .max();
            (x, guard.unwrap_or(Clock::Const))
        };
        Ok(read.into_iter().map(below).collect())
    }

    /// The reads of the arms' bindings (`arm_reads`) are made at an event, for an object made at it, once the object is decided.
    fn arms(&mut self, (m, known): (ExprId, &Known), object: Clock, path: Path, out: &mut Vec<Item>) {
        if matches!(self.here, Clock::Event(_)) && object == self.here {
            out.push(Item::Arms { m, path, known: self.rc(known) });
        }
    }

    /// The parts inside `e`, which the stage does not make as a whole.
    fn descend(
        &mut self,
        known: &Known,
        e: ExprId,
        guard: Clock,
        path: Path,
        out: &mut Vec<Item>,
    ) -> Result<(), Fault> {
        use ExprKind as K;
        let (body, root) = (self.body, self.root);
        match &body.ast.expr(e).kind {
            K::If { cond, then, else_, .. } => {
                self.walk(known, *cond, guard, path, out)?;
                let cc = cond_clock_in(&mut self.asked, &body, known, root, *cond)?;
                let (g, late, mut under) = (after(guard, cc), self.is_late(*cond), Vec::new());
                let side = fold((&body, known, root), &mut self.lets, &[], *cond)?;
                for (x, want) in std::iter::once((*then, true)).chain(else_.map(|x| (x, false))) {
                    let p = self.step(path, Way::If { cond: *cond, want }, late, (cc, g));
                    self.mark(p, Never::If { cond: side.clone(), want });
                    self.walk(known, x, g, p, &mut under)?;
                }
                let saved = self.saved(known, e)?;
                self.decide((Site::Cond(*cond), path, late), (cc, g), saved, under, out);
            }
            K::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
                self.walk(known, *lhs, guard, path, out)?;
                let cc = cond_clock_in(&mut self.asked, &body, known, root, *lhs)?;
                let (g, late, mut under) = (after(guard, cc), self.is_late(*lhs), Vec::new());
                let p = self.step(path, Way::Short { lhs: *lhs, want: *op == BinOp::And }, late, (cc, g));
                self.walk(known, *rhs, g, p, &mut under)?;
                let saved = self.saved(known, e)?;
                self.decide((Site::Cond(*lhs), path, late), (cc, g), saved, under, out);
            }
            K::Match { scrutinee, arms, .. } => self.match_arms(known, (e, scrutinee, arms), guard, path, out)?,
            K::Par { var, body: inner, .. } => {
                let (inside, mut each) = (with_index(&body, known, var.span)?, Vec::new());
                self.walk(&inside, *inner, guard, path, &mut each)?;
                if !each.is_empty() {
                    out.push(Item::Par { par: e, path, body: each.into() });
                }
            }
            K::Block(b) => {
                for s in &b.stmts {
                    if let StmtKind::Let { pat, init, .. } = &body.ast.stmt(*s).kind {
                        self.block_let(known, (*pat, *init), guard, path, out)?;
                    }
                }
                if let Some(t) = b.tail {
                    self.walk(known, t, guard, path, out)?;
                }
            }
            _ => {
                let ops: Rc<[ExprId]> = operands(&body, e).into();
                // What a call in a branch reads of the arms around it has the clocks of what chooses them (`arm_clocks`).
                let seen = match (path, &body.ast.expr(e).kind) {
                    (Some(_), ExprKind::Call { .. }) => arm_clocks(&mut Asked::default(), &body, known, root, e)?,
                    _ => known.clone(),
                };
                // A question keys its answers by the names alone, so what was asked with other clocks is not for these.
                let outer = (seen != *known).then(|| std::mem::take(&mut self.asked));
                let guards = self.read_guards(&seen, e, path)?;
                let known = &seen;
                for (i, x) in ops.iter().enumerate() {
                    let (outer_event, outer_floor) = (self.event_guard, self.floor);
                    // S-1571 (c): what the part reads at an event is under all the sides around its call, the arguments of the calls inside it too (their guard of an event leaves out the sides it does not read); what a part reads at
                    // `init` or `param` is under the guard of that stage (§11.5), and the rest stays under what holds it. A chain of modifiers is a call of its head (`works`).
                    if self.works(e) {
                        self.floor = self.floor.max(guard);
                        if self.event_args.contains(x) {
                            self.event_guard = Some(after(guard, outer_event.unwrap_or(Clock::Const)));
                        } else if guards.iter().any(|(y, _)| y == x) {
                            self.event_guard = None;
                        }
                    }
                    let guard = guards.iter().find(|(y, _)| y == x).map_or(guard, |(_, g)| *g);
                    self.walk(known, *x, guard, path, out)?;
                    (self.event_guard, self.floor) = (outer_event, outer_floor);
                    if early_ok(&body, known, root, *x, (self.here, guard))? && !self.saved(known, *x)? {
                        out.push(Item::Keep { call: e, ops: ops.clone(), i, path });
                    }
                }
                if let Some(outer) = outer {
                    self.asked = outer;
                }
            }
        }
        Ok(())
    }

    /// What the stage does at a let of a block: the parts of its right side, then its names for the later items of the stage. The arguments of a part may not read the names of a let whose side is chosen later than the stage (C1), nor, of a
    /// computation of an event under a side of `param`, one that §11.5 lets the arguments alone make ("引数の一部としてだけ評価する"), which the evaluator has not. A let that only takes is not one of these (S-1641).
    fn block_let(
        &mut self,
        known: &Known,
        (pat, init): (PatId, ExprId),
        guard: Clock,
        path: Path,
        out: &mut Vec<Item>,
    ) -> Result<(), Fault> {
        let body = self.body;
        // §11.5: a let that the argument of a part does not read is made where it is written, under the sides around the call.
        let guard = if self.unread.contains(&init) { guard.max(self.floor) } else { guard };
        self.walk(known, init, guard, path, out)?;
        let stage = seen_of_in(&mut self.asked, &body, known, self.root, init)?.stage;
        if stage > self.here {
            return Ok(());
        }
        // A let of the stage of a delay that holds it in its first argument is made at the end of that stage, unless a part or a choice reads it (`early_let`).
        if let Some(delay) = self.save_of(init) {
            if stage >= stage_in(&mut self.asked, &body, known, self.root, delay)?
                && !early_let(&body, Some(known), (pat, init), |l| !self.later.contains(&l))?
            {
                self.later.extend(body.pat_locals(pat)?);
                return Ok(());
            }
        }
        let taken = body.names(init) || field_of(&body, init).is_some();
        let of_an_event = matches!(stage, Clock::Event(_)) && !taken && !has_state(&body, init);
        // §11.3: a let that only takes a name apart is that taking written where its names are read (S-1641), so it is as closed as what it takes from. Of a constant one the spec has no say yet: it is closed as a computation (S-1644).
        let from = taken_from(&body, init);
        if from.is_some_and(|l| self.indexes.contains(&l)) {
            self.indexes.extend(body.pat_locals(pat)?);
        }
        let varies = |l| self.indexes.contains(&l) || known.get(&l).is_some_and(|s| s.stage != Clock::Const);
        let closed = match from {
            Some(l) if self.closed.contains(&l) => true,
            Some(l) if varies(l) => false,
            _ => guard > self.here || (of_an_event && guard == Clock::Param),
        };
        if closed {
            self.closed.extend(body.pat_locals(pat)?);
        }
        if guard <= self.here || !closed {
            out.push(Item::Bind { pat, init, path });
        }
        Ok(())
    }

    /// What the stage does at a `match`: the object, then each arm's pattern, guard and body under the steps that choose them.
    fn match_arms(
        &mut self,
        known: &Known,
        (e, scrutinee, arms): (ExprId, &ExprId, &[MatchArm]),
        guard: Clock,
        path: Path,
        out: &mut Vec<Item>,
    ) -> Result<(), Fault> {
        let (body, root) = (self.body, self.root);
        self.walk(known, *scrutinee, guard, path, out)?;
        let sc = seen_of_in(&mut self.asked, &body, known, root, *scrutinee)?;
        let cc = cond_clock_in(&mut self.asked, &body, known, root, *scrutinee)?;
        let (mut acc, mut late, mut under) = (after(guard, cc), self.is_late(*scrutinee), Vec::new());
        // The clock of what chooses an arm, the sides around left out (`Node::cc`).
        let (mut own, object) = (cc, late);
        let (side, mut guards) = (fold((&body, known, root), &mut self.lets, &[], *scrutinee)?, Vec::new());
        for (n, arm) in arms.iter().enumerate() {
            let mut inner = known.clone();
            let binds = body.pat_locals(arm.pat)?;
            inner.extend(binds.iter().map(|l| (*l, sc)));
            let guarded = arm.guard.map(|g| fold((&body, &inner, root), &mut self.lets, &binds, g)).transpose()?;
            guards.push(guarded);
            let (mut at_body, mut decided) = (acc, path);
            if let Some(g) = arm.guard {
                decided = self.step(path, Way::Guard { m: e, n }, late, (own, acc));
                self.walk(&inner, g, acc, decided, &mut under)?;
                let gc = cond_clock_in(&mut self.asked, &body, &inner, root, g)?;
                (at_body, own) = (after(acc, gc), after(own, gc));
                if at_body > self.here && !self.runs_later_sides() {
                    break;
                }
                late |= self.is_late(g);
            }
            let p = self.step(path, Way::Arm { m: e, n }, late, (own, at_body));
            self.mark(p, Never::Arm { m: e, object: side.clone(), guards: guards.clone() });
            if at_body <= self.here && !late && !self.late(path) {
                under.push(Item::Decide { site: Site::Arm { m: e, n }, path: decided });
            }
            self.walk(&inner, arm.body, at_body, p, &mut under)?;
            acc = at_body;
        }
        let g = after(guard, cc);
        let used = (cc != Clock::Const || has_part(&under) || has_call(&under))
            && (has_call(&under) || !self.saved(known, e)?);
        if used && g <= self.here {
            if !object && !self.late(path) {
                out.push(Item::Decide { site: Site::Object(e), path });
                self.arms((e, known), sc.stage, path, out);
            }
            out.extend(under);
        } else if used && self.runs_later_sides() {
            out.extend(under);
        }
        Ok(())
    }
}

/// The first arguments with lets of the delays in `e`, each with its delay.
fn saves_with_lets(body: &Body, e: ExprId, out: &mut Vec<(ExprId, ExprId)>) {
    out.extend(saved_arg(body, e).filter(|x| holds_lets(body, *x)).map(|x| (x, e)));
    body.ast.work_exprs(e).into_iter().for_each(|x| saves_with_lets(body, x, out));
}

/// The indexes of the `par`s in `e`.
fn par_vars(body: &Body, e: ExprId, out: &mut Vec<LocalId>) -> Result<(), Fault> {
    if let ExprKind::Par { var, .. } = &body.ast.expr(e).kind {
        out.push(body.par_var(var.span)?);
    }
    body.ast.work_exprs(e).into_iter().try_for_each(|x| par_vars(body, x, out))
}

/// Is `e` itself a block with lets?
fn block_with_lets(body: &Body, e: ExprId) -> bool {
    matches!(&body.ast.expr(e).kind, ExprKind::Block(b) if !b.stmts.is_empty())
}

/// Is `e` a form that chooses what of it is evaluated?
fn conditional(body: &Body, e: ExprId) -> bool {
    let kind = &body.ast.expr(e).kind;
    matches!(kind, ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Binary { op: BinOp::And | BinOp::Or, .. })
}

/// Is there the work of a call in `items`, in a `par` body too?
fn has_call(items: &[Item]) -> bool {
    items.iter().any(|i| match i {
        Item::Work { .. } => true,
        Item::Par { body, .. } => has_call(body),
        _ => false,
    })
}

/// Is there a part in `items`, in a `par` body too?
fn has_part(items: &[Item]) -> bool {
    items.iter().any(|i| match i {
        Item::Part { .. } => true,
        Item::Par { body, .. } => has_part(body),
        _ => false,
    })
}
