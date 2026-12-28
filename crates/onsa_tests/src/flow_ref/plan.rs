//! The plan of a stage (W8-06 Uc1a, §11.3): what a stage `here` does where it reaches a `let` or the output, as a list of items made once for a flow, with no values. A part that the stage makes (`Part`), the work a call has (`Work`,
//! S-1233), the operands kept before a call (`Keep`, `Forget`), the bodies of a `par` (`Par`), and the places that a condition or an object decides (`Decide`, `Arms`), in the order the stage meets them. Each item has its *path*: the steps of the
//! conditions and the bindings on the way to it from the top (`Way`, as a chain of [`Node`]s that shares what is common), and a step is *late* when the condition that chooses it reads a `^name` or a binding that a `^name` chooses, so what is under it is
//! made at the end of its stage (§11.3: "その位置を選ぶ条件に `^名前` を書いたもの"); the name's own stage is not looked at (R-586). Two invariants (`plan_tests`):
//! (I1) no `Work` is under a step of a right side, a guard or a later condition of a chain (E0806, E0811); a call in a branch of `if` or an arm of `match` does its work where the steps that choose it hold, at `init`, `param` and an event only
//! the steps that the stage reads (`Node::read_by`), the rest being no reason to stop the part's stage (§11.5);
//! (I2) a late part holds no call of an instance: what the end of the stage adds is the saves of delays, which follow the frame of the part (S-1244; a delay in the part that reads a chosen binding is late as a whole, the `prev~(v + d)` of an arm of a
//! `match~` on `^hd`, whose first argument reads `v`). `hoist::run_plan` runs it.
//!
//! The items are in the order of the evaluation of a stage (§3.5, S-1233), with the conditions that a stage decides placed as `Decide` where the stage evaluates them.
//! `hoist::free` and `arm_reads` (the field reads that are made at each tick whatever the conditions say) are no part of a plan: they stay as they are.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use onsa_sema::{LocalId, Target};
use onsa_syntax::ast::{BinOp, CallKind, ExprId, ExprKind, MatchArm, StmtKind};

use super::events::{chosen_bindings, reads_late};
use super::flow::{Asked, Clock, Known, Seen, clock_in};
use super::never::{Lets, Never, fold};
use super::rate::{Chain, args_of, chain_of};
use super::reread::stages_of;
use super::scalar::Fault;
use super::sema_view::{Body, Called, input_clock};
use super::stage::{
    Kid, Way, after, arm_clocks, cond_clock_in, early_ok, has_state, kept, kids_in, made_at, operands, seen_of_in,
    stage_in, tilde_chain, with_index,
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

/// What a condition decides, kept where the stage evaluates it (S-1157): the condition of an `if` or the left side of `&&` / `||`, the object of a `match`, the arm `n` of a `match` or `match~` (its pattern and guard), the condition `n` of an `if~`.
#[derive(Debug, Clone, Copy)]
pub(super) enum Site {
    Cond(ExprId),
    /// The object of the `match` or `match~` `m`.
    Object(ExprId),
    Arm {
        m: ExprId,
        n: usize,
    },
    Link {
        head: ExprId,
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
        ways: Vec::new(),
        shared: None,
        lets: Lets::new(),
    };
    // A part inside an arm of a `match~` starts on the steps that bind it (the plan of a source and of a gathered argument starts from there).
    let (known, path) = reg.enter(known, root, top, None)?;
    if source {
        reg.source(&known, top, path, &mut out)?;
    } else {
        reg.walk(&known, top, Clock::Const, path, &mut out)?;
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
}

impl Reg<'_> {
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

    /// The clocks and the steps at `top`, a part of `e`: the steps that bind the arm of a `match~` it is in (not a condition: nothing here is decided).
    fn enter(&mut self, known: &Known, e: ExprId, top: ExprId, path: Path) -> Result<(Known, Path), Fault> {
        let holds = |x: ExprId| {
            let (s, t) = (self.body.ast.expr(x).span, self.body.ast.expr(top).span);
            s.file == t.file && s.start <= t.start && t.end <= s.end
        };
        if e == top {
            return Ok((known.clone(), path));
        }
        let kids = kids_in(&mut self.asked, &self.body, known, self.root, e, Clock::Const)?;
        match kids.into_iter().find(|kid| holds(kid.expr)) {
            Some(kid) => {
                let path = self.bound(path, &kid);
                self.enter(&kid.known, kid.expr, top, path)
            }
            None => Ok((known.clone(), path)),
        }
    }

    /// The path of a child that a source and `enter` go to: no condition is decided, but the bindings of a `match~` arm are.
    fn bound(&mut self, path: Path, kid: &Kid) -> Path {
        match kid.way {
            Some(way @ Way::Binds { .. }) => self.step(path, way, false, (Clock::Const, Clock::Const)),
            _ => path,
        }
    }

    /// The parts of a call (an argument and the like) that the stage of its events makes where it meets the call, in the order of the kids.
    fn source(&mut self, known: &Known, e: ExprId, path: Path, out: &mut Vec<Item>) -> Result<(), Fault> {
        for kid in kids_in(&mut self.asked, &self.body, known, self.root, e, Clock::Const)? {
            let path = self.bound(path, &kid);
            if stage_in(&mut self.asked, &self.body, &kid.known, self.root, kid.expr)? == self.here {
                self.walk(&kid.known, kid.expr, kid.guard, path, out)?;
            } else {
                self.source(&kid.known, kid.expr, path, out)?;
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
            // A part of the constant clock inside a bigger expression is evaluated at compile time, once, where the conditions on the way to it (all constants, S-888 (c')) take it (§11.3): the `Init` stage is the one the evaluator has for it.
            if self.here == Clock::Init && e != self.root && kept(&self.body, known, e)? {
                let late = self.late(path) || self.is_late(e);
                out.push(Item::Part { e, path, late, known: self.rc(known) });
            }
            return Ok(());
        }
        let made = made_at(&self.body, e, (clock, guard));
        if made < self.here {
            if matches!(self.here, Clock::Event(_)) && has_state(&self.body, e) {
                self.source(known, e, path, out)?;
            }
            return self.visit(known, e, guard, path, out);
        }
        if made == self.here && kept(&self.body, known, e)? {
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

    /// The work of the calls in `e`, a part that a stage before made (they take no condition).
    fn visit(&mut self, known: &Known, e: ExprId, guard: Clock, path: Path, out: &mut Vec<Item>) -> Result<(), Fault> {
        if !has_state(&self.body, e) {
            return Ok(());
        }
        // The calls of a branch are under the steps that choose it here too.
        if matches!(self.body.ast.expr(e).kind, ExprKind::If { tilde: None, .. } | ExprKind::Match { tilde: None, .. })
        {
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
                if early_ok(&self.body, &kid.known, self.root, kid.expr, (self.here, kid.guard))? {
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

    /// Does `x`, walked under the guard `g`, hold a part of this stage? The question of `hoist::makes` that a constant condition is decided at a stage for (S-888 (c')).
    fn holds_part(&mut self, known: &Known, x: ExprId, g: Clock, path: Path) -> Result<bool, Fault> {
        let (mark, mut out) = (self.ways.len(), Vec::new());
        self.walk(known, x, g, path, &mut out)?;
        self.ways.truncate(mark);
        Ok(has_part(&out))
    }

    /// The branches `under` of a conditional form that `site` decides, after its condition (`cc`, the guard `g` counted in): none when a later stage decides it (`g > here`) or when a constant one has no part under it; else the `Decide` first, if this
    /// stage evaluates it (not a late one), and the branches.
    fn decide(
        &mut self,
        (site, path, late): (Site, Path, bool),
        (cc, g): (Clock, Clock),
        under: Vec<Item>,
        out: &mut Vec<Item>,
    ) {
        if (cc == Clock::Const && !has_part(&under) && !has_call(&under)) || (g > self.here && !self.runs_later_sides())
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

    /// An argument or a condition that the part reads early (`read`, of [`Self::read_guards`]) can read the binding of an arm of a `match~` around the call, whose object this stage did not decide where it met it (the `match~` is in
    /// a branch that a later stage chooses): the stage asks the arms up to that one here, so that the binding is made (§11.5: the arguments run whatever the branch chooses; the value of a binding is as of
    /// `let n = if g { k } else { 0 }`). From the inside out, for an object or a guard can read the binding of an arm further out.
    fn decide_bindings(
        &mut self,
        known: &Known,
        read: &[(ExprId, Clock)],
        path: Path,
        out: &mut Vec<Item>,
    ) -> Result<(), Fault> {
        let body = self.body;
        let mut wanted: Vec<ExprId> = read.iter().map(|(x, _)| *x).collect();
        let mut asks = Vec::new();
        for i in std::iter::successors(path, |i| self.ways[*i].up) {
            let Way::Binds { m, n } = self.ways[i].way else { continue };
            let ExprKind::Match { scrutinee, arms, .. } = &body.ast.expr(m).kind else { continue };
            let locals = body.pat_locals(arms[n].pat)?;
            let made = locals.iter().all(|l| known.get(l).is_some_and(|s| s.stage <= self.here));
            let chooses = std::iter::once(*scrutinee).chain(arms[..=n].iter().filter_map(|a| a.guard));
            if made && wanted.iter().any(|x| reads_any(&body, *x, &locals)) && !chooses.clone().any(|x| self.is_late(x))
            {
                wanted.extend(chooses);
                asks.push(Item::Decide { site: Site::Arm { m, n }, path: self.ways[i].up });
            }
        }
        out.extend(asks.into_iter().rev());
        Ok(())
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
            K::If { cond, then, else_, tilde: None } => {
                self.walk(known, *cond, guard, path, out)?;
                let cc = cond_clock_in(&mut self.asked, &body, known, root, *cond)?;
                let (g, late, mut under) = (after(guard, cc), self.is_late(*cond), Vec::new());
                let side = fold((&body, known, root), &mut self.lets, &[], *cond)?;
                for (x, want) in std::iter::once((*then, true)).chain(else_.map(|x| (x, false))) {
                    let p = self.step(path, Way::If { cond: *cond, want }, late, (cc, g));
                    self.mark(p, Never::If { cond: side.clone(), want });
                    self.walk(known, x, g, p, &mut under)?;
                }
                self.decide((Site::Cond(*cond), path, late), (cc, g), under, out);
            }
            K::If { tilde: Some(_), .. } => {
                // Each condition under those before it, to the first that a later stage decides or that is constant with nothing made under it; then every branch, under no condition.
                let (links, last) = tilde_chain(&body, e)?;
                let (mut g, mut late_before) = (guard, false);
                for (n, (c, _)) in links.iter().enumerate() {
                    let p = if n > 0 { self.step(path, Way::Link { head: e, n }, late_before, (g, g)) } else { path };
                    self.walk(known, *c, g, p, out)?;
                    let (cc, late) = (cond_clock_in(&mut self.asked, &body, known, root, *c)?, self.is_late(*c));
                    g = after(g, cc);
                    // Whether a later branch holds a part matters to a constant condition this stage reaches only (the walk of the later branches is for no other).
                    let (held, mut under) = (cc == Clock::Const && g <= self.here, false);
                    if held {
                        for (x, _) in &links[n + 1..] {
                            under = under || self.holds_part(known, *x, g, path)?;
                        }
                    }
                    if g > self.here || (held && !under) {
                        break;
                    }
                    if !late && !self.late(p) {
                        out.push(Item::Decide { site: Site::Link { head: e, n }, path: p });
                    }
                    late_before |= late;
                }
                for (_, then) in &links {
                    self.walk(known, *then, guard, path, out)?;
                }
                self.walk(known, last, guard, path, out)?;
            }
            K::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
                self.walk(known, *lhs, guard, path, out)?;
                let cc = cond_clock_in(&mut self.asked, &body, known, root, *lhs)?;
                let (g, late, mut under) = (after(guard, cc), self.is_late(*lhs), Vec::new());
                let p = self.step(path, Way::Short { lhs: *lhs, want: *op == BinOp::And }, late, (cc, g));
                self.walk(known, *rhs, g, p, &mut under)?;
                self.decide((Site::Cond(*lhs), path, late), (cc, g), under, out);
            }
            K::Match { scrutinee, arms, tilde: None } => {
                self.match_arms(known, (e, scrutinee, arms), guard, path, out)?
            }
            K::Match { scrutinee, arms, tilde: Some(_) } => {
                self.match_tilde_arms(known, (e, scrutinee, arms), guard, path, out)?
            }
            K::Par { var, body: inner, .. } => {
                let (inside, mut each) = (with_index(&body, known, var.span)?, Vec::new());
                self.walk(&inside, *inner, guard, path, &mut each)?;
                if !each.is_empty() {
                    out.push(Item::Par { par: e, path, body: each.into() });
                }
            }
            K::Block(b) => {
                for s in &b.stmts {
                    if let StmtKind::Let { init, .. } = &body.ast.stmt(*s).kind {
                        self.walk(known, *init, guard, path, out)?;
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
                self.decide_bindings(known, &guards, path, out)?;
                for (i, x) in ops.iter().enumerate() {
                    let outer_event = self.event_guard;
                    // S-1571 (c): what the part reads at an event is under all the sides around its call, the arguments of the calls inside it too (their guard of an event leaves out the sides it does not read); what a part reads at
                    // `init` or `param` is under the guard of that stage (§11.5), and the rest stays under what holds it. A chain of modifiers is a call of its head (`works`).
                    if self.works(e) {
                        if self.event_args.contains(x) {
                            self.event_guard = Some(after(guard, outer_event.unwrap_or(Clock::Const)));
                        } else if guards.iter().any(|(y, _)| y == x) {
                            self.event_guard = None;
                        }
                    }
                    let guard = guards.iter().find(|(y, _)| y == x).map_or(guard, |(_, g)| *g);
                    self.walk(known, *x, guard, path, out)?;
                    self.event_guard = outer_event;
                    if early_ok(&body, known, root, *x, (self.here, guard))? {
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

    /// What the stage does at a `match` (a `match~` is [`Self::match_tilde_arms`]): the object, then each arm's pattern, guard and body under the steps that choose them.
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
        let used = cc != Clock::Const || has_part(&under) || has_call(&under);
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

    /// What the stage does at a `match~`: the side that selects first, then every body under no condition.
    fn match_tilde_arms(
        &mut self,
        known: &Known,
        (e, scrutinee, arms): (ExprId, &ExprId, &[MatchArm]),
        guard: Clock,
        path: Path,
        out: &mut Vec<Item>,
    ) -> Result<(), Fault> {
        let (body, root) = (self.body, self.root);
        // The side that selects first, the object and then each pattern and guard while this stage decides them; then every body, under no condition, with the bindings of the clock of the object and the guards up to its arm (S-1131).
        self.walk(known, *scrutinee, guard, path, out)?;
        let sc = seen_of_in(&mut self.asked, &body, known, root, *scrutinee)?;
        let mut acc = after(guard, cond_clock_in(&mut self.asked, &body, known, root, *scrutinee)?);
        let mut bound = clock_in(&mut self.asked, &body, known, root, *scrutinee)?;
        let (mut late, mut bodies) = (self.is_late(*scrutinee), Vec::new());
        if acc <= self.here && !late && !self.late(path) {
            out.push(Item::Decide { site: Site::Object(e), path });
            self.arms((e, known), sc.stage, path, out);
        }
        for (n, arm) in arms.iter().enumerate() {
            let locals = body.pat_locals(arm.pat)?;
            let (deciding, mut decided) = (acc <= self.here, path);
            if let Some(g) = arm.guard {
                let mut seen = known.clone();
                seen.extend(locals.iter().map(|l| (*l, sc)));
                decided = self.step(path, Way::Guard { m: e, n }, late, (acc, acc));
                if deciding {
                    self.walk(&seen, g, acc, decided, out)?;
                }
                let gc = cond_clock_in(&mut self.asked, &body, &seen, root, g)?;
                (acc, bound) = (after(acc, gc), bound.max(gc));
                late |= self.is_late(g);
            }
            if deciding && acc <= self.here && !late && !self.late(path) {
                out.push(Item::Decide { site: Site::Arm { m: e, n }, path: decided });
            }
            let mut inner = known.clone();
            inner.extend(locals.iter().map(|l| (*l, Seen::both(bound))));
            bodies.push((n, inner, arm.body));
        }
        for (n, inner, x) in bodies {
            let p = self.step(path, Way::Binds { m: e, n }, false, (Clock::Const, Clock::Const));
            self.walk(&inner, x, guard, p, out)?;
        }
        Ok(())
    }
}

/// Does `x` read one of the names `locals`?
fn reads_any(body: &Body, x: ExprId, locals: &[LocalId]) -> bool {
    matches!(body.target(x), Ok(Target::Local(l)) if body.names(x) && locals.contains(l))
        || body.ast.sub_exprs(x).into_iter().any(|y| reads_any(body, y, locals))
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
