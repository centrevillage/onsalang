//! The event stages of a flow (§11.11, W7-11 U2, the straight line): a source (an input of `at event`, the event output of a call) has a stage of its own, `Clock::Event`, that runs once for each event it gives, in
//! the middle of the stage that gave it. It is the same plan as a tick's (`flow::stage`, `hoist::run_plan`): the `let`s of the source's clock are made, a call that takes the source as an argument ticks the input
//! (`tick_receivers`, in the order of the declaration, each with the events it gives done first, S-1236), and the call that gave the event has done its work of the stage first (`fire_emitted`, S-1234). A name of an event
//! keeps its last value, `T.default()` before the first (`default_events`); what a delay saves reads the names of an event as they were where the read is written, a `^name` and a part with one excepted (`snapshot`, S-1240, S-1249).

use std::sync::atomic::{AtomicU64, Ordering};

use onsa_diag::Span;
use onsa_sema::def::FlowDef;
use onsa_sema::{LocalId, Target};
use onsa_syntax::ast::{ExprId, ExprKind};

use super::arm_reads::arm_rooted;
use super::expr::{Frame, Stop};
use super::flow::{Asked, Clock, Known, Seen, Step, clock_in, clock_of, enter, stage};
use super::hoist::{caret, field_of, source_clock};
use super::rate::{Bound, chain_of};
use super::scalar::{Fault, Fault::Internal};
use super::sema_view::{Body, Called, Stage, input_clock, output_stage};
use super::stage::{Kid, kept, kids, kids_in, made_at, stage_of};
use super::state::{NodeKey, Role};
use super::value::Value;

/// Is `e` a `^name` or a name alone, under parentheses and `at`s?
fn bare_name(body: &Body, e: ExprId) -> bool {
    match &body.ast.expr(e).kind {
        ExprKind::Feedback(_) => true,
        ExprKind::At { expr: x, .. } => bare_name(body, *x),
        _ => false,
    }
}

/// Does `e` read one of the locals `chosen`?
fn reads_any(body: &Body, e: ExprId, chosen: &[LocalId]) -> bool {
    matches!(body.target(e), Ok(Target::Local(l)) if body.names(e) && chosen.contains(l))
        || body.ast.sub_exprs(e).into_iter().any(|x| reads_any(body, x, chosen))
}

/// Does the end of the stage decide `x` (§11.3, S-1249): it holds a `^name` that counts, or reads a binding that one chooses (`chosen`, from [`chosen_bindings`])? The one judgment of "late": the plan (`Reg::is_late`), the snapshot
/// of a delay (`reads_of_events`) and `chosen_bindings` itself ask it here.
pub(super) fn reads_late(body: &Body, x: ExprId, chosen: &[LocalId]) -> bool {
    caret(body, x) || reads_any(body, x, chosen)
}

/// The bindings of the arms of the `match`es and `match~`es in `e` that a `^name` chooses (S-1249): the object or a guard of any arm has a `^name`, or reads a binding that one chooses (the outer match comes first).
pub(super) fn chosen_bindings(body: &Body, e: ExprId, chosen: &mut Vec<LocalId>) {
    if let ExprKind::Match { scrutinee, arms, .. } = &body.ast.expr(e).kind {
        // SPEC-GAP(S-1323): a plain `match` whose guard alone reads the `^name` (its object does not) chooses its bindings, as one whose object does and as a `match~` does (§11.2); the text does not say so of a plain `match`. The reading is (1) of the register.
        if reads_late(body, *scrutinee, chosen)
            || arms.iter().any(|a| a.guard.is_some_and(|g| reads_late(body, g, chosen)))
        {
            for a in arms {
                chosen.extend(body.pat_locals(a.pat).unwrap_or_default());
            }
        }
    }
    for x in body.ast.sub_exprs(e) {
        chosen_bindings(body, x, chosen);
    }
}

/// A read of an event a delay saved where it is written: the expression, the replicas of the `par`s the read is in below the delay (empty outside a `par`), and its value.
pub(super) type Snap = (ExprId, Vec<u32>, Value);

/// A number for each run of an event stage, whichever instance (a delay of an event keeps what it gave for the run it gave it in).
pub(super) fn next_serial() -> u64 {
    static SERIAL: AtomicU64 = AtomicU64::new(1);
    SERIAL.fetch_add(1, Ordering::Relaxed)
}

/// The clock of the events the call `e` gives: a source of its own for each call (the clocks of two calls are not compared, §11.11).
pub(super) fn call_src(e: ExprId) -> Clock {
    Clock::Event(0x8000_0000 | e.0)
}

/// The clock `e` is a part of that an event stage makes and keeps: of an event clock, under the guard (a field read of a name is free of it, S-1197), and kept (`stage::kept`). It is the one judgment of `default_parts`.
fn event_part(body: &Body, known: &Known, root: ExprId, (e, guard): (ExprId, Clock)) -> Result<Option<Clock>, Fault> {
    let clock = stage_of(body, known, root, e)?;
    let free = field_of(body, e).is_some_and(|n| match body.target(n) {
        Ok(Target::Local(l)) => !body.bound_within(*l, root) || arm_rooted(body, root, e, *l),
        _ => true,
    });
    let clock = made_at(body, e, (clock, if free { Clock::Const } else { guard }));
    Ok((matches!(clock, Clock::Event(_)) && kept(body, known, e)?).then_some(clock))
}

/// Does `e`, or what is in it, hold a part that `default_parts` gives a default?
fn holds_part(body: &Body, known: &Known, root: ExprId, (e, guard): (ExprId, Clock)) -> Result<bool, Fault> {
    if event_part(body, known, root, (e, guard))?.is_some() {
        return Ok(true);
    }
    for Kid { expr: x, known: k, guard: g, .. } in kids(body, known, root, e, guard)? {
        if holds_part(body, &k, root, (x, g))? {
            return Ok(true);
        }
    }
    Ok(false)
}

impl<'a> Frame<'a> {
    /// The output step gave `v`, an `Option` of the event: a `Some` is an event of this entry (the value of the output from now), `None` gives none.
    pub(super) fn emit(&mut self, v: &Value) {
        if let (Value::Enum { tag: 1, fields }, Some(run)) = (v, self.run.as_mut()) {
            run.emitted.extend(fields.first().cloned());
        }
    }

    /// The names of an event are `T.default()` until the first event (§11.11), at `init` and after a reset: the inputs, the `let`s of an event clock, and the output of a flow that has an event clock (not the event output of a call,
    /// which `start_events` gives its type).
    pub(super) fn default_events(&mut self, steps: &[Step], decl: &FlowDef, out: &mut Value) -> Result<(), Stop> {
        let (body, at) = (self.body, self.body.ast.expr(decl.body).span);
        let here = |fault| Stop { fault, at };
        for (n, i) in decl.inputs.iter().enumerate() {
            if matches!(input_clock(decl, n).map_err(here)?, Clock::Event(_)) {
                let local = body.input(&i.name).ok_or(here(Internal("an input with no local")))?;
                if let Some(d) = self.shape(body.view.ty(i.ty), at)?.default_value() {
                    self.locals.insert(local, d);
                }
            }
        }
        // The parts of an event clock that a stage of a faster clock reads are `T.default()` until their stage has made them.
        for st in steps.iter().filter(|s| !matches!(s.clock, Clock::Event(_))) {
            self.default_parts(&st.known, st.init, (st.init, Clock::Const), at)?;
        }
        // The parts in the call of a step that is a source of the clock itself (`prev~(^g)` in `g`'s own call) are made by its stage, and read before it as defaults.
        for st in steps.iter().filter(|s| source_clock(&body, s.init) == Some(s.clock)) {
            self.default_source_parts(&st.known, st.init, (st.init, st.clock), at)?;
        }
        for st in steps.iter().filter(|s| matches!(s.clock, Clock::Event(_)) && !s.emits) {
            let ty = body.ty(st.init).map_err(here)?;
            match (st.pat, self.shape(ty, at)?.default_value()) {
                (Some(pat), Some(d)) => self.destructure(pat, &d, ty)?,
                (None, Some(d)) => *out = d,
                _ => {}
            }
        }
        Ok(())
    }

    /// The largest parts of `e` (a step of a faster clock) that an event stage makes and keeps (`hoist::run_plan`) start at `T.default()`; a step of the event clock itself is run whole in its stage and has no part. A part under a condition
    /// of a later stage (`sample`) is not made by the event stage, as the plan goes (`guard` is the clock of the conditions on the way to it), but a field read of a name is, whatever the conditions say (S-1197, `hoist::free`).
    /// The body of a `par~` has a part for each replica (S-1140, `hoist::run_plan`), each starting at its default; one with no part is not walked.
    fn default_parts(
        &mut self,
        known: &Known,
        root: ExprId,
        (e, guard): (ExprId, Clock),
        at: Span,
    ) -> Result<(), Stop> {
        let (body, here) = (self.body, |fault| Stop { fault, at });
        if let Some(clock) = event_part(&body, known, root, (e, guard)).map_err(here)? {
            // A part that holds a `^name` is one read made whole at the end of the stage (S-1249): the parts in it are not parts of their own, and it is `T.default()` before its first stage like any other (§11.3).
            // A bare `^name` is no computed part (a name has a place of its own, and may be written where a `sample` condition chooses it, which no stage of the event reaches): it is read where it is written.
            if !bare_name(&body, e) {
                let ty = body.ty(e).map_err(here)?;
                // A type with no default (an `Option`) has none to start from: such a part is made where it is read.
                if let Some(d) = self.shape(ty, at).ok().and_then(|s| s.default_value()) {
                    let replicas = self.run.as_ref().map(|r| r.replicas.clone()).unwrap_or_default();
                    self.hoisted.entry(e).or_insert((clock, Default::default())).1.insert(replicas, d);
                }
            }
            return Ok(());
        }
        let kids = kids(&body, known, root, e, guard).map_err(here)?;
        let in_par = matches!(body.ast.expr(e).kind, ExprKind::Par { .. });
        if in_par && !holds_part(&body, known, root, (e, guard)).map_err(here)? {
            return Ok(());
        }
        let each =
            |f: &mut Self| kids.iter().try_for_each(|kid| f.default_parts(&kid.known, root, (kid.expr, kid.guard), at));
        match in_par {
            true => self.replicate(e, |_: &()| 0, each).map(drop),
            false => each(self),
        }
    }

    /// The parts of the clock `k` under the call `e`, the source of `k` (`hoist::source_parts` makes them), start at `T.default()`.
    fn default_source_parts(
        &mut self,
        known: &Known,
        root: ExprId,
        (e, k): (ExprId, Clock),
        at: Span,
    ) -> Result<(), Stop> {
        let (body, here) = (self.body, |fault| Stop { fault, at });
        for Kid { expr: x, known: kn, guard: g, .. } in kids(&body, known, root, e, Clock::Const).map_err(here)? {
            // The call of another source is a part of its own clock, and the parts in its arguments are of the clocks of theirs: those are walked on into.
            if event_part(&body, &kn, root, (x, g)).map_err(here)?.is_some() {
                self.default_parts(&kn, root, (x, g), at)?;
            }
            if source_clock(&body, x).is_some() || event_part(&body, &kn, root, (x, g)).map_err(here)?.is_none() {
                self.default_source_parts(&kn, root, (x, k), at)?;
            }
        }
        Ok(())
    }

    /// The instance of a flow that gives events, made by the call `call`: its output is `T.default()` of the type of the event until it gives one.
    pub(super) fn start_events(&mut self, key: &NodeKey, call: ExprId) -> Result<(), Stop> {
        let at = self.body.ast.expr(call).span;
        let here = |fault| Stop { fault, at };
        let def = self.run.as_ref().and_then(|r| r.state.children.get(key)).map(|c| c.def);
        let decl = self.body.view.flow(def.ok_or(here(Internal("an instance with no state")))?).map_err(here)?;
        if !matches!(output_stage(decl).map_err(here)?, Stage::Event(_)) {
            return Ok(());
        }
        let ty = self.body.ty(call).map_err(here)?;
        let d = self.shape(ty, at)?.default_value().ok_or(here(Internal("an event of a type with no default")))?;
        if let Some(c) = self.run.as_mut().and_then(|r| r.state.children.get_mut(key)) {
            c.out = d;
        }
        Ok(())
    }

    /// The call at `key` did its work and gave an event: the stage of its source runs now, before the rest of this stage (S-1234).
    pub(super) fn fire_emitted(&mut self, key: &NodeKey) -> Result<(), Stop> {
        let given =
            self.run.as_mut().and_then(|r| r.state.children.get_mut(key)).map(|c| std::mem::take(&mut c.emitted));
        // Each event of the entry (the events of the runs of a body under `.up~(N)` come in order) ticks after the work of the entry, with the value of that event as the output of the call.
        for v in given.unwrap_or_default() {
            if let Some(c) = self.run.as_mut().and_then(|r| r.state.children.get_mut(key)) {
                c.out = v;
            }
            self.fire(key, self.body.ast.expr(key.call).span)?;
        }
        Ok(())
    }

    /// The stage `src` of this instance, run in the middle of the stage it is in: its `let`s and the work of its calls, then what its delays saved is stored (only those it saved). The stage and the step it is in are put back after.
    fn fire(&mut self, key: &NodeKey, at: Span) -> Result<(), Stop> {
        let Clock::Event(k) = call_src(key.call) else { return Ok(()) };
        let run = self.run.as_mut().ok_or(Stop { fault: Internal("no run"), at })?;
        let Some(steps) = run.steps.clone() else {
            return Err(Stop { fault: Fault::Unavailable("an event stage outside an instance"), at });
        };
        let (was, gathered, step, from, serial) =
            (run.stage, std::mem::take(&mut run.gathered), run.step.take(), run.saves_len(), run.serial);
        run.stage = Stage::Event(k);
        run.serial = next_serial();
        // A maker in a replica of a `par~` runs the stage of that replica: the walk goes through the replicas the call is in, whichever it is called from (`Frame::replicate`).
        let inside = (std::mem::take(&mut run.replicas), std::mem::take(&mut run.scope));
        let pin = run.pin.replace((key.call, key.replicas.clone()));
        let decided = std::mem::take(&mut self.decided);
        let (mut out, mine) = (Value::Unit, Stage::Event(k));
        let ran = steps.last().is_some_and(|s| s.pat.is_none() && !s.emits && s.clock.runs_at(mine));
        let done = stage(self, &steps, &mut out, mine).and_then(|()| self.commit_from(at, from));
        self.decided = decided;
        if let Some(run) = self.run.as_mut() {
            (run.stage, run.gathered, run.step, run.serial) = (was, gathered, step, serial);
            (run.replicas, run.scope, run.pin) = (inside.0, inside.1, pin);
            if ran && done.is_ok() {
                run.set_out = Some(out);
            }
        }
        done
    }

    /// The `reset_if~`s of the chain `e` whose condition is an event of the source `here` (§11.10, S-1236): each condition is read in the order written, and each that holds puts back what it wraps, before the inputs of the call that
    /// tick in this stage (`tick_receivers`: the reset is first for an input of the same source, §11.10 "戻してから足す"). An instance goes back at once; a delay of another clock than the event goes back now, or after the store of the
    /// stage it is in when it has been read in it and is not stored yet (S-1250 (B), `Frame::reset_delay`). A delay of the clock of the event reads its condition where it is written (`delay_chain`).
    pub(super) fn reset_on_event(
        &mut self,
        e: ExprId,
        here: Clock,
        parts: Option<(&Known, ExprId)>,
    ) -> Result<(), Stop> {
        let (body, at) = (self.body, self.body.ast.expr(e).span);
        let stop = |fault| Stop { fault, at };
        let (Some(chain), Some((known, root))) = (chain_of(&body, e).map_err(stop)?, parts) else { return Ok(()) };
        let own = clock_of(&body, known, root, chain.head).map_err(stop)?;
        let delay = matches!(body.called(chain.head).map_err(stop)?, Called::Builtin(_));
        let mut due = Vec::new();
        for (i, b) in chain.bounds.iter().enumerate() {
            let Bound::ResetIf(c) = b else { continue };
            if clock_of(&body, known, root, *c).map_err(stop)? == here
                && !(delay && own == here)
                && self.truth(*c, at)?
            {
                due.push(i);
            }
        }
        for i in due {
            match delay {
                true => {
                    let key = self.key(chain.head, Role::Delay);
                    self.reset_delay(&key, at)?;
                    // The output each `when~` inside the reset holds goes back too (§11.10): a reset inside the `when~` leaves it.
                    if let Some(m) = self.run.as_mut().and_then(|r| r.state.mods.get_mut(&key)) {
                        m.put_back(i);
                    }
                }
                false => {
                    let key = self.key(chain.head, Role::Child);
                    self.gate(&key, i + 1, at)?.due = true;
                    self.put_back(&key, i + 1, at)?;
                }
            }
        }
        Ok(())
    }

    /// The call `e` (of `head`) in the stage of the event source `here`: each input of an event whose argument has that clock ticks, in the order of the declaration, with the events it gives done before the next input (S-1236).
    pub(super) fn tick_receivers(
        &mut self,
        e: ExprId,
        head: ExprId,
        here: Clock,
        parts: Option<(&Known, ExprId)>,
    ) -> Result<(), Stop> {
        let (body, at) = (self.body, self.body.ast.expr(e).span);
        let stop = |fault| Stop { fault, at };
        let (Called::Flow(def), Some((known, root))) = (body.called(head).map_err(stop)?, parts) else {
            return Ok(());
        };
        let (key, decl) = (self.key(head, Role::Child), body.view.flow(def).map_err(stop)?);
        let args = self.args_of_call(key.call, decl)?;
        for (n, i) in decl.inputs.iter().enumerate() {
            let event = matches!(input_clock(decl, n).map_err(stop)?, Clock::Event(_));
            if !event || clock_of(&body, known, root, args[n].expr).map_err(stop)? != here {
                continue;
            }
            let v = self.eval(args[n].expr)?;
            // A `reset_if~` of a tick that held before this stage (a slower tick, read before the `sample` stage) puts the part back before the input ticks, as it does before the work of its own stage (§11.10).
            let levels = self.levels_of(&key, at)?;
            if levels.len() > 1 {
                self.cut(&key, &levels, 0, 0, at)?;
            }
            let scope = self.run.as_ref().and_then(|r| r.state.children.get(&key)).map(|c| c.scope.clone());
            let scope = scope.ok_or(stop(Internal("an instance with no state")))?;
            self.with_bindings(&[], scope, |f| {
                f.in_child(&key, |f, inst, decl| enter(f, inst, decl, Stage::Event(n as u32), &[(i.name.as_str(), v)]))
            })?;
            self.fire_emitted(&key)?;
        }
        Ok(())
    }

    /// What the delay saved at `slot` reads of the names of an event, as they are where the delay is written (S-1240, §11.3, S-1249): every read but a `^name` and a part of an event clock that has one (that is made at the end of the stage), wherever it is written
    /// (a branch, a guard, the right side of `&&`, an arm, a part of a slower clock): the place of a read is where it is written, whatever the condition that chooses it reads. The first argument of a delay in it is the same: the place is the one of the outer.
    pub(super) fn snapshot(&mut self, slot: usize, expr: ExprId) -> Result<(), Stop> {
        let parts = self.event_reads(expr)?;
        if let Some(save) = self.run.as_mut().and_then(|r| r.save_mut(slot)) {
            save.snap_parts = parts;
        }
        Ok(())
    }

    /// The reads of the names of an event in `expr` and what they are now (S-1240): for a delay that saves `expr`, and for a part of a slower clock that reads a `^name` and is made at the end of its stage (S-1249: the `p` of `(p at (sample / 4)) * 2 + ^k`).
    /// The locals of the `par~`s and the arms the evaluation is in are in the run's scope, not in the clocks of the steps. The index of a `par~` is of `init` (§11.5); the binding of an arm of a `match~` has the clock its object and guards gave it, which the
    /// run does not keep, and is given `init` as well (not its clock when the object is an event's; no case reads the difference).
    pub(super) fn event_reads(&mut self, expr: ExprId) -> Result<Vec<Snap>, Stop> {
        let known = self.run.as_ref().and_then(|r| r.steps.clone()).and_then(|s| s.first().map(|s| s.known.clone()));
        let scope: Vec<LocalId> =
            self.run.as_ref().map(|r| r.scope.iter().map(|(l, _)| *l).collect()).unwrap_or_default();
        let Some(known) = known else { return Ok(Vec::new()) };
        if scope.is_empty() {
            return self.event_reads_in(&known, expr);
        }
        let mut known = (*known).clone();
        for l in scope {
            known.entry(l).or_insert(Seen::both(Clock::Init));
        }
        self.event_reads_in(&known, expr)
    }

    /// [`Self::event_reads`] with the clocks of the names `known` as the walk that reaches `expr` has them (the index of a `par` around it too).
    pub(super) fn event_reads_in(&mut self, known: &Known, expr: ExprId) -> Result<Vec<Snap>, Stop> {
        let (mut parts, mut chosen) = (Vec::new(), Vec::new());
        chosen_bindings(&self.body, expr, &mut chosen);
        let base = self.run.as_ref().map_or(0, |r| r.replicas.len());
        let at = self.body.ast.expr(expr).span;
        let mut asked = Asked::default();
        self.reads_of_events(&mut asked, known, (expr, &chosen, base), expr, &mut parts)
            .map_err(|fault| Stop { fault, at })?;
        Ok(parts)
    }

    /// `root` and the bindings of the arms that a `^name` chooses (S-1249); a part of an event clock that reads one is made at the end of the stage whole, as one that has a `^name` is. `base` is the number of the replicas of the `par~`s the delay is in:
    /// the replicas a read is in below them are its own (`Snap`).
    fn reads_of_events(
        &mut self,
        asked: &mut Asked,
        known: &Known,
        (root, chosen, base): (ExprId, &[LocalId], usize),
        e: ExprId,
        out: &mut Vec<Snap>,
    ) -> Result<(), Fault> {
        let body = self.body;
        // A part in a `par` has a clock only with the index of the `par` (`clock_of` stops at it), so the part a stage kept says it is of an event clock.
        let kept = self.hoisted.get(&e).filter(|k| matches!(k.0, Clock::Event(_) | Clock::Const));
        let event = matches!(clock_in(asked, &body, known, root, e), Ok(Clock::Event(_)))
            || kept.is_some_and(|k| matches!(k.0, Clock::Event(_)));
        if matches!(body.ast.expr(e).kind, ExprKind::Feedback(_)) || (event && reads_late(&body, e, chosen)) {
            return Ok(());
        }
        // A part of an event clock that a stage kept is read as it is where the delay is written too, and so is a read that the delay around this one saved where it is written (`Clock::Const`: no part of a stage, `commit_from`). A part
        // in a `par` has a value for each replica, all of them are read (S-1140).
        let replicas = self.run.as_ref().map(|r| r.replicas.clone()).unwrap_or_default();
        if let Some(k) = kept {
            let before = out.len();
            out.extend(
                k.1.iter().filter(|(r, _)| r.starts_with(&replicas)).map(|(r, v)| (e, r[base..].to_vec(), v.clone())),
            );
            if out.len() > before {
                return Ok(());
            }
        }
        if let (true, Ok(Target::Local(l))) = (body.names(e), body.target(e)) {
            // The binding of an arm inside `root` is made when the arm is evaluated (`prev~(match d { v => v + 1 })`): what `self.locals` holds of it is the one of the event before, not a name of an event read where the delay is written.
            let read = known.get(l).and_then(|s| s.read).filter(|_| !body.bound_within(*l, root));
            if let (Some(Clock::Event(_)), Some(v)) = (read, self.locals.get(l)) {
                out.push((e, replicas[base..].to_vec(), v.clone()));
            }
        }
        // The parts of `e` with the clocks of the names in scope in each (an arm binding has the clock of the object, §11.5): `p * v` in the arm of `match x { v … }` is of `sample`, whatever `v` is read for.
        let parts = kids_in(asked, &body, known, root, e, Clock::Const)?;
        // A read of a name in a `par` is looked up under the index of the replica that reads it (`Frame::eval`), so each replica is walked with its index (only a `par` that reads a name of an event: a `par` of a million replicas that reads `x` only is not).
        let reads = |x: ExprId, k: &Known| holds_event_read(&body, k, x);
        if matches!(body.ast.expr(e).kind, ExprKind::Par { .. }) && parts.iter().any(|kid| reads(kid.expr, &kid.known))
        {
            let at = body.ast.expr(e).span;
            let replica = |f: &mut Self| {
                parts.iter().try_for_each(|kid| {
                    f.reads_of_events(asked, &kid.known, (root, chosen, base), kid.expr, out)
                        .map_err(|fault| Stop { fault, at })
                })
            };
            return self.replicate(e, |_: &()| 0, replica).map(drop).map_err(|stop| stop.fault);
        }
        for Kid { expr: x, known: inner, .. } in parts {
            self.reads_of_events(asked, &inner, (root, chosen, base), x, out)?;
        }
        Ok(())
    }
}

/// Does `e` read a name of an event (a local that `known` gives an event clock)?
fn holds_event_read(body: &Body, known: &Known, e: ExprId) -> bool {
    let event = matches!(body.target(e), Ok(Target::Local(l)) if body.names(e)
        && matches!(known.get(l).and_then(|s| s.read), Some(Clock::Event(_))));
    event || body.ast.sub_exprs(e).into_iter().any(|x| holds_event_read(body, known, x))
}
