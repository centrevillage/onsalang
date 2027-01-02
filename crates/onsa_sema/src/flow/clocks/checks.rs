//! The checks of the flow rules at stage 2 of the walk (§11.3–§11.5): each
//! at its place in the walk, which goes on past an error and keeps the first
//! diagnostic in the order of the file (§18.1). Those that give a clock in
//! error decide it in every mode too (R-496). A clock in error is no error
//! of a check (§18.1): the comparisons of [`crate::clock`] pass it. The
//! checks on which the rule of the clock of their expression rests give it
//! in error when they fail: the E0813 of a delay, the E0805 and the E0815 of
//! a call of a function (§11.5), a thing with state where it may not be
//! (E0811, E0806); the
//! others leave it as the rules give it (the `k` of `e at k`, the output of
//! an instance, the clock of a delay by its first argument, a value whose
//! type holds a function type or is Affine, E0810). A value made with
//! `Alloc` to drop (E0805) is in error too ([`Walk::fault`]).

use onsa_syntax::ast::{Lit, OperandPlace};
use onsa_syntax::foreign::{self, RowId};

use super::*;
use crate::binding::{aggregate, unit_variant};
use crate::clock::{grounded, keeps_delay_state, promote, readable_at};
use crate::kind::{Kind, kind_in_body};
use crate::slot::{Form, Slot};

/// Whether `at` makes a value at the clock `c` one at the clock `k`: it is
/// not slower (§11.3). The one predicate of `e at k` ([`Walk::check_at`])
/// and of the candidate of E0813 that writes `first at sample`
/// ([`Walk::check_first`]), which so passes the check of its `at`.
fn promotable(c: Clock, k: Clock) -> bool {
    promote(c, k).is_ok()
}

/// The clock `c` of a value as a diagnostic writes it: `sample_tick()`
/// [`grounded`] (§11.4).
fn shown(c: Clock, at: Span) -> String {
    grounded(c).shown(at)
}

/// S-1049: both an explicit `Alloc` and a call whose result needs it to drop.
fn alloc_note(w: &Walk, e: ExprId, d: Diagnostic, call_args: Option<Clock>) -> Diagnostic {
    if constant_args(call_args)
        && (w.cx.pars.is_empty() || {
            let reads = super::super::reads::locals(w.body, w.ast, std::iter::once(e));
            !w.cx.pars.values().any(|(var, ..)| reads.contains(var))
        })
    {
        d.with_rule("this call reads only constants, so you can move it into a `const` initializer, which may use `Alloc` (§6.6)")
    } else {
        d
    }
}

/// The note of the E0815 of `sample_tick()` read at a `sample * N` of the
/// caller (S-1218): the two flows that write its time at the ticks of a
/// burst and copy it, of N = 2.
const SAMPLE_TICK_AT_BURSTS: &str = "here `sample_tick()` is the time at the `sample` of this body (§11.4); a conversion flow makes the time of each tick, as `flow mkt() -> U32 at (sample * 2) { [sample_tick() *% 2, sample_tick() *% 2 +% 1] }`, or copies a value to each, as `flow hold2(x: U32 at sample) -> U32 at (sample * 2) { [x, x] }`";

/// The tick `tick` as a title names it: `sample`, ``tick of `sample / 2` ``.
pub(super) fn per_tick(tick: Clock, at: Span) -> String {
    let shown = tick.shown(at);
    if tick == Clock::SAMPLE { shown } else { format!("tick of `{shown}`") }
}

/// What the rules of a flow body find wrong with the value of an
/// expression, by its type ([`Walk::fault`]).
#[derive(Debug, Clone, Copy)]
pub(super) enum Fault {
    /// A value made whose drop needs `Alloc` (E0805), and what makes it.
    Alloc(&'static str),
    /// A type that holds a function type (E0810).
    Fn,
    /// An Affine type (E0810, S-1048 (b)): a flow state and a type that
    /// holds one.
    Affine,
}

/// A thing with state ([`Walk::stateful_here`], §11.5): a built-in delay or
/// a `par` whose body holds one, or another (an instance of a flow, a chain
/// by its head, a `par` whose body holds state but no delay).
#[derive(Debug, Clone, Copy)]
pub(super) enum Thing {
    Delay,
    Part,
}

impl Thing {
    /// The thing a delay or an instance call of the kind `kind` is.
    pub(super) fn of(kind: &NodeKind) -> Thing {
        match kind {
            NodeKind::Delay(..) => Thing::Delay,
            NodeKind::Instance(_) => Thing::Part,
        }
    }
}

// The errors of a thing with state in a place that forbids it (§11.2, §11.5).
const BRANCH_DELAY: &str = "a built-in delay, or a `par` that holds one, cannot be in a branch of `if` / `match`, which runs on the samples that take it only (§11.5)";
const BRANCH_PAST: &str = "a flow instance or a `par` that holds state cannot be in a branch of an `if` / `match` that a `^name` chooses (§11.2)";
const CHOOSE: &str = "a flow instance, a delay or a `par` that holds state cannot be in a guard or a later condition of a chain, evaluated until one is taken only (§11.5)";
const RIGHT: &str = "a flow instance, a delay or a `par` that holds state cannot be on the right of `&&` / `||`, evaluated when the left does not decide only (§11.5)";
const WRAP_DELAY: &str = "write the delay in a flow and call that flow here: a call in a branch stops with it (§11.5)";
const WRAP_BULK: &str =
    "wrap the marked `let` and its delay in a flow and call it here to stop it with the branch (§11.5)";
const LOST_BINDING: &str = "a binding this expression reads would be out of scope. To keep it running, move it and the `let`s it reads outside this conditional expression (§11.5)";
const LOST_DELAY: &str = "moving this expression would take a `^name` out of the first argument of its delay. To keep it running, move it and the `let`s it reads outside this conditional expression but within that argument (§11.5)";
const LOST_BULK: &str = "moving this expression alone would take it out of the `let` marked `@mem(bulk)`. To keep it running, move it with the marked `let` and the `let`s it reads outside this conditional expression (§11.5)";
const TAKE_OUT: &str = "take the `if` / `match` into a `let` below what it reads past, and read that: `let t = match v { … }`, then `prev~(^t)` (§11.2)";

impl Walk<'_> {
    /// Whether the checks run: at `Check`.
    pub(super) fn checking(&self) -> bool {
        self.mode == Mode::Check
    }

    pub(super) fn src(&self, span: Span) -> String {
        span.text_in(self.text).to_string()
    }

    /// A diagnostic of the walk, kept if it is the first (§18.1).
    pub(super) fn report(&mut self, d: Diagnostic) {
        if d.code == Code::E0815
            && let Some(s) = self.stmt
        {
            self.bad_clocks.insert(s.root);
        }
        Diagnostic::keep_first(&mut self.diag, d, self.ast.bare());
    }

    fn err(&mut self, code: Code, span: Span, msg: String) {
        let found = self.src(span);
        self.report(Diagnostic::new(Stage::Flow, code, span, msg).with_found(found));
    }

    pub(super) fn ty_of(&self, e: ExprId) -> TyId {
        self.body.expr_types.get(&e).copied().unwrap_or(self.error)
    }

    /// §11.11: a default has its own clock, independent of the initializer.
    pub(super) fn check_default(&mut self, e: ExprId, limit: Clock) {
        let span = self.ast.expr(e).span;
        // This is not a statement to insert a lifted binding before.
        let outer = self.stmt.take();
        let c = grounded(self.expr(e).expect("clock at Check"));
        self.settle(e, c);
        if readable_at(c, limit).is_err() {
            let what = if limit == Clock::Const {
                "the `default` of an event input must be a constant"
            } else {
                "the `default` of a `let` must be at the clock `init` or a constant"
            };
            self.err(Code::E0815, span, format!("{what}, but this expression is at `{}` (§11.11)", shown(c, span)));
        }
        self.stmt = outer;
    }

    /// §11.3, §11.11: a `let` binds a Copy value. Only an event value has a default.
    pub(super) fn check_let(&mut self, p: &PendingLet, default: Option<Span>, c: Clock) {
        if let Some(mark) = default
            && !c.is_event()
            && c != Clock::Error
            // An invalid `at` still gives its clock. Keep the error on the right.
            && self.diag.as_ref().is_none_or(|d| !self.ast.expr(p.init).span.contains(d.span.start))
        {
            let msg = format!(
                "a `let` with `default` must bind an event value, but this value is at `{}` (§11.11)",
                shown(c, mark)
            );
            let mut d = Diagnostic::new(Stage::Flow, Code::E0810, mark, msg).with_found(self.src(mark));
            if matches!(c, Clock::Tick(_)) {
                d = d.with_rule("give the initial value to the delay, as in `prev~(^y, 0.5)`");
            } else {
                d = d.with_rule("write `default` on an event input or a `let` that binds an event value");
            }
            self.report(d);
        }
        if self.checking()
            && let Some(d) = crate::signal::not_copy_signal(self.a, self.ty_of(p.init), p.span)
        {
            let found = self.src(p.span);
            self.report(d.with_found(found));
        }
    }

    /// §11.3, S-1047 (d): the element of the result of the `par` at `e` is
    /// the value of a signal, Copy (E0810 at the `par`, as of a `let`).
    pub(super) fn check_par(&mut self, e: ExprId) {
        let span = self.ast.expr(e).span;
        if let Ty::Array(elem, _) = self.a.types.get(self.ty_of(e))
            && let Some(d) = crate::signal::not_copy_signal(self.a, *elem, span)
        {
            self.report(d.with_found(self.src(span)));
        }
    }

    /// §11.3, S-1047 (d), R-458: the value of the delay at `e` is the value
    /// of a signal, Copy in any place (E0810 at the delay, as of a `let`);
    /// whether it is reported.
    pub(super) fn check_delay_value(&mut self, e: ExprId) -> bool {
        let span = self.ast.expr(e).span;
        let Some(d) = crate::signal::not_copy_signal(self.a, self.ty_of(e), span) else { return false };
        self.report(d.with_found(self.src(span)));
        true
    }

    /// What the rules of a flow body on the type of the value of `e` find
    /// wrong with it, in this order: the same in every mode, reported at
    /// `Check` ([`Self::report_fault`]). A value made with `Alloc` to drop is
    /// in error then (§11.5 gives no rule of its clock): no outer check reads
    /// its clock; one whose type holds a function type or is Affine keeps the
    /// clock its rule gives, which rests on no type (S-1133).
    // S-1152: every visited expression whose type holds a function or is
    // Affine is an E0810 and the first by place is the one reported.
    pub(super) fn fault(&mut self, e: ExprId) -> Option<Fault> {
        let ty = self.ty_of(e);
        // S-1153, S-1048 (b): of one expression that is both, E0805 is the
        // one. Of the two E0810s, that of a function type, whose note walks
        // the type to it.
        if let Some(what) = self.made(e, ty) {
            return Some(Fault::Alloc(what));
        }
        if crate::signal::holds_fn(self.a, ty) {
            return Some(Fault::Fn);
        }
        (self.kind_drops(ty).0 == Some(Kind::Affine)).then_some(Fault::Affine)
    }

    /// The kind of `ty` in the body and whether its drop needs `Alloc`
    /// (§4.6, §12.2): the one reading of E0805 and of the E0810 of an Affine
    /// type ([`Self::fault`]).
    fn kind_drops(&mut self, ty: TyId) -> (Option<Kind>, bool) {
        let a = self.a;
        *self
            .kind_drops
            .entry(ty)
            .or_insert_with(|| (kind_in_body(a, ty, &[]), crate::drop_alloc::Frame::body(a, vec![]).drops(ty)))
    }

    /// What `e` is if it makes a value whose drop needs `Alloc` (§11.5,
    /// §12.2, S-1043 C2): a string with an interpolation, the result of a
    /// call of a function, or a literal whose own type is not Dup (an
    /// aggregate, a unit variant; a value in a literal that is Dup is made by
    /// an expression in it), in parentheses too (§3.1). A value that needs no
    /// drop (§5.4, S-1076) is none of these.
    fn made(&mut self, e: ExprId, ty: TyId) -> Option<&'static str> {
        let (ast, body) = (self.ast, self.body);
        // `literal`: a literal, whose own type is to be Dup.
        let (what, literal) = match &ast.expr(e).kind {
            ExprKind::Lit(Lit::Str(s)) if s.value().is_none() => ("a string with an interpolation", false),
            ExprKind::Call { .. }
                if matches!(body.targets.get(&e), Some(Target::Fn { .. } | Target::Method { .. })) =>
            {
                ("this call", false)
            }
            _ if aggregate(ast, body, e) || unit_variant(self.a, ast, body, e) => ("this literal", true),
            _ => return None,
        };
        let (kind, drops) = self.kind_drops(ty);
        (drops && !(crate::kind::dup(kind) && literal)).then_some(what)
    }

    /// The diagnostic of the fault `f` of `e`: E0805 of a value made with
    /// `Alloc` to drop, E0810 of a type that holds a function type (§11.3,
    /// S-372: part of it read too, S-1151) or is Affine (S-1048 (b)).
    /// None when the diagnostic kept starts before it, which [`Self::report`]
    /// would keep: the note of the path of an E0810 walks the type.
    pub(super) fn report_fault(&mut self, e: ExprId, f: Fault, call_args: Option<Clock>) {
        let span = self.ast.expr(e).span;
        if self.diag.as_ref().is_some_and(|d| Diagnostic::place_before(d.span, span, self.ast.bare())) {
            return;
        }
        let d = match f {
            Fault::Alloc(what) => {
                let msg = format!(
                    "{what} makes a value whose drop needs `Alloc`, which a flow body cannot use (§11.5, §12.2)"
                );
                let d = Diagnostic::new(Stage::Flow, Code::E0805, span, msg)
                    .with_rule("a flow uses no heap: make the value in an `rt fn` that returns a value that is Copy");
                alloc_note(self, e, d, call_args)
            }
            Fault::Fn => {
                let what = "the type of an expression of a flow body";
                crate::signal::fn_type_error(self.a, self.ty_of(e), span, what).with_rule(
                    "move this expression into an `rt fn` or a `const` that gives the flow what it reads (`const GAIN: F32 = P.gain`)",
                )
            }
            Fault::Affine => {
                let msg = format!(
                    "the type of an expression of a flow body is not Affine; `{}` is Affine (§11.3)",
                    self.a.display_type(self.ty_of(e))
                );
                Diagnostic::new(Stage::Flow, Code::E0810, span, msg).with_rule(
                    "a flow makes no Affine value (a flow state, a value that holds one): use it in an `fn` or an `rt fn` that returns a value that is Copy",
                )
            }
        };
        let found = self.src(span);
        self.report(d.with_found(found));
    }

    /// `inner at k` at `e` (§11.3), `c` the clock of `inner`: no slower
    /// (E0815). A computed `inner` made faster is hoisted (S-152).
    pub(super) fn check_at(&mut self, e: ExprId, c: Option<Clock>, k: Clock) {
        let Some(c) = c.filter(|_| self.checking()) else { return };
        let span = self.ast.expr(e).span;
        if !promotable(c, k) {
            let (shown, to) = (shown(c, span), k.shown(span));
            let msg = format!(
                "this expression is at the clock `{shown}`, faster than `{to}`; `at` cannot make a value slower (§11.3)"
            );
            self.err(Code::E0815, span, msg);
        }
    }

    /// The E0815 at `e` of two operands whose clocks do not meet (§11.3,
    /// M-7), with a note at the expression of each. `looped`: they enter one
    /// loop of `let`s, which has one clock, and `e` is the initializer of the
    /// `let` that the second enters.
    // S-1198: the E0815 of a loop of `let`s is one, at the initializer of
    // the `let` that the second operand enters.
    // S-1083: `sample * N` of the caller with another operand is this E0815.
    pub(super) fn report_clash(&mut self, e: ExprId, ops: Clashed, looped: bool) {
        let span = self.ast.expr(e).span;
        let [a, b] = ops.map(|(_, c)| shown(c, span));
        let events = ops.iter().all(|(_, c)| matches!(c, Clock::Event(_)));
        let what = if looped { "operands that enter a loop of `let`s, which has one clock," } else { "operands" };
        let msg = match ops.iter().find(|(_, c)| c.burst()) {
            Some((_, c)) => format!(
                "a value at `{}` takes no operation at the call side for now; a conversion flow takes it (§11.9)",
                c.shown(span)
            ),
            None if events => {
                format!(
                    "the {what} are at the clocks of two events, which have no order and do not meet (§11.3, §11.11)"
                )
            }
            None => format!("the {what} are at the clocks `{a}` and `{b}`, which do not meet (§11.3, §11.9)"),
        };
        let mut d = Diagnostic::new(Stage::Flow, Code::E0815, span, msg).with_found(self.src(span));
        for (x, c) in ops.iter().filter_map(|&(x, c)| Some((x?, c))) {
            let at = self.event_name(c).unwrap_or_else(|| format!("`{}`", shown(c, span)));
            d = d.with_note(self.ast.expr(x).span, format!("this operand is at {at}"));
        }
        if events {
            let rule = "write `at` on each event value, which reads its last value at that clock (`(a at sample) + b`, §11.11); `at` around the expression does not help";
            return self.report(d.with_rule(rule));
        }
        let rule = "a slower value is read at a faster clock with `at` (`a at sample`), and a value at `sample * N` meets no other for now (§11.3, §11.9)";
        self.report(d.with_rule(rule));
    }

    /// The event clock `c` as a note names it, by its source: none of another
    /// clock.
    pub(super) fn event_name(&self, c: Clock) -> Option<String> {
        let Clock::Event(src) = c else { return None };
        Some(match src.place(self.cx.inputs.len()) {
            Err(i) => {
                let l = self.cx.inputs.get(i)?;
                format!("the event clock of `{}`", self.body.locals[l.0 as usize].name)
            }
            Ok(i) => match self.cx.calls.get(i)?.kind {
                NodeKind::Instance(g) => {
                    format!("the event clock of the output of this call of `{}`", self.a.def(g).name)
                }
                NodeKind::Delay(..) => return None,
            },
        })
    }

    /// The E0815 of the `par` at `e` whose body gives out the event of the
    /// call at `call` in it (§11.5, S-1096).
    pub(super) fn report_par_event(&mut self, e: ExprId, call: Span) {
        let span = self.ast.expr(e).span;
        let msg = "the event of a call in the body of a `par` is at a clock of its own in each replica, which have no order, so it is no value of the `par` (§11.5, §11.11)";
        let d = Diagnostic::new(Stage::Flow, Code::E0815, span, msg).with_found(self.src(span));
        let d = d.with_note(call, "this call gives out the event");
        self.report(d.with_rule(
            "give the event to an event input in the body, or write `at sample` on it in the body; `at` outside the `par` does not help (§11.5)",
        ));
    }

    /// The clock the event input `input` of `g` reads its argument `x`, at
    /// the clock `c`, at: the clock of an event value itself (§11.11). Of
    /// another value E0815 at `x`, and in error.
    pub(super) fn bound_event(
        &mut self,
        x: ExprId,
        c: Clock,
        input: &FlowInput,
        g: DefId,
        raised: Option<Raised>,
    ) -> Clock {
        if matches!(c, Clock::Event(_) | Clock::Error) {
            return c;
        }
        let span = self.ast.expr(x).span;
        let msg = format!(
            "this argument is at the clock `{}` but the input `{}` of `{}` is at `{}`, which takes an event value (§11.11)",
            shown(c, span),
            input.name,
            self.a.def(g).name,
            crate::clock::EVENT
        );
        let d = Diagnostic::new(Stage::Flow, Code::E0815, span, msg).with_found(self.src(span));
        let d = self.arm_note(d, raised);
        self.report(d.with_rule(
            "an event value is an event input of the flow, the event output of a call, or an expression of one of them with values at `param`, `init` or of constants",
        ));
        Clock::Error
    }

    /// The note of an argument of a part in an arm that reads a binding of
    /// it at the faster clock `raised` ([`Walk::fast_read`], §11.5): at the
    /// selecting expression of that clock.
    fn arm_note(&self, d: Diagnostic, raised: Option<Raised>) -> Diagnostic {
        let Some((x, c, l)) = raised else { return d };
        let span = self.ast.expr(x).span;
        let name = &self.body.locals[l.0 as usize].name;
        d.with_note(
            span,
            format!(
                "this chooses the arm at `{}`, so a flow call in it reads `{name}` at that clock, the fastest of what chooses the arm (§11.5)",
                shown(c, span)
            ),
        )
    }

    /// Whether the thing with state `thing` at `e`, of the kind `kind`
    /// (§11.6), in the frame `frame` (§11.9; none of a delay), may be here
    /// (§11.5), in every mode (R-496): a built-in delay in no place that is not
    /// evaluated on every sample, another thing in a branch of `if` / `match`
    /// that no `^name` chooses only (§11.2). At `Check`, a part in a branch
    /// is recorded by [`Walk::branch_site`]. Else,
    /// at `Check`, the error of the innermost place that forbids it, at `e`
    /// (S-392): the E0806 of the right of `&&` / `||`, the E0811 of a guard or
    /// a later condition of a chain or of a branch, a delay in a branch by the
    /// rule of delays whatever chooses it, with the candidate that lifts it
    /// into a `let` (§11.5).
    // S-1173: the E0806 at the flow check stage.
    // S-392: the main place of the E0811 / E0806 is the whole thing with
    // state, `lp~(x)`.
    // S-1189: the thing in error has the error clock (its callers give
    // `Clock::Error` on false), so an `at` around it reports nothing.
    pub(super) fn stateful_here(&mut self, e: ExprId, thing: Thing, kind: &str, frame: Option<ClockFrame>) -> bool {
        let delay = matches!(thing, Thing::Delay);
        let forbids = |outside_branches: bool, lifting: bool| {
            move |s: &&Site| match **s {
                Site::Branch { past, sel, .. } => past || outside_branches || (lifting && sel.slow()),
                Site::Choose(_) | Site::Right(_) => true,
            }
        };
        let (span, bare) = (self.ast.expr(e).span, self.ast.bare());
        let Some(&site) = self.sites.iter().rev().find(forbids(delay, false)) else {
            if self.checking() && !self.sites.is_empty() {
                self.branch_site(e);
            }
            return true;
        };
        if !self.checking() || self.diag.as_ref().is_some_and(|d| Diagnostic::place_before(d.span, span, bare)) {
            return false;
        }
        let (code, msg) = match site {
            Site::Branch { .. } if delay => (Code::E0811, BRANCH_DELAY),
            Site::Branch { .. } => (Code::E0811, BRANCH_PAST),
            Site::Choose(_) => (Code::E0811, CHOOSE),
            Site::Right(_) => (Code::E0806, RIGHT),
        };
        let mut d = Diagnostic::new(Stage::Flow, code, span, msg).with_found(self.src(span));
        // Diagnose the innermost violation, but move past the outermost.
        let outside_branches = delay || self.holds_delay(e) || !self.plain(e);
        let outside = match *self.sites.iter().find(forbids(outside_branches, true)).unwrap_or(&site) {
            Site::Branch { body, .. } | Site::Choose(body) | Site::Right(body) => body,
        };
        let lift = self.stmt.map(|stmt| self.lift(stmt, e, outside, kind, frame)).transpose();
        // SPEC-GAP(S-1648): a slow choice forbids the wrapper (E0815).
        // So does a slow input. The delay is not walked on error, but
        // a local's clock can already be known.
        let slow_input = delay
            && self.calls.get(&e).is_some_and(|&i| {
                let first = self.cx.calls[i].delay_parts().0;
                let Some(Target::Local(id)) = self.body.targets.get(&first) else { return false };
                matches!(self.out.locals.get(id), Some(Clock::Tick(k)) if k.slower_than_body())
            });
        let slow_choice = self.sites.iter().any(|s| matches!(s, Site::Branch { sel, .. } if sel.slow()));
        let rule = match (self.sites.iter().rev().find(forbids(false, false)), &lift) {
            (None, _) if slow_choice || slow_input => None,
            (None, Err(lift::Blocked::Bulk)) => Some(WRAP_BULK),
            (None, _) => Some(WRAP_DELAY),
            (Some(Site::Branch { .. }), _) => Some(TAKE_OUT),
            _ => None,
        };
        if let Some(rule) = rule {
            d = d.with_rule(rule);
        }
        match lift {
            Ok(Some(fix)) => {
                d.message.push_str(". Move it to a `let` in the innermost block where it is allowed");
                d.fixes.push(fix);
            }
            Err(lift::Blocked::Binding) => d = d.with_rule(LOST_BINDING),
            Err(lift::Blocked::Feedback) => d = d.with_rule(LOST_DELAY),
            Err(lift::Blocked::Bulk) => d = d.with_rule(LOST_BULK),
            Ok(None) => {}
        }
        self.report(d);
        false
    }

    /// A lift can stay in a branch only for plain instances throughout
    /// the moved expression. Events, rate changes and resets can depend
    /// on the enclosing computation (§11.5, §11.9–§11.11).
    fn plain(&self, e: ExprId) -> bool {
        let mut todo = vec![e];
        while let Some(x) = todo.pop() {
            if let Some(&i) = self.calls.get(&x)
                && let NodeKind::Instance(g) = self.cx.calls[i].kind
            {
                let Some(f) = self.a.def(g).as_flow() else { return false };
                if self.slow_port(x, g).is_some()
                    || f.first_port(|c| !matches!(c, Clock::Const | Clock::Init | Clock::Param | Clock::SAMPLE))
                        .is_some()
                    || self.cx.chains.get(&x).is_some_and(|chain| {
                        chain.mods.iter().any(|m| m.plan.modifier != crate::flow_names::Modifier::When)
                    })
                {
                    return false;
                }
            }
            todo.extend(self.ast.work_exprs(x));
        }
        true
    }

    /// Whether the body `e` of a `par` holds a built-in delay, by the calls
    /// the check of the types recorded (`check_let` too). Linear in `e`.
    pub(super) fn holds_delay(&self, e: ExprId) -> bool {
        let mut todo = vec![e];
        while let Some(x) = todo.pop() {
            if self.calls.get(&x).is_some_and(|&i| matches!(self.cx.calls[i].kind, NodeKind::Delay(..))) {
                return true;
            }
            todo.extend(self.ast.work_exprs(x));
        }
        false
    }

    /// The signature of the function `def` has an error type: a call of it
    /// is in error, with no diagnostic (§18.1, R-499), in every stage.
    pub(super) fn signature_failed(&self, def: DefId) -> bool {
        let types = &self.a.types;
        self.a
            .def(def)
            .as_fn()
            .is_some_and(|f| types.has_error(f.ret) || f.params.iter().any(|p| types.has_error(p.ty)))
    }

    /// Whether a call at `e` of the function `def`, `ops` the clocks of its
    /// receiver (`receiver`) and arguments and `r` their join, has a clock
    /// (§11.5), in every mode (R-496): no effects (E0805), and a function
    /// that is not `rt` takes values at `init` or constants only (E0815,
    /// S-147), which `ops` that read a ⊥ (`partial`, [`Walk::bottoms`]) do
    /// not decide. At `Check`, those reported, the first `inout self` call held
    /// (E0713, §5.2), and a non-`rt` call with a nonconstant argument recorded for the
    /// marking. With E0805 or that E0815 the rule of its clock fails, and the
    /// call is in error (§18.1).
    pub(super) fn check_fn_call(
        &mut self,
        e: ExprId,
        def: DefId,
        receiver: bool,
        ops: (&[Op], bool),
        r: Option<Clock>,
    ) -> bool {
        let (Some(f), (ops, partial)) = (self.a.def(def).as_fn(), ops) else { return true };
        let (check, span) = (self.checking(), self.ast.expr(e).span);
        let name = &self.a.def(def).name;
        if check && f.takes_inout_self() {
            let msg = format!("`{name}` takes `inout self`, and a flow body cannot call it (§5.2, §11.2)");
            let d = Diagnostic::new(Stage::Flow, Code::E0713, span, msg).with_found(self.src(span));
            Diagnostic::keep_first(&mut self.inout_call, d, self.ast.bare());
        }
        if !f.effects.effects().is_empty() {
            if check {
                let msg = format!("`{name}` has effects; a flow calls effect-free functions only (§11.5)");
                let mut d = Diagnostic::new(Stage::Flow, Code::E0805, span, msg).with_found(self.src(span));
                if f.effects.effects().len() == 1 && self.a.uses_alloc(&f.effects) {
                    d = alloc_note(self, e, d, r);
                }
                self.report(d);
            }
            return false;
        }
        if f.rt || r == Some(Clock::Error) || partial {
            return true;
        }
        let fast = |o: &Op| readable_at(o.1.unwrap_or(Clock::Const), Clock::Init).is_err();
        let Some(k) = ops.iter().position(fast) else {
            if check && (self.returning.is_some() || ops.iter().any(|o| o.1.is_some_and(|c| c != Clock::Const))) {
                self.non_rt.insert(e);
            }
            return true;
        };
        if !check {
            return false;
        }
        let place = match k.checked_sub(usize::from(receiver)) {
            None => "its receiver".to_string(),
            Some(k) => format!("its argument {}", k + 1),
        };
        let shown = shown(ops[k].1.unwrap_or(Clock::Const), span);
        let msg = format!(
            "`{name}` is not `rt` and takes values at the clock `init` or constants only, but {place} is at `{shown}`; mark it `rt` or pass values at `init` (§11.5)"
        );
        self.err(Code::E0815, span, msg);
        false
    }

    /// The argument `x` at the clock `c` of an instance of `g`, read at
    /// `at`, the clock of its input `input` (§11.3, E0815): to a `sample *
    /// N` of the caller, a value comes through a conversion flow (§11.9),
    /// and `sample_tick()`, which is there of the `sample` of the body
    /// however the argument holds it (§11.4, S-1218), with a note of the
    /// flows that make its time or its copies.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_arg(
        &mut self,
        e: ExprId,
        x: ExprId,
        c: Clock,
        at: Clock,
        input: &FlowInput,
        g: DefId,
        raised: Option<Raised>,
    ) {
        let time = c == Clock::Ambient && at.burst();
        if !self.checking() || (readable_at(c, at).is_ok() && !time) {
            return;
        }
        let span = self.ast.expr(x).span;
        let (shown, to, name) = (shown(c, span), at.shown(span), &self.a.def(g).name);
        let how = match (promotable(c, at), at.burst()) {
            _ if matches!(c, Clock::Event(_)) && !at.burst() => {
                "an event is read at `sample` and `(sample / N)`, never slower (§11.11)".into()
            }
            (true, _) => format!("read it at `{to}` with `at` (§11.3)"),
            (false, true) => format!("a value at `{to}` comes from a conversion flow or a `.up~` (§11.3, §11.9)"),
            (false, false) => "a value is never made slower (§11.3)".into(),
        };
        let msg = format!(
            "this argument is at the clock `{shown}` but the input `{}` of `{name}` is at `{to}`; {how}",
            input.name
        );
        let d = Diagnostic::new(Stage::Flow, Code::E0815, span, msg).with_found(self.src(span));
        let d = self.to_sample_input(c, input, g).into_iter().fold(d, Diagnostic::with_fix);
        let d = self.arm_note(d, raised);
        let mut d = if time { d.with_note(span, SAMPLE_TICK_AT_BURSTS) } else { d };
        // §11.9: the instance runs at the combined rate. A derived input has its own ratio on top.
        if at != input.caller_clock()
            && let Some(chain) = self.cx.chains.get(&e)
        {
            let mut rates = chain.mods.iter().filter(|m| m.plan.ratio.is_some());
            if let Some(first) = rates.next() {
                let last = rates.next_back().unwrap_or(first);
                let place = self.modifier_span(first).to(self.modifier_span(last));
                let mods = super::super::plan::shown(chain.mods.iter().map(|m| &m.plan));
                let tick = self.frame.tick().shown(place);
                d = d.with_note(place, format!("`{mods}` runs `{name}` at `{tick}` (§11.9)"));
            }
        }
        self.report(d);
    }

    // From the dot at the name through the closing parenthesis of the argument.
    fn modifier_span(&self, m: &ChainModifier) -> Span {
        let dot = m.plan.name.start.saturating_sub(1).max(self.ast.expr(m.receiver).span.end);
        Span { start: dot, ..self.ast.token(m.call) }
    }

    /// The E0816 of the part `g` run at `e` heads, gathered and dealt at a
    /// boundary of its chain (§11.9, S-578, S-1186, S-1207, S-1214,
    /// [`super::super::plan::bounds::bounds`]): of an input a boundary
    /// gathers, whose first tick gathers it before any sample, at its
    /// argument in `args`, and of an output a boundary deals before its
    /// first tick, or a `.when~` holds before it first runs (§11.10), at the
    /// whole chain (S-1203 (1)), of a value type that does not satisfy
    /// `Default` ([`crate::signal::no_default_signal`]). Its type is the same
    /// at every boundary and guard: one of each input and one of the output.
    // S-1203: the places of the chain, the whole of it.
    pub(super) fn check_gather_deal(&mut self, e: ExprId, g: DefId, args: &[ExprId]) {
        let (a, name) = (self.a, &self.a.def(g).name);
        // Of a flow with a port in error, none (§18.1).
        let Some(f) = a.def(g).as_flow().filter(|f| !f.ports_in_error) else { return };
        let Some(chain) = self.cx.chains.get(&e) else { return };
        let ports = super::super::plan::bounds::Ports::of(f);
        let (bounds, guards, _) = super::super::plan::bounds::bounds(chain.mods.iter().map(|m| &m.plan), ports);
        let gathered = |i: usize| bounds.iter().any(|b| b.gathers.iter().any(|g| g.0 == Port::Input(i as u32)));
        let mut found = Vec::new();
        for (_, (&x, input)) in args.iter().zip(&f.inputs).enumerate().filter(|&(i, _)| gathered(i)) {
            let what = format!("the part of the input `{}` of `{name}` gathered before the first samples", input.name);
            found.extend(crate::signal::no_default_signal(a, input.ty, self.ast.expr(x).span, &what, "§11.9"));
        }
        let at = chain.mods.last().map_or(e, |m| m.call);
        let what = format!("the array `{name}` deals before its first tick");
        if bounds.iter().any(|b| b.deals) {
            found.extend(crate::signal::no_default_signal(a, f.out, self.ast.expr(at).span, &what, "§11.9"));
        } else if !guards.is_empty() {
            // One error with the dealt array (S-1214 (1)).
            found.extend(self.held_default(e, name));
        }
        for d in found {
            let at = self.src(d.span);
            self.report(d.with_found(at));
        }
    }

    /// The E0816 of the output of `name` at `e` a `.when~` of its chain
    /// holds, of a part that has not run (§11.10, S-558: `T.default()`, an
    /// `init` of a delay too), at the whole chain (S-1203 (1)), of a type
    /// that does not satisfy `Default`; none of a chain with no `.when~`.
    // S-1203: the place of the chain, the whole of it.
    pub(super) fn held_default(&self, e: ExprId, name: &str) -> Option<Diagnostic> {
        let chain = self.cx.chains.get(&e)?;
        chain.mods.iter().find(|m| m.plan.modifier == crate::flow_names::Modifier::When)?;
        let at = self.ast.expr(chain.mods.last()?.call).span;
        let what = format!("the output of `{name}` a `.when~` holds before it first runs");
        let d = crate::signal::no_default_signal(self.a, self.ty_of(e), at, &what, "§11.10")?;
        Some(d.with_found(self.src(at)))
    }

    /// The output `out` at the clock `c`, read at `at`, the clock the body
    /// writes the output at (§11.3, §11.9, S-1098 (b): a slower tick is read
    /// with `at`, a value is never made slower, E0815).
    pub(super) fn check_out(&mut self, out: ExprId, c: Clock, at: Clock) {
        if readable_at(c, at).is_ok() {
            return;
        }
        let span = self.ast.expr(out).span;
        let (shown, to) = (shown(c, span), at.shown(span));
        let how = if promotable(c, at) {
            format!("read it at `{to}` with `at`")
        } else {
            "a value is never made slower".into()
        };
        let msg = format!("the output is at the clock `{shown}` but the flow outputs at `{to}`; {how} (§11.3)");
        self.err(Code::E0815, span, msg);
    }

    /// The argument `d` of a `vdelay~`, at the clock `c`, read at `at`, the
    /// clock of the delay: its first argument's, or a tickless clock (§11.4;
    /// a tick of another ratio is read with `at`, §11.3, E0815).
    pub(super) fn check_d(&mut self, d: ExprId, c: Clock, at: Clock) {
        if !self.checking() || readable_at(c, at).is_ok() {
            return;
        }
        let span = self.ast.expr(d).span;
        let (shown, to) = (shown(c, span), at.shown(span));
        let how = match at {
            Clock::Event(_) => {
                "a delay of an event reads values of that event, of `param` and of `init`, and constants (§11.4, §11.11)".into()
            }
            _ => format!("read it at `{to}` with `at` (§11.3, §11.4)"),
        };
        let msg = format!("the `d` of `vdelay~` is at the clock `{shown}` but the delay is at `{to}`; {how}");
        self.err(Code::E0815, span, msg);
    }

    /// The clock of the first argument of a delay, `c`, when it holds no
    /// state of the delay (§11.4, E0813): in every mode (R-496), but of one
    /// that reads a ⊥ (`partial`, [`Walk::bottoms`]), whose clock is not
    /// known until its loop is solved ([`delay_out`]).
    pub(super) fn first_fails(c: Option<Clock>, partial: bool) -> Option<Clock> {
        c.filter(|&c| !keeps_delay_state(c) && !partial)
    }

    /// The E0813 of the first argument `first` of a delay, at the clock `c`
    /// ([`Self::first_fails`]); one `at` makes `sample` (in the head
    /// of a chain, the tick of its frame, §11.9) ([`promotable`]) has the
    /// candidate `first at sample` (S-102, S-152), in parentheses where `at` takes them (§3.1: `(p * 2.0) at sample`),
    /// unless the walk found an error in it, which the candidate would
    /// leave (§18.1), or it is a `^name`.
    pub(super) fn report_first(&mut self, delay: Delay, first: ExprId, c: Clock) {
        let span = self.ast.expr(first).span;
        let d = delay.name();
        // Of a `.up~` frame, whose ticks keep no state (S-1097), the `sample`.
        let to = self.frame.tick();
        let must = if keeps_delay_state(to) { to } else { Clock::SAMPLE }.shown(span);
        let msg = match c {
            Clock::Const => {
                format!("the first argument of `{d}~` must be at the clock `{must}`; this one is a constant (§11.4)")
            }
            c => format!(
                "the first argument of `{d}~` must be at the clock `{must}`; this one is at `{}` (§11.4)",
                c.shown(span)
            ),
        };
        let src = self.src(span);
        let mut diag = Diagnostic::new(Stage::Flow, Code::E0813, span, msg).with_found(src.clone());
        if !matches!(c, Clock::Tick(_)) {
            let rule = "a delay counts the ticks of its first argument: `at sample` delays per sample, `at (sample / N)` per tick of a slower clock (`prev~(p at (sample / 32))`, §11.4)";
            diag = diag.with_rule(rule);
        }
        let inside = self.diag.as_ref().is_some_and(|d| span.start <= d.span.start && d.span.end <= span.end);
        // S-1165: `^b` (past parentheses and `at`) has no candidate: the error
        // it would leave may be in the `let` of `b`, walked later.
        let mut bare = first;
        while let ExprKind::At { expr: x, .. } = &self.ast.expr(bare).kind {
            bare = *x;
        }
        let feedback = matches!(self.ast.expr(bare).kind, ExprKind::Feedback(_));
        // In a default, the promoted delay itself would be too fast (§11.11).
        if self.stmt.is_some() && promotable(c, to) && !inside && !feedback {
            let wrap = Slot::Operand(OperandPlace::AsAtLeft).wraps(Form::of(self.ast, first));
            let (open, close) = if wrap { ("(", ")") } else { ("", "") };
            let (shown, per) = (to.shown(span), per_tick(to, span));
            let at = if to == Clock::SAMPLE { shown } else { format!("({shown})") };
            let title = format!("write `{open}{src}{close} at {at}` to delay it per {per}");
            let mut edits = vec![Edit::insert(span.file, span.end, format!("{close} at {at}"))];
            if wrap {
                edits.insert(0, Edit::insert(span.file, span.start, open));
            }
            diag = diag.with_fix(Fix::new(title, edits));
        }
        self.report(diag);
    }

    /// The modifier `e` of the chain of the head `head`, a built-in delay that
    /// ticks at the event `at` (§11.10): `.when~`, which stops nothing, is E0020,
    /// with the candidate that takes every one of the chain off; of `.reset_if~`, a condition at
    /// a periodic clock, faster than W (the event clock of the delay), E0815, else
    /// the read of its condition at the event it is of, of no event at W.
    // S-1243: a condition at a periodic clock is E0815.
    pub(super) fn event_delay_modifier(&mut self, e: ExprId, head: ExprId, at: Clock) {
        let mods = || self.cx.chains.get(&head).into_iter().flat_map(|c| &c.mods);
        let Some((i, m)) = (0u32..).zip(mods()).find(|(_, m)| m.call == e) else { return };
        let (plan, receiver) = (m.plan, self.ast.expr(m.receiver).span);
        if !self.checking() {
            return;
        }
        let d = match (plan.modifier, plan.cond) {
            (crate::flow_names::Modifier::When, _) => {
                let whens = mods().filter(|m| m.plan.modifier == crate::flow_names::Modifier::When);
                let fix = Fix::new("remove `.when~(…)`", whens.map(|m| Edit::delete(self.modifier_span(m))).collect());
                foreign::report(RowId::EventDelayWhen, self.text, self.modifier_span(m), vec![fix])
            }
            (crate::flow_names::Modifier::ResetIf, Some(cond)) => {
                let clock = self.out.exprs.get(&cond).copied();
                let Some(c @ Clock::Tick(_)) = clock else {
                    let at = clock.filter(|c| matches!(c, Clock::Event(_))).unwrap_or(at);
                    if let Some(&k) = self.node_of.get(&head) {
                        self.node_clocks[k].args.push(ArgRead { expr: cond, at, stage: None });
                        self.node_clocks[k].resets.extend(at.stage().map(|s| (i, s)));
                    }
                    return;
                };
                let span = self.ast.expr(cond).span;
                let msg = format!(
                    "the condition of `.reset_if~` is at the clock `{}`, faster than the event clock of the delay, the fastest it resets at (§11.10)",
                    c.shown(span)
                );
                let d = Diagnostic::new(Stage::Flow, Code::E0815, span, msg).with_found(self.src(span));
                d.with_note(receiver, "this delay ticks at an event").with_rule(
                    "reset it at an event, or write the delay in a flow and `.reset_if~` after the call of that flow",
                )
            }
            _ => return,
        };
        self.report(d);
    }

    /// The `init` `i` of a delay, at the clock `c`, is at `init` or a
    /// constant (§11.4, E0815).
    pub(super) fn check_init(&mut self, delay: Delay, i: ExprId, c: Clock) {
        if !self.checking() || readable_at(c, Clock::Init).is_ok() {
            return;
        }
        let span = self.ast.expr(i).span;
        let msg = format!(
            "the `init` of `{}~` must be at the clock `init` or a constant; this one is at `{}` (§11.4)",
            delay.name(),
            shown(c, span)
        );
        self.err(Code::E0815, span, msg);
    }
}
