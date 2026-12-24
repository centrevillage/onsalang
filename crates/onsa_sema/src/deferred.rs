//! Checks that wait for a type a later statement decides (spec §4.5, §4.7;
//! S-174, S-184, S-226, S-235).
//!
//! The body inference (§4.7) goes statement by statement, and a type variable
//! may be decided by a later statement. Every check that needs a decided type
//! and may have to wait is one [`Deferred`] item, kept in the order the checker
//! made them (the order of checking: an operand before its operator). The
//! items are checked at two points only:
//!
//! - after each statement that was checked without an error ([`Checker::check_deferred_now`]):
//!   the items whose type has no variable left;
//! - at the end of the body, after the integer literals got their default
//!   ([`Checker::check_deferred_end`]): every item.
//!
//! The first item that fails is the one diagnostic of the body (P-01). The
//! order is in the mark of [`Checker::check_deferred_now`].
//!
//! An item that waits after a statement is looked at again only when a
//! variable its type reaches is bound ([`Waits`], [`Checker::wake`]), so that
//! a body of many waiting items and many unrelated bindings stays linear
//! (W2-06/b, R-448).

use onsa_diag::hash::{HashMap, HashSet};
use onsa_diag::{Code, Diagnostic, Span, Stage};
use onsa_syntax::FloatRange;
use onsa_syntax::ast::{ExprId, ExprKind, Lit};

use crate::body::{Checker, LocalId, R};
use crate::def::Bound;
use crate::infer::{Cause, Walk};
use crate::requirement::{
    ArgumentName, Required, Requirement, escape_error, escape_rule, met, unmet_error, unmet_rules,
};
use crate::traits::OpNeed;
use crate::ty::{FloatKind, IntKind, Ty, TyId};

/// What a deferred item checks.
#[derive(Debug, Clone)]
pub(crate) enum DeferredKind {
    /// An integer literal of an expression or a pattern: its range once the type
    /// is known (E0408). `neg`: a prefix `-` belongs to the value (§4.7, S-227),
    /// and an unsigned type is then E0401 (§3.4). `lit`: the literal expression
    /// (`None` in a pattern).
    IntLit { value: u64, neg: bool, lit: Option<ExprId> },
    /// An operator whose operand type `ty` still has a variable: its trait once the
    /// type is decided (E0401 at the operator, §4.7, §6.3, S-235, R-55). The judgment is
    /// [`Checker::operator_verdict`], the same as for an operand decided at the operator.
    Operator { op: OpNeed },
    /// The conversion function to `to` called on a value of the type `ty`, which a
    /// statement decides (E0413, §3.3, S-231). The judgment is
    /// [`Checker::conversion_verdict`], as of a source decided at the call. `ret`: the
    /// result of the function; `value`: it is taken as a value, not called (S-885).
    Conversion { to: TyId, ret: TyId, missing: bool, value: bool },
    /// A float literal `lit`: its value once the type is known (E0408, §2.4,
    /// R-45, S-211: not finite, or a literal that is not 0 rounds to 0), and
    /// E0405 when its type is still open at the end, with the way out `rule`
    /// when the use of the literal has its own.
    FloatLit { lit: ExprId, rule: Option<String> },
    /// A type variable that an expression made (a type parameter of a call,
    /// `None`, `Buf.zeroed(4)`, `[]`): E0406 when it is still open at the end
    /// (§4.5, §4.7). `what` names it in the message; `rule`: the way out, if
    /// the message does not say it.
    Origin { what: ArgumentName, rule: Option<String> },
    /// A type argument a use made, of a type parameter or the element of a
    /// builtin generic type: E0710 when it is decided to a type with no kind
    /// (second-class, or one that holds it), before the requirements of the
    /// same argument, which are then not judged (§4.5, the implicit `Escape`;
    /// S-862, S-766). `what` names it as its origin does; `rule`: the way out;
    /// `lifted`: its parameter is `?Escape`, which takes a `Span` and a planar
    /// array (S-927).
    Escape { what: ArgumentName, rule: &'static str, lifted: bool },
    /// A requirement on a type (a bound, the implicit `Dup`, a kind constraint):
    /// E0416 when the decided type does not meet it (§4.5, §4.6).
    Require { bound: Bound, what: Required },
    /// A typed hole (E0421), reported at the end with the decided type.
    Hole { visible: Vec<LocalId> },
    /// The type an expression made, within the limits of §4.4 then, with a
    /// variable that is not a literal's: E0422 at the expression when a later
    /// binding makes it deeper or larger than the limits (S-849).
    Limit,
}

/// What an operator requires of a type ([`Checker::operator_verdict`]), and a
/// conversion function ([`Checker::conversion_verdict`]).
pub(crate) enum Verdict {
    Met,
    /// A variable is left whose type decides it.
    Wait,
    /// The message of the E0401, of the E0413.
    Unmet(String),
}

#[derive(Debug, Clone)]
pub(crate) struct Deferred {
    /// The order the checker made the items in.
    pub(crate) seq: u32,
    /// Where the diagnostic goes.
    pub(crate) span: Span,
    pub(crate) ty: TyId,
    pub(crate) kind: DeferredKind,
}

/// The outcome of looking at one item.
pub(crate) enum Look {
    /// Not decided yet: keep it.
    Wait,
    /// Decided and met (or nothing to check any more): drop it.
    Done,
    Fail(Diagnostic),
}

/// The items that wait (a [`DeferredKind::Limit`] from when it is made, the
/// others from the statement after which they wait), each on the open
/// variables its type reaches.
#[derive(Debug, Default, Clone)]
pub(crate) struct Waits {
    /// The items in the order they began to wait; `None` once done.
    pub(crate) items: Vec<Option<Deferred>>,
    /// For each open variable, the items whose type reaches it.
    on: HashMap<u32, Vec<usize>>,
    /// The bindings looked at ([`crate::infer::Infer::generation`]).
    seen: u32,
    /// The changes of a literal kind looked at ([`crate::infer::Infer::kinded_since`]).
    kinds_seen: usize,
    /// The items a binding woke that are no limit: looked at after the statement.
    woken: Vec<usize>,
    /// The types that have a limit item: one item a type (`limits.rs`).
    pub(crate) limit_types: HashSet<TyId>,
    /// The items woken and looked at again so far, which stays linear in the body (a test counts them).
    pub(crate) looked: u32,
}

#[cfg(test)]
thread_local! {
    /// The items looked at again by the bodies checked on this thread ([`Waits::looked`]).
    pub(crate) static LOOKED: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

impl<'a> Checker<'a> {
    /// `item` waits: it is looked at again when a variable it reaches is bound.
    pub(crate) fn wait(&mut self, item: Deferred) {
        let mut vars = Vec::new();
        self.infer.open_vars(&self.a.types, item.ty, &mut vars);
        // No binding would wake it: it would wait silently until the end.
        if vars.is_empty() {
            onsa_diag::internal::bug(Some(item.span), "a deferred item that waits on no open variable");
        }
        self.wait_on(self.waits.items.len(), &vars);
        self.waits.items.push(Some(item));
    }

    fn wait_on(&mut self, item: usize, vars: &[u32]) {
        for &v in vars {
            self.waits.on.entry(v).or_default().push(item);
        }
    }

    /// The bindings since the last wake, in their order. The items that wait
    /// on a bound variable then wait on the open variables its type reaches.
    /// Of a variable bound to another one (two variables unified) whose
    /// literal kind that binding did not change, they wait on that one and
    /// are not looked at: nothing they are judged by changed. A literal kind,
    /// by which an operator is judged ([`Checker::operator_verdict`]), wakes
    /// the items of each variable whose kind a binding changed, of the other
    /// one those that wait on it before the bound one's join them (R-467).
    /// The woken limits are measured now, the first made of those over the
    /// limits failing with its order (S-849); the others wait to be looked
    /// at after the statement.
    pub(crate) fn wake(&mut self) -> Option<(u32, Diagnostic)> {
        let from = self.waits.seen;
        let bound = self.infer.bound_since(from).to_vec();
        self.waits.seen = self.infer.generation();
        let kinded: HashSet<(u32, u32)> = self.infer.kinded_since(self.waits.kinds_seen).iter().copied().collect();
        self.waits.kinds_seen = self.infer.kinded_since(0).len();
        let mut woken = Vec::new();
        for (at, v) in (from..).zip(bound) {
            let mut items = self.waits.on.remove(&v).unwrap_or_default();
            let Some(to) = self.infer.binding(v) else {
                onsa_diag::internal::bug(None, "a variable bound since the last wake that is not bound")
            };
            // A variable open at the binding, bound later in this loop if at all.
            if let Ty::Var(u) = self.ty(to) {
                if kinded.contains(&(at, u)) {
                    woken.extend(self.waits.on.get(&u).into_iter().flatten().copied());
                }
                if !kinded.contains(&(at, v)) {
                    if !items.is_empty() {
                        // The longer list stays, so that each item moves O(log n) times.
                        let on = self.waits.on.entry(u).or_default();
                        if on.len() < items.len() {
                            std::mem::swap(on, &mut items);
                        }
                        on.extend(items);
                    }
                    continue;
                }
            }
            if items.is_empty() {
                continue;
            }
            let mut vars = Vec::new();
            self.infer.open_vars(&self.a.types, to, &mut vars);
            for &i in &items {
                self.wait_on(i, &vars);
            }
            woken.extend(items);
        }
        woken.sort_unstable();
        woken.dedup();
        let is_limit = |w: &Waits, i: usize| matches!(&w.items[i], Some(d) if matches!(d.kind, DeferredKind::Limit));
        let (limits, others): (Vec<usize>, Vec<usize>) = woken.into_iter().partition(|&i| is_limit(&self.waits, i));
        self.waits.woken.extend(others);
        let mut walk = Walk::default();
        limits.into_iter().find_map(|i| self.measure_again(i, &mut walk))
    }

    pub(crate) fn defer(&mut self, span: Span, ty: TyId, kind: DeferredKind) {
        let item = self.deferred_item(span, ty, kind);
        // The items only the end decides (E0406, E0421) wait in their own list, so
        // that the statements do not walk them.
        match item.kind {
            DeferredKind::Origin { .. } | DeferredKind::Hole { .. } => self.deferred_end.push(item),
            _ => self.deferred.push(item),
        }
    }

    /// An item, numbered in the order the items are made.
    pub(crate) fn deferred_item(&mut self, span: Span, ty: TyId, kind: DeferredKind) -> Deferred {
        self.deferred_count += 1;
        Deferred { seq: self.deferred_count - 1, span, ty, kind }
    }

    /// After a statement: check the items whose type has no variable left.
    // §4.7 (plan S-255): these are checked "in the statement in which the type has no
    // variable left". An error found while the statement is checked comes first
    // (the checking stops there, §18.1), and the items of one point (a statement, the end of
    // the body) are reported in the order they were made; the same order puts the inner
    // literal of `-(-1)` before the outer negation also when a later statement decides the type.
    pub(crate) fn check_deferred_now(&mut self) -> R<()> {
        // Only a binding decides a waiting item: the items woken by one ([`Checker::wake`]),
        // made before the new ones of `deferred`, are looked at in the order they were made
        // (they began to wait in it), then the new ones.
        let limit = self.wake();
        let mut woken = std::mem::take(&mut self.waits.woken);
        woken.sort_unstable();
        woken.dedup();
        let mut fail = None;
        for i in woken {
            if fail.is_some() {
                self.waits.woken.push(i);
                continue;
            }
            let Some(item) = self.waits.items[i].take() else { continue };
            self.waits.looked = self.waits.looked.saturating_add(1);
            match self.look(&item, false) {
                Look::Wait => self.waits.items[i] = Some(item),
                Look::Done => {}
                Look::Fail(d) => fail = Some((item.seq, d)),
            }
        }
        for item in std::mem::take(&mut self.deferred) {
            if fail.is_some() {
                self.deferred.push(item);
                continue;
            }
            match self.look(&item, false) {
                Look::Wait => self.wait(item),
                Look::Done => {}
                Look::Fail(d) => fail = Some((item.seq, d)),
            }
        }
        match fail.into_iter().chain(limit).min_by_key(|f| f.0) {
            Some((_, d)) => Err(self.diag(d)),
            None => Ok(()),
        }
    }

    /// At the end of the body: apply the integer default, then check every item.
    pub(crate) fn check_deferred_end(&mut self) {
        // A skipped statement may have supplied the only constraint.
        // Leave such locals open for hover in a recovered body (§18.3).
        if !self.a.failed.contains_key(&self.def) {
            let i32_ = self.a.types.int(IntKind::I32);
            self.infer.default_int_literals(i32_);
        }
        let mut items = std::mem::take(&mut self.deferred);
        items.append(&mut self.deferred_end);
        items.extend(self.waits.items.drain(..).flatten());
        items.sort_by_key(|d| d.seq);
        // A requirement whose type is still open is not checked; the open variable
        // is reported (E0406 / E0405). When nothing reports it, the requirement is
        // E0406 at the expression that made it, rather than passing silently.
        let mut open_requirement: Option<Deferred> = None;
        let mut open_operators = Vec::new();
        for item in &items {
            match self.look(item, true) {
                Look::Fail(d) => {
                    self.diag(d);
                    return;
                }
                Look::Wait => {
                    if open_requirement.is_none() && matches!(item.kind, DeferredKind::Require { .. }) {
                        open_requirement = Some(item.clone());
                    }
                    if matches!(item.kind, DeferredKind::Operator { .. }) {
                        open_operators.push(item.clone());
                    }
                }
                Look::Done => {}
            }
        }
        // Kept for [`Checker::open_operator_net`], after the net of the open variables.
        self.deferred = open_operators;
        if let Some(item) = open_requirement {
            let what = match &item.kind {
                DeferredKind::Require { what: Required::Param { param, owner, .. }, .. } => {
                    format!("the type parameter `{param}` of {owner}")
                }
                _ => "the type of this expression".to_string(),
            };
            let d = Diagnostic::new(
                Stage::Types,
                Code::E0406,
                item.span,
                format!("{what} cannot be determined by the end of the function; annotate it (§4.5)"),
            )
            .with_found(self.src(item.span));
            self.diag(d);
        }
    }

    /// The last net of the end (after `open_variable_net`): an operator whose operand type is
    /// still open when nothing reported its variable is E0406 at the operator, rather than
    /// passing silently (§4.5: the requirement is not checked, the open variable is reported).
    pub(crate) fn open_operator_net(&mut self) {
        let Some(item) = self.deferred.first().cloned() else { return };
        let d = Diagnostic::new(
            Stage::Types,
            Code::E0406,
            item.span,
            "the type of this operand cannot be determined by the end of the function; annotate it (§4.5, §4.7)",
        )
        .with_found(self.src(item.span));
        self.diag(d);
    }

    /// One item. `end`: the body is finished (the open items fail or are dropped).
    fn look(&mut self, item: &Deferred, end: bool) -> Look {
        if let DeferredKind::Limit = item.kind {
            return self.look_limit(item);
        }
        // Still waiting: answered without building the resolved type.
        let waits = match item.kind {
            DeferredKind::IntLit { .. } | DeferredKind::FloatLit { .. } => {
                self.infer.is_unresolved(&self.a.types, item.ty)
            }
            DeferredKind::Require { .. } | DeferredKind::Escape { .. } | DeferredKind::Conversion { .. } => {
                self.infer.has_vars(&self.a.types, item.ty)
            }
            // A literal variable itself is judged by its kind ([`Checker::operator_verdict`]).
            DeferredKind::Operator { .. } => {
                !self.infer.is_unresolved(&self.a.types, item.ty) && self.infer.has_vars(&self.a.types, item.ty)
            }
            _ => false,
        };
        if waits && !end {
            return Look::Wait;
        }
        let r = self.infer.resolve(&mut self.a.types, item.ty);
        match &item.kind {
            DeferredKind::IntLit { value, neg, .. } => match self.ty(r) {
                Ty::Var(_) => Look::Wait,
                Ty::Int(k) => self.int_lit(item, r, k, *value, *neg),
                _ => Look::Done,
            },
            // A variable left at the end is not judged: E0406 / E0405 report it (§4.5).
            DeferredKind::Operator { op } => match self.operator_verdict(*op, r) {
                Verdict::Met => Look::Done,
                Verdict::Wait => Look::Wait,
                Verdict::Unmet(msg) => {
                    let d = Diagnostic::new(Stage::Types, Code::E0401, item.span, msg).with_found(self.src(item.span));
                    let d = self.with_bound_fix(d, *op, r);
                    // The statement that decided the type, as for E0416; not the default (its
                    // note speaks of a bound).
                    let shown = self.display(r);
                    Look::Fail(self.decided_note(d, item.ty, &shown, false))
                }
            },
            // As above: a variable left at the end is reported as a variable.
            DeferredKind::Conversion { to, ret, missing, value } => match self.conversion_verdict(r, *to) {
                Verdict::Met if *missing => Look::Fail(self.integer_from_error(item.span, r, *to, None)),
                Verdict::Met => Look::Done,
                Verdict::Wait => Look::Wait,
                Verdict::Unmet(why) => {
                    let rule = self.conversion_late_rule(r, *to, *ret, *value);
                    let (d, shown) = (self.conversion_error(item.span, why).with_rule(rule), self.display(r));
                    Look::Fail(self.decided_note(d, item.ty, &shown, false))
                }
            },
            DeferredKind::FloatLit { lit, rule } => match self.ty(r) {
                Ty::Var(_) if end => Look::Fail(
                    Diagnostic::new(
                        Stage::Types,
                        Code::E0405,
                        item.span,
                        "the type of this float literal cannot be determined; annotate it (§2.4)",
                    )
                    .with_found(self.src(item.span))
                    .with_rule(rule.clone().unwrap_or_else(|| {
                        format!(
                            "a literal takes no annotation of its own: give it its type in a binding (`let x: F32 = {}`)",
                            self.src(item.span)
                        )
                    })),
                ),
                Ty::Var(_) => Look::Wait,
                Ty::Float(k) => self.float_lit(item, k, *lit),
                // The literal is a value of every type of `Float` (§4.7, §6.6), so
                // its place in the definition reports what does not fit: of `F32`,
                // the narrower range. An unknown bound holds no such claim (§18.1).
                Ty::Param(_) if self.traits_unknown(r) => Look::Done,
                Ty::Param(_) => self.float_lit(item, FloatKind::F32, *lit),
                _ => Look::Done,
            },
            DeferredKind::Origin { what, rule } => {
                if !self.infer.has_vars(&self.a.types, r) {
                    return Look::Done;
                }
                if !end {
                    return Look::Wait;
                }
                // Only literal variables are left: E0405 / the default covers them.
                if !self.infer.has_open_vars(&self.a.types, r) {
                    return Look::Done;
                }
                let what = what.text(|t| self.display(t));
                let mut d = Diagnostic::new(
                    Stage::Types,
                    Code::E0406,
                    item.span,
                    format!("{what} cannot be determined by the end of the function; annotate it (§4.5, §4.7)"),
                )
                .with_found(self.src(item.span));
                if let Some((a, b, Cause::At { span, .. })) = self.infer.pending(&self.a.types, r) {
                    d = d.with_note(span, format!("`{}` is to be `{}` here", self.display(a), self.display(b)));
                    if rule.is_none() {
                        d = d.with_rule("write the type arguments after the name with `::[…]` (§4.5)");
                    }
                }
                Look::Fail(match rule {
                    Some(rule) => d.with_rule(rule.clone()),
                    None => d,
                })
            }
            DeferredKind::Escape { what, rule, lifted } => {
                if self.infer.has_vars(&self.a.types, r) {
                    return Look::Wait;
                }
                if met(&self.bounds(), r, Requirement::Escape { rule, lifted: *lifted }) {
                    return Look::Done;
                }
                let (shown, what) = (self.display(r), what.text(|t| self.display(t)));
                let d = escape_error(item.span, &shown, &what).with_found(self.src(item.span));
                Look::Fail(self.decided_note(d, item.ty, &shown, false).with_rule(escape_rule(self.a, rule, r)))
            }
            DeferredKind::Require { bound, what } => {
                if self.infer.has_vars(&self.a.types, r) {
                    return Look::Wait;
                }
                if met(&self.bounds(), r, Requirement::Bound(*bound)) {
                    return Look::Done;
                }
                let shown = self.display(r);
                let d = unmet_error(item.span, what, &shown, *bound, &mut |t| self.display(t));
                let d = self.decided_note(d.with_found(self.src(item.span)), item.ty, &shown, true);
                let mut d = unmet_rules(self.a, r, &shown, *bound).fold(d, Diagnostic::with_rule);
                if let Required::SeqElement { of_array, .. } = what {
                    d = self.seq_element_notes(d, r, &shown, *bound, *of_array);
                }
                Look::Fail(d)
            }
            DeferredKind::Limit => Look::Done,
            DeferredKind::Hole { visible } => {
                if !end {
                    return Look::Wait;
                }
                let mut candidates = Vec::new();
                for &id in visible {
                    let lt = self.local_ty(id);
                    if self.infer.resolve(&mut self.a.types, lt) == r {
                        candidates.push(self.info.locals[id.0 as usize].name.clone());
                    }
                }
                let msg = match self.ty(r) {
                    Ty::Var(_) => "hole; the expected type is not known here".to_string(),
                    _ => {
                        let shown = self.display(r);
                        if candidates.is_empty() {
                            format!("hole of type `{shown}`")
                        } else {
                            format!("hole of type `{shown}`; candidates: {}", candidates.join(", "))
                        }
                    }
                };
                let found = self.src(item.span);
                Look::Fail(Diagnostic::new(Stage::Types, Code::E0421, item.span, msg).with_found(found))
            }
        }
    }

    /// The range of an integer literal whose type is decided (§4.7: the prefix `-`
    /// written on the literal is a part of the value, S-184, S-227).
    fn int_lit(&mut self, item: &Deferred, r: TyId, k: IntKind, value: u64, neg: bool) -> Look {
        if neg && !k.signed() {
            return Look::Fail(
                Diagnostic::new(
                    Stage::Types,
                    Code::E0401,
                    item.span,
                    format!("`-` on the unsigned type `{}`; it has no unary `-`, also for `-0` (§3.4, §4.7)", k.name()),
                )
                .with_found(self.src(item.span))
                .with_rule(crate::body::UNSIGNED_NEGATION),
            );
        }
        let v = if neg { -(value as i128) } else { value as i128 };
        if k.in_range(v) {
            return Look::Done;
        }
        let hint = if self.infer.decided_by(&self.a.types, item.ty) == Some(Cause::Default) {
            " (the default for an unconstrained integer literal); add an annotation such as `: U32` or `: I64`"
        } else {
            ""
        };
        let _ = r;
        Look::Fail(
            Diagnostic::new(
                Stage::Types,
                Code::E0408,
                item.span,
                format!("literal `{}{value}` is out of range for `{}`{hint}", if neg { "-" } else { "" }, k.name()),
            )
            .with_found(self.src(item.span)),
        )
    }

    /// The value of a float literal whose type is decided (§2.4, R-45,
    /// S-211): E0408 when it is not finite in the type or a literal that is
    /// not 0 rounds to 0 ([`onsa_syntax::float_value`], the one conversion).
    fn float_lit(&mut self, item: &Deferred, k: FloatKind, lit: ExprId) -> Look {
        let ExprKind::Lit(Lit::Float { text }) = &self.expr(lit).kind else {
            onsa_diag::internal::bug(Some(item.span), "a deferred float literal that is no float literal")
        };
        // A text that is no float has the lexer's E0001 (`1.5abc`).
        let Some(why) = onsa_syntax::float_value(text, k.width()).err().and_then(FloatRange::why) else {
            return Look::Done;
        };
        Look::Fail(
            Diagnostic::new(
                Stage::Types,
                Code::E0408,
                item.span,
                format!("literal `{text}` is out of range for `{}`: {why} (§2.4)", k.name()),
            )
            .with_found(self.src(item.span)),
        )
    }

    /// The note of E0416: the expression whose check decided the type (§4.5),
    /// or, for the integer default when `default`, a note without a position.
    fn decided_note(&mut self, d: Diagnostic, ty: TyId, shown: &str, default: bool) -> Diagnostic {
        let cause = self.infer.decided_by(&self.a.types, ty);
        if let Some((span, why)) = decided_at(&cause) {
            return d.with_note(span, format!("the type became `{shown}` here{why}"));
        }
        match cause {
            Some(Cause::Default) if default => d.with_rule(format!(
                "the type became `{shown}` by the default of an integer literal (§4.7); a bound does not change the default: write a float literal such as `3.0` or annotate the type"
            )),
            _ => d,
        }
    }
}

/// The expression whose check made the binding `cause` (§4.5, S-235), and the
/// ` as …` of where its expected type came from.
pub(crate) fn decided_at(cause: &Option<Cause>) -> Option<(Span, String)> {
    let Some(Cause::At { span, why }) = cause else { return None };
    Some((*span, why.as_ref().map(|w| format!(" as {w}")).unwrap_or_default()))
}
