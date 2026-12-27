//! The rules of the calls in a branch of `if` / `match` (§11.5): what
//! chooses a branch ([`Sel`]), the clock a part reads a binding of its arm
//! at, and the three E0815 of a call there, one per call in their order
//! ([`Walk::branch_call`], [`Walk::gives_clock`]). Each is a constant step
//! of the walk, or one over the places around it.

use super::*;
use crate::clock::readable_at;

/// What chooses a branch (§11.5): the join of the clocks of its selecting
/// expressions, with no report (R-679), and the expression whose clock it is,
/// or the first two that clash (events alone, which have no order).
#[derive(Debug, Clone, Copy)]
pub(super) struct Sel(Result<(Option<Clock>, Option<ExprId>), Clashed>);

impl Sel {
    pub(super) const NONE: Sel = Sel(Ok((None, None)));

    /// With the selecting expression `x` of the clock `c`.
    pub(super) fn join(self, x: ExprId, c: Option<Clock>) -> Sel {
        self.with(Sel(Ok((c, Some(x)))))
    }

    /// The join of the two, the first clash kept.
    pub(super) fn with(self, o: Sel) -> Sel {
        let (Ok(a), Ok(b)) = (self.0, o.0) else { return if self.0.is_err() { self } else { o } };
        Sel(match clock::join_by(&[a, b], |x| x.0) {
            Ok(c) => Ok((c, if c == a.0 { a.1 } else { b.1 })),
            Err(x) => Err([x.first, x.second].map(|(i, c)| ([a, b][i].1, c))),
        })
    }

    /// Its clock, none of a clash.
    fn clock(self) -> Option<Clock> {
        self.0.ok().and_then(|(c, _)| c)
    }

    /// Whether it is read at the stage of the event `src` (§11.11).
    fn read_at(self, src: EventSrc) -> bool {
        self.0.is_ok_and(|(c, _)| c.is_none_or(|c| readable_at(c, Clock::Event(src)).is_ok()))
    }
}

/// The event a part receives from outside a branch whose choice is not read
/// at its stage (E0815 1): its source, and the `if` / `match` of the branch
/// and what chooses it.
#[derive(Debug, Clone, Copy)]
pub(super) struct Outside {
    src: EventSrc,
    head: ExprId,
    sel: Sel,
}

/// A binding of an arm read at a faster clock by a part ([`Walk::fast_read`]):
/// the selecting expression whose clock it is, that clock and the binding.
pub(super) type Raised = (ExprId, Clock, LocalId);

impl Walk<'_> {
    /// At `Check`, the part or the `par` at `e` in a branch (§11.5): the
    /// E0200 of this version if a branch around is chosen at an event or in a
    /// clash, or where its choice folds a constant (S-1555, S-1564) unless it
    /// and those around it are chosen by constants alone; else of a part its
    /// head, kept for [`Self::branch_line`] (a `par` is of the parts in it).
    /// Linear in the places around.
    pub(super) fn branch_site(&mut self, e: ExprId) {
        let branches = || {
            self.sites.iter().filter_map(|s| match *s {
                Site::Branch { sel, leaf, .. } => Some((sel, leaf)),
                Site::Choose | Site::Right => None,
            })
        };
        let event = |sel: Sel| sel.0.is_err() || sel.clock().is_some_and(Clock::is_event);
        let first = branches().next().and_then(|(sel, _)| sel.clock());
        let mut constant = true;
        let fits = matches!(first, Some(Clock::Const | Clock::Init | Clock::Param | Clock::Tick(_)))
            && branches().all(|(sel, leaf)| {
                constant &= sel.clock() == Some(Clock::Const);
                !event(sel) && (!leaf || constant)
            });
        match fits {
            true => self.lowered.extend(self.calls.contains_key(&e).then_some(e)),
            false => self.unlowered(e),
        }
    }

    /// After the walk at `Check`: the E0200 of the first part
    /// [`Self::branch_site`] kept whose chain does not run at `init`, `param`
    /// and the tick of its call alone, the stages this version runs in a
    /// branch: with `.up~` / `.down~`, a condition at an event, or a
    /// `.reset_if~` at another stage; the others, head and part, kept for the
    /// check of their callees ([`FlowInfo::branch_parts`]). Linear in the
    /// parts and their chains.
    pub(super) fn branch_line(&mut self) {
        for e in std::mem::take(&mut self.lowered) {
            let whole = self.cx.chains.get(&e).and_then(|x| x.mods.last()).map_or(e, |m| m.call);
            match self.chain_at_its_tick(e) {
                true => self.branch_parts.push((e, self.ast.expr(whole).span)),
                false => self.unlowered(whole),
            }
        }
    }

    fn chain_at_its_tick(&self, e: ExprId) -> bool {
        if !matches!(self.calls.get(&e).map(|&i| &self.cx.calls[i].kind), Some(NodeKind::Instance(_))) {
            return true;
        }
        let event = |c: Option<ExprId>| c.and_then(|c| self.out.exprs.get(&c)).is_some_and(|k| k.is_event());
        let mods = self.cx.chains.get(&e).map_or(&[][..], |c| c.mods.as_slice());
        let resets = self.node_of.get(&e).map_or(&[][..], |&k| self.node_clocks[k].resets.as_slice());
        mods.iter().all(|m| m.plan.ratio.is_none() && !event(m.plan.cond))
            && resets.iter().all(|&(_, s)| matches!(s, ClockStage::Init | ClockStage::Param) || s == ClockStage::SAMPLE)
    }

    /// The E0200 of a part at `e` in a branch, of a form this version does
    /// not lower ([`Walked::branch_part`]), the first in the file kept.
    fn unlowered(&mut self, e: ExprId) {
        let span = self.ast.expr(e).span;
        // Of a chain, the whole first (its modifiers before its head).
        if self.branch_part.as_ref().is_some_and(|d| d.span.start <= span.start) {
            return;
        }
        let d = Feature::BranchParts.diagnostic(Stage::Flow, span, &[]);
        self.branch_part = Some(d.with_found(self.src(span)));
    }

    /// Whether the parts of the selecting expression `x` the fold of a choice
    /// reads (its `&&`, `||`, `!` and `at`, and the value of a `let` a
    /// name of it reads, S-1561, S-1564) hold an expression of the constant
    /// clock (§11.3), at `Check`: a choice this version does not fold
    /// (S-1555). A `^name` and a binding are not folded. Linear in `x`, each
    /// `let` walked once, in their order ([`Self::let_leaf`]).
    pub(super) fn folds_leaf(&mut self, x: ExprId) -> bool {
        use onsa_syntax::ast::{BinOp, UnOp};
        let mut todo = vec![x];
        while let Some(x) = todo.pop() {
            if self.out.exprs.get(&x) == Some(&Clock::Const) {
                return true;
            }
            match &self.ast.expr(x).kind {
                ExprKind::Binary { op: BinOp::And | BinOp::Or, lhs, rhs, .. } => todo.extend([*lhs, *rhs]),
                ExprKind::Unary { op: UnOp::Not, expr } | ExprKind::At { expr, .. } => todo.push(*expr),
                ExprKind::Path(_) => {
                    if self.let_named(x).is_some_and(|k| self.let_leaf(k)) {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// The `let` of one name the name `x` reads.
    fn let_named(&self, x: ExprId) -> Option<usize> {
        let Some(&Target::Local(id)) = self.body.targets.get(&x) else { return None };
        let bind = |p: PatId| matches!(self.ast.pat(p).kind, onsa_syntax::ast::PatKind::Bind(_));
        self.cx.pending.iter().position(|p| p.locals == [id] && bind(p.pat))
    }

    /// [`Self::folds_leaf`] of the value of the `let` `k`, of each `let` to
    /// it once in their order: a `let` reads the ones before it alone.
    fn let_leaf(&mut self, k: usize) -> bool {
        while self.leaves.len() <= k {
            let init = self.cx.pending[self.leaves.len()].init;
            let leaf = self.folds_leaf(init);
            self.leaves.push(leaf);
        }
        self.leaves[k]
    }

    /// Whether a branch of `if` / `match` is around.
    fn in_branch(&self) -> bool {
        self.sites.iter().any(|s| matches!(s, Site::Branch { .. }))
    }

    /// The bindings of the pattern `pat` of the arm `sel` chooses, which the
    /// parts in it read at the fastest clock of what chooses it and of the
    /// branches around (§11.5); the branches in the arm are not counted.
    pub(super) fn bind_fast(&mut self, pat: PatId, sel: Sel) {
        let sel = self.sites.iter().fold(sel, |acc, s| match *s {
            Site::Branch { sel, .. } => acc.with(sel),
            Site::Choose | Site::Right => acc,
        });
        let (ast, body, level, fast) = (self.ast, self.body, self.parts, &mut self.fast);
        crate::pat::each_bind(ast, pat, true, &mut |q, _| {
            fast.extend(body.pat_locals.get(&q).map(|&l| (l, (level, sel))));
        });
    }

    /// The binding `id` of an arm, of the clock `c`, read at `e` by a part in
    /// its arm, at `sel` ([`Self::bind_fast`]): the selecting expression that
    /// made it faster is kept for the note of an error of the argument.
    pub(super) fn fast_read(&mut self, e: ExprId, id: LocalId, c: Option<Clock>, sel: Sel) -> Option<Clock> {
        match sel.0 {
            Ok((Some(Clock::Error), _)) => Some(Clock::Error),
            Ok((Some(k), Some(x))) if Some(k) != c => {
                self.raised = Some((x, k, id));
                Some(k)
            }
            Ok(_) => c,
            // SPEC-GAP(S-1566): events alone choose the arm and have no fastest clock: E0815, as a join with no largest (§11.3).
            Err(x) => {
                if self.checking() {
                    self.report_clash(e, x, false);
                }
                Some(Clock::Error)
            }
        }
    }

    /// An argument or a condition `x` of a part, walked at `Check` (a cut
    /// place), where a part in an arm reads its bindings at their fast clock
    /// ([`Self::fast_read`]); and the last binding read in it so.
    pub(super) fn part_arg(&mut self, x: ExprId) -> (Option<Clock>, Option<Raised>) {
        let outer = self.raised.take();
        self.parts += 1;
        let c = self.cut(x);
        self.parts -= 1;
        (c, std::mem::replace(&mut self.raised, outer))
    }

    /// The event `src` the part `head` receives (at an event input, or the
    /// condition of its `.reset_if~`): at `Check`, of the innermost branch
    /// around that it comes from outside and whose choice is not read at its
    /// stage, kept for [`Self::branch_call`] (§11.5, E0815 1). Linear in the
    /// places around.
    pub(super) fn received(&mut self, head: ExprId, src: EventSrc) {
        if !self.checking() || self.outside.contains_key(&head) {
            return;
        }
        let made = src.place(self.cx.inputs.len()).ok().and_then(|i| self.cx.calls.get(i));
        let made = made.map(|c| self.ast.expr(c.expr).span.start);
        let found = self.sites.iter().rev().find_map(|s| match *s {
            Site::Branch { head: of, body, sel, .. }
                if !made.is_some_and(|m| self.ast.expr(body).span.contains(m)) && !sel.read_at(src) =>
            {
                Some(Outside { src, head: of, sel })
            }
            _ => None,
        });
        self.outside.extend(found.map(|o| (head, o)));
    }

    /// At the end of the call of the instance of `g` at `head` (`whole` with
    /// its chain, S-392) in a branch (§11.5): the first of the E0815 1 and 2
    /// it meets, at `whole`, reported at `Check`; whether it met one, which
    /// puts the call in error (as an E0811, S-1189).
    pub(super) fn branch_call(&mut self, head: ExprId, whole: ExprId, g: DefId) -> bool {
        let outside = self.outside.remove(&head);
        if !self.in_branch() {
            return false;
        }
        let d = match (outside, self.slow_port(head, g)) {
            (Some(o), _) => self.checking().then(|| self.outside_error(whole, o)),
            (None, Some(c)) => self.checking().then(|| {
                let msg = format!(
                    "a call in a branch of `if` / `match` cannot have an input or an output at a tick slower than the `sample` of the body; this one has one at `{}` (§11.5, §11.9)",
                    c.shown(self.ast.expr(whole).span)
                );
                Diagnostic::new(Stage::Flow, Code::E0815, self.ast.expr(whole).span, msg)
                    .with_rule("wrap the call and its conversion in one flow and call that flow here, or bind the call with a `let` before the branch (§11.5)")
            }),
            (None, None) => return false,
        };
        if let Some(d) = d.filter(|_| self.branch_hit.insert(head)) {
            let found = self.src(d.span);
            self.report(d.with_found(found));
        }
        true
    }

    /// The first input, then the output, of the instance of `g` at `head` at
    /// a tick slower than the `sample` of the body in the frame of its chain
    /// (§11.9), none of a chain with an N in error.
    fn slow_port(&self, head: ExprId, g: DefId) -> Option<Clock> {
        let (f, frame) = (self.a.def(g).as_flow()?, self.frame_of(head)?);
        let ports = f.inputs.iter().map(|i| i.caller_clock()).chain([f.out_clock]);
        let ticks = ports.filter(|c| matches!(c, Clock::Tick(_))).map(|c| rebase(c, frame));
        ticks.into_iter().find(|c| matches!(c, Clock::Tick(k) if k.slower_than_body()))
    }

    fn outside_error(&self, whole: ExprId, o: Outside) -> Diagnostic {
        let span = self.ast.expr(whole).span;
        let at = self.event_name(Clock::Event(o.src)).unwrap_or_else(|| "an event clock".into());
        let msg = format!(
            "this call in a branch takes events from outside it, at {at}, but what chooses the branch is not read at that clock (§11.5, §11.11)"
        );
        let by = match o.sel.0 {
            Ok((Some(c), _)) => self.event_name(c).unwrap_or_else(|| format!("`{}`", grounded(c).shown(span))),
            _ => "two events, which have no order".into(),
        };
        let word = if matches!(self.ast.expr(o.head).kind, ExprKind::Match { .. }) { "match" } else { "if" };
        Diagnostic::new(Stage::Flow, Code::E0815, span, msg)
            .with_note(self.ast.expr(o.head).span, format!("this `{word}` chooses the branch by values at {by}"))
            .with_rule("bind the call with a `let` before the branch, which runs it always, or write `.when~(c)` on that `let`, which stops its ticks of `sample` alone and takes the events (§11.5)")
    }

    /// The clock `c` of the `if` / `match` `e` with no `~`, or of a later
    /// `if` of its chain, `first` its first condition or scrutinee: the event
    /// clock of a call in a branch of it is in error, in every mode (R-496),
    /// with the E0815 3 at the call (§11.5), one per call ([`Self::branch_call`]).
    pub(super) fn gives_clock(&mut self, e: ExprId, first: ExprId, c: Option<Clock>) -> Option<Clock> {
        let Some(Clock::Event(src)) = c else { return c };
        let Some(i) = src.place(self.cx.inputs.len()).ok().filter(|&i| i < self.cx.calls.len()) else { return c };
        let head = self.cx.calls[i].expr;
        let (at, span) = (self.ast.expr(head).span.start, self.ast.expr(e).span);
        if !span.contains(at) || self.ast.expr(first).span.contains(at) {
            return c;
        }
        if self.checking() && self.branch_hit.insert(head) {
            let whole = self.cx.chains.get(&head).and_then(|x| x.mods.last()).map_or(head, |m| m.call);
            let word = if matches!(self.ast.expr(e).kind, ExprKind::Match { .. }) { "match" } else { "if" };
            let at = self.ast.expr(whole).span;
            let msg = "the events this call in a branch gives would be the clock of the `if` / `match` around it, which chooses it at another stage (§11.5, §11.11)";
            let mut rule = "bind the call with a `let` before the branch, which gives its events always, or stop it with `.when~(c)` on that `let` (§11.5)".to_string();
            let f = match self.cx.calls[i].kind {
                NodeKind::Instance(g) => self.a.def(g).as_flow(),
                NodeKind::Delay(..) => None,
            };
            if f.is_some_and(|f| f.inputs.iter().any(|i| i.caller_clock().is_event())) {
                rule.push_str("; a part that takes events can take them through a flow that chooses them first");
            }
            let d = Diagnostic::new(Stage::Flow, Code::E0815, at, msg).with_found(self.src(at));
            self.report(d.with_note(span, format!("this `{word}` is at the event clock of the call")).with_rule(rule));
        }
        Some(Clock::Error)
    }
}
