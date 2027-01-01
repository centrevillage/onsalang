//! The rules of the calls in a branch of `if` / `match` (§11.5): what
//! chooses a branch ([`Sel`]), the clock a part reads a binding of its arm
//! at, and the four E0815 of a call there, one per call in their order
//! ([`Walk::branch_call`], [`Walk::gives_clock`], [`Walk::report_slow_choices`]).
//! Each is a constant step of the walk, or one over the places around it.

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

    /// Keep both operands of a clash for the next join: a later tick
    /// can settle a clash of events (§11.3).
    fn operands(self) -> [Op; 2] {
        match self.0 {
            Ok((c, x)) => [(x, c), (None, None)],
            Err(pair) => pair.map(|(x, c)| (x, Some(c))),
        }
    }

    pub(super) fn with(self, o: Sel) -> Sel {
        let ([a, b], [c, d]) = (self.operands(), o.operands());
        let ops = [a, b, c, d];
        Sel(match clock::join_by(&ops, |o| o.1) {
            Ok(k) => Ok((k, ops.into_iter().find(|o| o.1 == k).and_then(|o| o.0))),
            Err(x) => Err([x.first, x.second].map(|(i, c)| (ops[i].0, c))),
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

/// Per arm, the read of its binding and the argument or condition that uses it.
type ArmReads = HashMap<(ExprId, u32), Vec<(ExprId, ExprId)>>;

impl Walk<'_> {
    /// §11.5: follow the values read by parts across nested let boundaries.
    /// Stop at another part, whose own arguments are roots too.
    pub(super) fn part_reads(&mut self) {
        let mut reads = ArmReads::default();
        for call in &self.cx.calls {
            let mods = self.cx.chains.get(&call.expr).into_iter().flat_map(|c| &c.mods);
            for root in call.args.iter().copied().chain(mods.filter_map(|m| m.plan.cond)) {
                let mut seen = HashSet::default();
                let mut todo = vec![root];
                while let Some(e) = todo.pop() {
                    if !seen.insert(e) || self.calls.contains_key(&e) {
                        continue;
                    }
                    if let Some(&Target::Local(l)) = self.body.targets.get(&e) {
                        if let Some(&k) = self.cx.let_of_local.get(&l)
                            && !self.cx.scopes.direct(self.cx.pending[k].block)
                        {
                            todo.push(self.cx.pending[k].init);
                        } else if let Origin::Arm { scrutinee, arm } = self.names.bindings[l.0 as usize].origin {
                            reads.entry((scrutinee, arm)).or_default().push((e, root));
                        }
                    }
                    todo.extend(self.ast.value_exprs(e));
                }
            }
        }
        if !reads.is_empty() {
            self.choices(self.a.def(self.def).as_flow().unwrap().body, &reads, &mut Vec::new());
        }
    }

    fn choices(&mut self, e: ExprId, reads: &ArmReads, path: &mut Vec<ExprId>) {
        let (start, mut arm) = (path.len(), 0);
        for (x, pos) in positions(self.ast, e).filter(|&(_, p)| p != Pos::Link) {
            if matches!(pos, Pos::Branch { .. }) {
                if let ExprKind::Match { scrutinee, .. } = self.ast.expr(e).kind
                    && let Some(es) = reads.get(&(scrutinee, arm))
                {
                    let selectors: Arc<[ExprId]> = path.as_slice().into();
                    // SPEC-GAP(S-1636): only a part inside the arm raises the clock.
                    // A guard cannot itself depend on the choice it makes.
                    let inside = |id| self.ast.expr(x).span.contains(self.ast.expr(id).span.start);
                    for &(read, root) in es {
                        if inside(read) && inside(root) {
                            self.via.insert(read, selectors.clone());
                        }
                    }
                }
                arm += 1;
            }
            self.choices(x, reads, path);
            if matches!(pos, Pos::Cond | Pos::Choose) {
                path.push(x);
            }
        }
        path.truncate(start);
    }

    /// At `Check`, keep the head of a part in a branch (§11.5) for
    /// [`Walked::branch_parts`]. A `par` is counted by the parts in it.
    pub(super) fn branch_site(&mut self, e: ExprId) {
        self.branch_parts.extend(self.calls.contains_key(&e).then_some(e));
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
            // S-1566. When only distinct input events select the arm, there is no fastest clock (§11.3, E0815).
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
        let made = self.event_call(src);
        let found = self.sites.iter().rev().find_map(|s| match *s {
            Site::Branch { head: of, body, sel, .. }
                if !branching::made_in(self.ast, body, made) && !sel.read_at(src) =>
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
    /// puts the call in error (as an E0811, S-1189). Otherwise keep the
    /// call if chosen at a slow tick for [`Self::report_slow_choices`].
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
            (None, None) => {
                if self.checking() {
                    for site in &self.sites {
                        if let Site::Branch { sel, .. } = *site
                            && matches!(sel.clock(), Some(Clock::Tick(k)) if k.slower_than_body())
                        {
                            self.slow_choices.push((head, whole));
                            break;
                        }
                    }
                }
                return false;
            }
        };
        if let Some(d) = d.filter(|_| self.branch_hit.insert(head)) {
            let found = self.src(d.span);
            self.report(d.with_found(found));
        }
        true
    }

    /// E0815 4 (§11.5, S-1576): wait for the joins so E0815 3 takes precedence.
    /// A clash (§11.3) at the branch precedes the call in source order (§18.1).
    pub(super) fn report_slow_choices(&mut self) {
        for (head, whole) in std::mem::take(&mut self.slow_choices) {
            if !self.branch_hit.insert(head) {
                continue;
            }
            let span = self.ast.expr(whole).span;
            let msg = "the condition that chooses this call in a branch is at a tick slower than the `sample` of the body (§11.5)";
            let rule = "write `at sample` on the condition, or bind the call with a `let` before the branch and add `when~` (§11.5)";
            let d = Diagnostic::new(Stage::Flow, Code::E0815, span, msg).with_found(self.src(span));
            self.report(d.with_rule(rule));
        }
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
