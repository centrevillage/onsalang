//! The walk of the verifier on the list of the children (`walk.rs`): the
//! children of a node in evaluation order, then the node where it is
//! ([`V::stmt_here`], [`V::expr_here`]; an error in a part is found before
//! one of its parent). The context a node is checked in, the locals seen
//! (V-04), the end of an arm of an `Exits` (V-07), the sample
//! loop of a `process` and what is known of the locals (V-25, V-28),
//! changes in [`V::stmt`], [`V::block`] and [`V::child`] only. What the walk
//! meets of the flow of control is said in one place ([`Event`]), with the
//! loop a jump leaves (V-07, [`V::target`]), to the rules that keep a state
//! of it (V-21, `aliased.rs`), with the place of a use of an alias at the
//! outermost `Field` or `Index`.

use super::{R, Rule, V};
use crate::bounds::Var;
use crate::ir::*;
use crate::paths::Path;
use crate::walk::{
    Child, Eval, Of, Part, PlaceRole, Role, Scope, block_children, expr_children, place_children, stmt_children,
    stmt_written,
};

/// What the walk meets of the flow of control (R-554), in its order: of the
/// children of a node, the arms, a loop, an `Exits`; past a node, a way out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Event {
    /// Before the first of the arms of a node; `skip`: a path may take none
    /// (the right operand of a `Logic`).
    Arms {
        skip: bool,
    },
    /// Before an arm, and after it.
    Arm,
    Armed,
    /// Past the arms.
    Joined,
    /// Before the condition of a loop (of a `for`, its body); `literal`: it is
    /// `true`, which leaves none.
    Loop {
        literal: bool,
    },
    /// Before the body of the loop.
    Body,
    /// Past the loop.
    Looped,
    /// Before the arms of an `Exits`, walked in order, and past them.
    Exits,
    Exited,
    /// No path goes on: past a `Return` (its value walked) or a `Panic`.
    Stop,
    Jump(Jump),
}

/// A jump: no path goes on past it, but to what it leaves or goes on with:
/// of a loop, its number among the loops around, the outermost 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Jump {
    Break(usize),
    Continue(usize),
    Leave,
}

impl<'a> V<'a> {
    /// What the walk meets of the flow of control, to the rules that keep a
    /// state of it, past the loops around kept ([`V::target`]).
    fn event(&mut self, e: Event) -> R<()> {
        match e {
            Event::Loop { .. } => self.loops.push(false),
            Event::Body => self.loops.last_mut().into_iter().for_each(|b| *b = true),
            Event::Looped => _ = self.loops.pop(),
            _ => {}
        }
        self.alias_event(e)
    }

    /// V-07: the loop a `break` or a `continue` past `n` bodies of loops
    /// leaves, by its number: of the loops around whose body is walked, the
    /// `n + 1`-th from the innermost. The condition of a loop is out of its
    /// body, and of the loop around (§7).
    fn target(&self, n: u32) -> R<usize> {
        let mut bodies = self.loops.iter().enumerate().rev().filter(|&(_, &body)| body);
        bodies.nth(n as usize).map(|(t, _)| t).ok_or_else(|| self.err(Rule::V07, "break / continue outside a loop"))
    }

    /// The parts of `b`, in order: its statements, then its value, which
    /// goes where the value of `b` goes when `dest`. A block is no `inout`
    /// argument (V-05), so its value is read. Its last statement is at the
    /// end of an arm of an `Exits` when it is (`V::end`) and has no value.
    pub(super) fn block(&mut self, b: &'a Block, dest: bool) -> R<()> {
        let (mut r, end, mut n) = (Ok(()), std::mem::take(&mut self.end), b.stmts.len());
        block_children(b, Role::Read, &mut |p| {
            if r.is_ok() {
                r = match p {
                    Part::Stmt(s) => {
                        n -= 1;
                        self.end = end && n == 0 && b.value.is_none();
                        self.stmt(s)
                    }
                    Part::Value(v, role) => {
                        self.stand(Of::Block, dest, &Child::Expr(v, Eval::Always, role)).and_then(|t| {
                            let r = self.expr(v);
                            self.stood(t);
                            r
                        })
                    }
                }
            }
        });
        r
    }

    /// A statement or an expression is the position of the errors in it
    /// but in its parts.
    pub(super) fn stmt(&mut self, s: &'a Stmt) -> R<()> {
        let outer = self.at.replace(s.span);
        let (var, begun) = (self.env.variable(&s.kind), self.stmt_begin(s));
        self.children(Of::Stmt(s), false, |each| stmt_children(s, each), var)?;
        self.stmt_here(s)?;
        let way = match s.kind.way() {
            None => None,
            Some(Way::Return) => Some(Event::Stop),
            Some(Way::Break(n)) => Some(Event::Jump(Jump::Break(self.target(n)?))),
            Some(Way::Continue(n)) => Some(Event::Jump(Jump::Continue(self.target(n)?))),
            Some(Way::Leave) => Some(Event::Jump(Jump::Leave)),
        };
        way.map_or(Ok(()), |e| self.event(e))?;
        self.stmt_end(s, begun)?;
        if let StmtKind::Alias(l, p) = &s.kind {
            self.define(*l, true)?;
            if std::mem::replace(&mut self.named[l.0 as usize], true) {
                return Err(self.err(Rule::V21, format!("a second `Alias` of the alias {}", l.0)));
            }
            self.alias_named(*l, p);
        }
        if let Some(p) = stmt_written(s) {
            self.alias_assigned(p)?;
        }
        if let StmtKind::Let(l, e) = &s.kind {
            self.unwritten(*l)?;
            self.define(*l, false)?;
            self.lets[l.0 as usize] = true;
            self.env.define(*l, e);
        }
        self.at = outer;
        Ok(())
    }

    /// The `inout` arguments of `e` write their places once all its
    /// children are evaluated (V-21).
    pub(super) fn expr(&mut self, e: &'a Expr) -> R<()> {
        let (outer, mark, here, form) =
            (self.at.replace(e.span), self.aliased.mark(), self.normal.here, self.expr_begin(e));
        // A link of a step (`paths::link`): a view's adds none.
        if let Some(Some(_)) = crate::paths::link(e) {
            self.alias_chain(|t| Path::of_expr(t, e));
        }
        self.children(Of::Expr(e), here.1, |each| expr_children(e, each), None)?;
        self.expr_here(e)?;
        if let ExprKind::Panic { .. } = e.kind {
            self.event(Event::Stop)?;
        }
        self.expr_end(e, here, form)?;
        if let ExprKind::Local(l) = e.kind {
            self.alias_used(l)?;
        }
        self.alias_call(e);
        self.alias_written(mark)?;
        self.at = outer;
        Ok(())
    }

    fn place(&mut self, p: &'a Place, role: PlaceRole) -> R<()> {
        if let Place::Field(..) | Place::Index(..) | Place::Payload(..) = p {
            self.alias_chain(|t| Some(Path::of_place(t, p)));
        }
        self.children(Of::Place, false, |each| place_children(p, role, each), None)?;
        self.place_here(p, role)?;
        self.place_end(p)?;
        match p {
            Place::Local(l) => self.alias_used(*l),
            Place::Field(..) | Place::Index(..) | Place::Payload(..) => Ok(()),
        }
    }

    /// The children `list` gives, in order, each in its context
    /// ([`V::child`]), up to the first error, with the events of the flow
    /// of control ([`Event`]): the children evaluated once or not at all are
    /// arms, but those of an `Exits`, which are walked in order; the
    /// children of a loop are in it, the last its body. The children are of
    /// `of`, whose value goes where its parent's does when `dest`.
    fn children(
        &mut self,
        of: Of<'a>,
        dest: bool,
        list: impl FnOnce(&mut dyn FnMut(Child<'a>)),
        var: Option<Var>,
    ) -> R<()> {
        let exits = matches!(of, Of::Stmt(Stmt { kind: StmtKind::Exits(_), .. }));
        let literal = matches!(of, Of::Stmt(Stmt { kind: StmtKind::While(c, _), .. }) if matches!(c.kind, ExprKind::Lit(Lit::Bool(true))));
        let skip = matches!(of, Of::Expr(Expr { kind: ExprKind::Logic { .. }, .. }));
        let (mut r, mut arms, mut looped) = (Ok(()), false, false);
        if exits {
            self.event(Event::Exits)?;
        }
        let mut each = |c: Child<'a>| -> R<()> {
            let eval = match c {
                Child::Expr(_, eval, _) | Child::Block(_, _, eval) => eval,
                Child::Place(..) => Eval::Always,
            };
            let arm = eval == Eval::Conditional && !exits;
            if arm && !std::mem::replace(&mut arms, true) {
                self.event(Event::Arms { skip })?;
            }
            if !arm && std::mem::take(&mut arms) {
                self.event(Event::Joined)?;
            }
            if eval == Eval::Loop && !std::mem::replace(&mut looped, true) {
                self.event(Event::Loop { literal })?;
            }
            match (arm, eval, c) {
                (true, ..) => self.event(Event::Arm)?,
                (_, Eval::Loop, Child::Block(..)) => self.event(Event::Body)?,
                _ => {}
            }
            self.child(of, dest, c, var)?;
            if arm { self.event(Event::Armed) } else { Ok(()) }
        };
        list(&mut |c| {
            if r.is_ok() {
                r = each(c);
            }
        });
        r?;
        for (open, e) in [(arms, Event::Joined), (looped, Event::Looped), (exits, Event::Exited)] {
            if open {
                self.event(e)?;
            }
        }
        Ok(())
    }

    /// A child in its context. The names defined in a block a backend opens
    /// or in a child not always evaluated (the right operand of a `Logic`,
    /// the condition of a `While`, a value a panic shows) are not seen past
    /// it; a block expression closes no name, as it ends no life (V-04).
    /// The body of a loop is in that loop; its condition is in the loop
    /// around it if any, as its source is for a `for` (§7, V-07). `var`, the
    /// variable of a `ForRange`, is defined in its body, with its interval,
    /// the sample loop of a `process` (V-25).
    fn child(&mut self, of: Of<'a>, dest: bool, c: Child<'a>, var: Option<Var>) -> R<()> {
        let (mark, outer, stood) = (self.undo.len(), (self.known, self.end), self.stand(of, dest, &c)?);
        let closes = match c {
            Child::Expr(x, eval, role) => {
                self.expr(x)?;
                if role == Role::Inout {
                    self.inout(x)?;
                }
                eval != Eval::Always
            }
            Child::Block(b, scope, eval) => {
                // V-07: at the end of an arm of an `Exits`, an arm, and a block of an `If` that is.
                self.end = match of {
                    Of::Stmt(s) => {
                        matches!(s.kind, StmtKind::Exits(_)) || self.end && matches!(s.kind, StmtKind::If(..))
                    }
                    Of::Expr(_) | Of::Place | Of::Block => false,
                };
                let saved = match var {
                    Some(v) => {
                        self.ends(of, true)?;
                        self.unwritten(v.local)?;
                        self.define(v.local, false)?;
                        self.known |= self.process;
                        self.env.enter(v)
                    }
                    None => None,
                };
                self.block(b, self.normal.here.1)?;
                self.env.leave(saved);
                if var.is_some() {
                    self.ends(of, false)?;
                }
                scope == Scope::Opens || eval != Eval::Always
            }
            Child::Place(p, role) => {
                self.place(p, role)?;
                false
            }
        };
        if closes {
            for l in self.undo.drain(mark..) {
                self.visible[l.0 as usize] = false;
            }
        }
        (self.known, self.end) = outer;
        self.stood(stood);
        Ok(())
    }

    /// A local `how` (read, written) is seen where it is (V-04).
    pub(super) fn read_local(&self, l: LocalId, how: &str) -> R<CTy> {
        let t = self.local_ty(l)?;
        if !self.visible[l.0 as usize] {
            let name = &self.f.unwrap().locals[l.0 as usize].name;
            return Err(self.err(Rule::V04, format!("local `{name}` {how} before definition")));
        }
        Ok(t)
    }

    /// A parameter, a `let`, the variable of a `for`, or `by_alias` an
    /// `Alias`: seen from here to the end of its scope; a second definition
    /// of a local seen changes nothing. An alias is defined by an `Alias`
    /// alone, and other locals by the others (V-21).
    pub(super) fn define(&mut self, l: LocalId, by_alias: bool) -> R<()> {
        self.local_ty(l)?;
        if self.alias_kind(l).is_some() != by_alias {
            return Err(self.err(Rule::V21, format!("local {} of an alias and its definition differ", l.0)));
        }
        if !std::mem::replace(&mut self.visible[l.0 as usize], true) {
            self.undo.push(l);
        }
        Ok(())
    }

    /// V-05: the root of a place written is no borrowed parameter. A write
    /// through a view (`let v = xs.slice(…)`, then `v[0] = …`) has the view
    /// as its root: the verifier leaves it to sema. Through an alias, its
    /// place is written (`alias::resolve`): an alias written through is one
    /// of `write` (V-21).
    pub(super) fn writable(&self, root: LocalId) -> R<()> {
        if self.alias_kind(root) == Some(false) {
            return Err(self.err(Rule::V21, format!("a write through the alias {} not written through", root.0)));
        }
        let root = crate::alias::resolve(&self.aliases, &Place::Local(root)).root();
        self.unwritten(root)?;
        let Some(f) = self.f.filter(|f| f.params.iter().any(|p| p.local == root && p.mode == Mode::Borrow)) else {
            return Ok(());
        };
        let name = &f.locals[root.0 as usize].name;
        Err(self.err(Rule::V05, format!("write to the borrowed parameter `{name}`")))
    }

    /// The places an `inout` argument writes: writable (V-05), and no field
    /// below a length (V-26: the callee could write any value to it). That
    /// it is of the forms that write places is its parent's check.
    fn inout(&self, x: &Expr) -> R<()> {
        let mut r = Ok(());
        crate::alias::written(&self.aliases, x, &mut |p| {
            if let (Ok(()), Some(l)) = (&r, p.place_root()) {
                r = self.writable(l)
            }
            if let (Ok(()), ExprKind::Field { base, index }) = (&r, &p.kind)
                && self.env.below(base.ty, *index).is_some()
            {
                r = Err(self.err(Rule::V26, format!("an `inout` argument of the field {index} below a length")));
            }
        });
        r
    }

    /// V-26: a value `v` written to the field `i` of a value of `base`
    /// below a length is proved below it; `Zeroed` is 0 (W8-07 proves that
    /// a field is written before it is read). So every value of the type
    /// has it below its length, which its reads assume (V-25): of a struct
    /// literal or a write of the field, here; of a copy of another value, of
    /// that one; of a callee given it `inout`, of the writes of the callee.
    pub(super) fn below(&self, base: CTy, i: u32, v: &Expr) -> R<()> {
        let Some(n) = self.env.below(base, i) else { return Ok(()) };
        let hi = match v.kind {
            ExprKind::Zeroed => Some(0),
            _ => self.env.interval(v).map(|iv| iv.hi),
        };
        if hi.is_some_and(|hi| hi < u64::from(n)) {
            return Ok(());
        }
        Err(self.err(Rule::V26, format!("a value not proved below {n} written to the field {i} below it")))
    }

    /// Of an alias, whether it is written through (`LocalKind::Alias`).
    pub(super) fn alias_kind(&self, l: LocalId) -> Option<bool> {
        match self.f?.locals.get(l.0 as usize)?.kind {
            LocalKind::Alias { write } => Some(write),
            LocalKind::Value | LocalKind::Unowned => None,
        }
    }

    /// V-28 and V-24: the variable of a `for`, and a local an end of one
    /// in the normal form, are not written in its body: no assignment,
    /// `inout` argument, `let` or `for` has it as its root.
    fn unwritten(&self, l: LocalId) -> R<()> {
        if self.env.looped(l) {
            return Err(self.err(Rule::V28, format!("the variable {} of a `for` written in its body", l.0)));
        }
        if self.ends.get(l.0 as usize).is_some_and(|&n| n > 0) {
            return Err(self.err(Rule::V24, format!("the local {} of an end of a `for` written in its body", l.0)));
        }
        Ok(())
    }

    /// V-24: of `of`, a `ForRange` in the normal form, each end is one
    /// `effects::end` keeps, of a local of a value; as its body is walked
    /// (`enter`), its locals are marked, for [`V::unwritten`].
    fn ends(&mut self, of: Of<'a>, enter: bool) -> R<()> {
        let Of::Stmt(Stmt { kind: StmtKind::ForRange { lo, hi, .. }, .. }) = of else { return Ok(()) };
        if !self.normal.on {
            return Ok(());
        }
        for e in [lo, hi] {
            if !crate::effects::end(e, |l| self.alias_kind(l).is_none()) {
                return Err(self.err(Rule::V24, "an end of a `for` not a literal, a constant or a local of a value"));
            }
            if let ExprKind::Local(l) = e.kind
                && let Some(n) = self.ends.get_mut(l.0 as usize)
            {
                *n = if enter { *n + 1 } else { *n - 1 };
            }
        }
        Ok(())
    }

    /// V-25 (S-196, §9.2): an index `index` of `base` known in range is in
    /// the sample loop of a `process`, or proved below its length.
    pub(super) fn known(&self, index: &Expr, base: CTy) -> R<()> {
        if !self.known && !self.env.proved(index, base) {
            let msg = "an index known in range outside the sample loop of `process` and not proved in range";
            return Err(self.err(Rule::V25, msg));
        }
        Ok(())
    }
}
