//! The walk of the verifier on the list of the children (`walk.rs`): the
//! children of a node in evaluation order, then the node where it is
//! ([`V::stmt_here`], [`V::expr_here`]; an error in a part is found before
//! one of its parent). The context a node is checked in, the locals seen
//! (V-04), the end of an arm of an `Exits` (V-07), the sample
//! loop of a `process` and what is known of the locals (V-25, V-28),
//! changes in [`V::stmt`], [`V::block`] and [`V::child`] only. What the walk
//! meets of the flow of control is said in one place ([`Event`]), with the
//! loop a jump leaves (V-07, [`V::target`]), and whether a path reaches the
//! node ([`Reach`]), to the rules that keep a state of it (V-21,
//! `aliased.rs`; V-11, `owned.rs`), with the place of a use of an alias at
//! the outermost `Field` or `Index`; V-11 is told the reads, the outermost
//! places, the `Let`s, the scopes that close and the ways out too, and the
//! arms, the payloads read, the `inout` arguments and the `Drop` of an
//! overwrite (the facts of the tags, W8-04 U6-1).

use super::{R, Rule, SampleLoop, V, build, normal};
use crate::bounds::{Base, Unbounded, Var};
use crate::ir::*;
use crate::paths::Path;
use crate::walk::{
    Child, Eval, Of, Part, PlaceRole, Role, Scope, Stand, block_children, expr_children, expr_written, place_children,
    stmt_children, stmt_written,
};
use onsa_diag::Span;
use std::rc::Rc;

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
    /// `true`, which leaves none; `var`: of a `for`, its variable; `at`: the
    /// address of its statement (`walk::loop_at`).
    Loop {
        literal: bool,
        var: Option<LocalId>,
        at: usize,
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

/// Whether a path reaches the node being walked (R-554), the one reading of
/// it of the rules that keep a state (V-21, V-11; D-15), which runs in every
/// function, O(1) by event. No path reaches past a `Return`, a `Panic`, a
/// `Break`, a `Continue` or a `Leave`; past the arms of a node, one reaches
/// if one reached an arm and ended it, or the arms may be skipped (`skip`);
/// past a loop, if one left by its condition (not the literal `true`) or a
/// `break` of it; past an `Exits`, if one fell through its last arm or left
/// by a `Leave`. Of the code no path reaches, a jump reaches nothing.
#[derive(Default)]
pub(super) struct Reach {
    /// No path reaches the node; `was`: none reached it before the last event.
    pub(super) dead: bool,
    pub(super) was: bool,
    /// The arms around: none reached them, they may be skipped, one is ended.
    arms: Vec<(bool, bool, bool)>,
    /// The loops around, the innermost last (V-07, [`V::target`]).
    loops: Vec<Looping>,
    /// The `Exits` around: whether a `Leave` of it is reached.
    exits: Vec<bool>,
}

/// A loop: its body is walked, its condition is the literal `true`, a path
/// leaves by its condition, by a `break` of it.
#[derive(Default)]
struct Looping {
    body: bool,
    literal: bool,
    cond: bool,
    brk: bool,
}

impl Reach {
    fn step(&mut self, e: Event) {
        self.was = self.dead;
        match e {
            Event::Arms { skip } => self.arms.push((self.dead, skip, false)),
            Event::Arm => self.dead = self.arms.last().is_some_and(|a| a.0),
            Event::Armed => {
                if let Some(a) = self.arms.last_mut().filter(|_| !self.was) {
                    a.2 = true;
                }
            }
            Event::Joined => {
                let (dead, skip, live) = self.arms.pop().unwrap_or_default();
                self.dead = dead || !live && !skip;
            }
            Event::Loop { literal, .. } => self.loops.push(Looping { literal, ..Looping::default() }),
            Event::Body => {
                if let Some(l) = self.loops.last_mut() {
                    (l.body, l.cond) = (true, !self.dead && !l.literal);
                }
            }
            Event::Looped => self.dead = !self.loops.pop().is_some_and(|l| l.cond || l.brk),
            Event::Exits => self.exits.push(false),
            Event::Exited => {
                let left = self.exits.pop().unwrap_or_default();
                self.dead = self.was && !left;
            }
            Event::Stop => self.dead = true,
            Event::Jump(j) => {
                match j {
                    Jump::Leave => self.exits.last_mut().filter(|_| !self.was).into_iter().for_each(|x| *x = true),
                    Jump::Break(t) => {
                        self.loops.get_mut(t).filter(|_| !self.was).into_iter().for_each(|l| l.brk = true)
                    }
                    Jump::Continue(_) => {}
                }
                self.dead = true;
            }
        }
    }

    /// At [`Event::Body`] and past it: a path leaves the innermost loop by its condition.
    pub(super) fn leaves(&self) -> bool {
        self.loops.last().is_some_and(|l| l.cond)
    }

    /// The loops around the node, how many.
    pub(super) fn depth(&self) -> usize {
        self.loops.len()
    }
}

/// Each list from walk.rs is pushed in reverse so the next part is on top.
/// A frame belongs to one list of children, across all its Child/After pairs.
#[derive(Default)]
struct Stack<'a> {
    steps: Vec<Step<'a>>,
    frames: Vec<Frame<'a>>,
}

struct Frame<'a> {
    finish: Finish<'a>,
    of: Of<'a>,
    dest: bool,
    var: Option<Var>,
    env: crate::bounds::Frame,
    exits: bool,
    arms: bool,
    looped: bool,
    k: usize,
}

enum Step<'a> {
    Stmt(&'a Stmt, bool, bool),
    Value(&'a Expr, Role, bool),
    Stood(normal::Saved),
    CloseBlock,
    Child(Child<'a>),
    LeaveBlock(u32, Option<crate::bounds::Saved>),
    After(Child<'a>, Context),
    Close,
}

/// Keep the node's saved state once per open frame, out of the list
/// of its (possibly many) children.
enum Finish<'a> {
    Stmt(&'a Stmt, Statement),
    Expr(&'a Expr, Expression),
    Place(&'a Place, PlaceRole),
}

struct Context {
    mark: usize,
    outer: (Option<SampleLoop>, bool),
    stood: normal::Saved,
    taking: bool,
}

struct Statement {
    outer: Option<Span>,
    begun: normal::Begun,
    out: Option<LocalId>,
    outer_pair: bool,
    init: bool,
}

struct Expression {
    outer: Option<Span>,
    mark: usize,
    here: (Stand, bool),
    form: Option<normal::Mark>,
    elem: (Option<LocalId>, Option<Rc<(usize, Path)>>),
    built: build::Entered,
    init: bool,
    calling: usize,
}

impl<'a> V<'a> {
    pub(super) fn block(&mut self, b: &'a Block, dest: bool) -> R<()> {
        let mut stack = Stack::default();
        self.start_block(&mut stack, b, dest);
        self.run(stack)
    }

    pub(super) fn expr(&mut self, e: &'a Expr) -> R<()> {
        let mut stack = Stack::default();
        self.start_expr(&mut stack, e)?;
        self.run(stack)
    }

    /// On the first error the walk ends with the error at the current node.
    fn run(&mut self, mut stack: Stack<'a>) -> R<()> {
        while let Some(step) = stack.steps.pop() {
            match step {
                Step::Stmt(s, pair, end) => {
                    self.end = end;
                    self.stmt(&mut stack, s, pair)?;
                }
                Step::Value(v, role, dest) => {
                    let saved = self.stand(Of::Block, dest, &Child::Expr(v, Eval::Always, role))?;
                    stack.steps.push(Step::Stood(saved));
                    self.start_expr(&mut stack, v)?;
                }
                Step::Stood(saved) => self.stood(saved),
                Step::CloseBlock => {
                    if self.homes.blocks.pop().is_some_and(|b| b.windows > 0) {
                        return Err(self.err(Rule::V38, "block exit with open home window"));
                    }
                }
                Step::Child(c) => self.child(&mut stack, c)?,
                Step::LeaveBlock(opens, saved) => {
                    self.opens -= opens;
                    self.env.leave(saved);
                    let f = stack.frames.last().unwrap();
                    if f.var.is_some() {
                        self.ends(f.of, false)?;
                    }
                }
                Step::After(c, ctx) => self.after(stack.frames.last_mut().unwrap(), c, ctx)?,
                Step::Close => self.close(stack.frames.pop().unwrap())?,
            }
        }
        Ok(())
    }

    fn finish(&mut self, finish: Finish<'a>) -> R<()> {
        match finish {
            Finish::Stmt(s, state) => self.end_stmt(s, state),
            Finish::Expr(e, state) => self.end_expr(e, state),
            Finish::Place(p, role) => self.end_place(p, role),
        }
    }

    /// What the walk meets of the flow of control, to the rules that keep a
    /// state of it, past the loops around kept ([`V::target`]). [`Reach`]
    /// steps first, then the readers run: of `Armed` and `Jump`, they read
    /// the reach before the event (`was`), of `Joined`, `Looped` and
    /// `Exited` the reach past it (`dead`) and, of the end of the last arm
    /// or of the body, before it (`was`). The loops a reader keeps are
    /// those of the reach, by the same number (a jump's [`Jump`]): a reader
    /// that keeps no state of a function (V-21 of one of no alias, V-11 of
    /// one of no owned local) leaves out each event of it, or none.
    fn event(&mut self, e: Event) -> R<()> {
        self.reach.step(e);
        if let Event::Jump(j) = e {
            self.home_jump(Some(j), self.reach.exits.len())?;
        }
        self.alias_event(e)?;
        self.owned_event(e)
    }

    /// V-36: no way out of the body of the innermost `Build` around
    /// ([`super::build::Built::wall`]): no `Return`, no jump to it or a loop
    /// around it (a `Leave` of an `Exits` around it is no end of an arm, V-07).
    fn build_way(&self, w: Way) -> R<()> {
        let Some(loops) = self.built.wall else { return Ok(()) };
        let out = match w {
            Way::Return => true,
            Way::Break(n) | Way::Continue(n) => self.target(n)? <= loops,
            Way::Leave => false,
        };
        if out {
            return Err(self.err(Rule::V36, format!("{w:?} out of the body of a `Build`")));
        }
        Ok(())
    }

    /// V-07: the loop a `break` or a `continue` past `n` bodies of loops
    /// leaves, by its number: of the loops around whose body is walked, the
    /// `n + 1`-th from the innermost. The condition of a loop is out of its
    /// body, and of the loop around (§7).
    fn target(&self, n: u32) -> R<usize> {
        let mut bodies = self.reach.loops.iter().enumerate().rev().filter(|&(_, l)| l.body);
        bodies.nth(n as usize).map(|(t, _)| t).ok_or_else(|| self.err(Rule::V07, "break / continue outside a loop"))
    }

    /// The parts of `b`, in order: its statements, then its value, which
    /// goes where the value of `b` goes when `dest`. A block is no `inout`
    /// argument (V-05), so its value is read. Its last statement is at the
    /// end of an arm of an `Exits` when it is (`V::end`) and has no value.
    fn start_block(&mut self, stack: &mut Stack<'a>, b: &'a Block, dest: bool) {
        let end = std::mem::take(&mut self.end) && b.value.is_none();
        if self.homes.on() {
            self.homes.blocks.push(super::homes::HomeBlock {
                loops: self.reach.depth(),
                exits: self.reach.exits.len(),
                windows: 0,
                block: b,
            });
        }
        stack.steps.push(Step::CloseBlock);
        let base = stack.steps.len();
        block_children(b, Role::Read, &mut |p| {
            let i = stack.steps.len() - base;
            stack.steps.push(match p {
                Part::Stmt(s) => Step::Stmt(s, crate::walk::overwritten(&b.stmts, i), end && i + 1 == b.stmts.len()),
                Part::Value(v, role) => Step::Value(v, role, dest),
            });
        });
        stack.steps[base..].reverse();
    }

    /// A statement or an expression is the position of the errors in it
    /// but in its parts. `pair`: `s` is the `Drop` of an overwrite (V-11).
    fn stmt(&mut self, stack: &mut Stack<'a>, s: &'a Stmt, pair: bool) -> R<()> {
        let outer = self.at.replace(s.span);
        self.home_stmt(s)?;
        let (var, begun) = (self.env.variable(Of::Stmt(s)), self.stmt_begin(s));
        // V-04: a `hoisted` local is dropped if live out of the scope of its
        // `let` too (W8-04 U4-2, a temporary of an arm), nor read nor written there.
        let out = match &s.kind {
            StmtKind::Drop { place: Place::Local(l), when: DropWhen::IfLive, .. } => {
                Some(*l).filter(|l| !self.visible[l.0 as usize] && self.f.is_some_and(|f| f.hoisted.contains(l)))
            }
            _ => None,
        };
        out.iter().for_each(|l| self.visible[l.0 as usize] = true);
        let outer_pair = self.owned_pair(pair);
        let init = std::mem::replace(&mut self.init, matches!(s.kind, StmtKind::Let(..)));
        let finish = Finish::Stmt(s, Statement { outer, begun, out, outer_pair, init });
        self.children(stack, Of::Stmt(s), false, |each| stmt_children(s, each), var, finish)
    }

    fn end_stmt(&mut self, s: &'a Stmt, state: Statement) -> R<()> {
        let Statement { outer, begun, out, outer_pair, init } = state;
        self.init = init;
        self.owned_pair(outer_pair);
        out.iter().for_each(|l| self.visible[l.0 as usize] = false);
        self.stmt_here(s)?;
        s.kind.way().map_or(Ok(()), |w| self.build_way(w))?;
        let way = match s.kind.way() {
            None => None,
            Some(Way::Return) => {
                self.home_jump(None, 0)?;
                self.owned_exit()?;
                Some(Event::Stop)
            }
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
        if let StmtKind::Assign(p, _) = &s.kind {
            self.owned_place(Of::Stmt(s), p, PlaceRole::Write)?;
            self.alias_chain(|t| Some(Path::of_place(t, p)));
            self.alias_used(p.root(), true, false)?;
        }
        // With homes each assignment tail records its non-copy writes.
        if let Some(p) = stmt_written(s)
            && !(self.homes.on() && matches!(s.kind, StmtKind::Assign(..)))
        {
            self.alias_assigned(p)?;
        }
        if let StmtKind::Let(l, e) = &s.kind {
            self.home_let(*l)?;
            self.unwritten(*l)?;
            self.define(*l, false)?;
            self.lets[l.0 as usize] = Some(self.opens);
            self.owned_let(*l, e)?;
        }
        self.env.define(s);
        self.owned_writes(Of::Stmt(s), None);
        self.pick_writes(Of::Stmt(s), None)?;
        self.at = outer;
        Ok(())
    }

    /// The `inout` arguments of `e` and its `move` arguments that are
    /// `Move`s write their places once all its children are evaluated (V-21).
    fn start_expr(&mut self, stack: &mut Stack<'a>, e: &'a Expr) -> R<()> {
        let (outer, mark, here, form) =
            (self.at.replace(e.span), self.aliased.mark(), self.normal.here, self.expr_begin(e));
        // A link of a step (`paths::link`): a view's adds none.
        if let Some(Some(_)) = crate::paths::link(e) {
            self.alias_chain(|t| Path::of_expr(t, e));
        }
        let (elem, built, init) = (self.owned_elem(e), self.build_enter(e)?, std::mem::take(&mut self.init));
        let calling = self.alias_calling(e);
        let finish = Finish::Expr(e, Expression { outer, mark, here, form, elem, built, init, calling });
        self.children(stack, Of::Expr(e), here.1, |each| expr_children(e, each), None, finish)
    }

    fn end_expr(&mut self, e: &'a Expr, state: Expression) -> R<()> {
        let Expression { outer, mark, here, form, elem, built, init, calling } = state;
        self.alias_uncalled(calling);
        self.build_leave(built);
        self.owned_unelem(elem);
        self.init = init;
        self.expr_here(e)?;
        if let ExprKind::Panic { .. } = e.kind {
            self.event(Event::Stop)?;
        }
        self.expr_end(e, here, form)?;
        match e.kind {
            ExprKind::Local(l) => {
                let saved = self.homes.saved_base.is_some_and(|base| std::ptr::eq(base, e));
                self.alias_used(l, true, saved)?;
                self.owned_read(e, l)?;
            }
            ExprKind::Payload { .. } => {
                if let Some(path) = Path::of_expr(self.aliases, e).and_then(Path::one) {
                    self.owned_implied(&path);
                }
            }
            _ => {}
        }
        if let Some(p) = expr_written(e) {
            self.alias_moved(e, p)?;
        }
        self.home_call(e)?;
        self.alias_call(e);
        self.alias_written(mark)?;
        self.home_tail(e)?;
        self.at = outer;
        Ok(())
    }

    fn place(&mut self, stack: &mut Stack<'a>, p: &'a Place, role: PlaceRole) -> R<()> {
        if let Place::Field(..) | Place::Index(..) | Place::Payload(..) = p {
            self.alias_chain(|t| Some(Path::of_place(t, p)));
        }
        let finish = Finish::Place(p, role);
        self.children(stack, Of::Place, false, |each| place_children(p, role, each), None, finish)
    }

    fn end_place(&mut self, p: &'a Place, role: PlaceRole) -> R<()> {
        self.place_here(p, role)?;
        self.place_end(p)?;
        match p {
            Place::Local(l) => self.alias_used(*l, role != PlaceRole::Write, false),
            Place::Field(..) | Place::Index(..) | Place::Payload(..) | Place::Pick { .. } => Ok(()),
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
        stack: &mut Stack<'a>,
        of: Of<'a>,
        dest: bool,
        list: impl FnOnce(&mut dyn FnMut(Child<'a>)),
        var: Option<Var>,
        finish: Finish<'a>,
    ) -> R<()> {
        let exits = matches!(of, Of::Expr(Expr { kind: ExprKind::Exits { .. }, .. }));
        if exits {
            self.event(Event::Exits)?;
        }
        let env = self.env.open(of);
        let base = stack.steps.len();
        list(&mut |c| stack.steps.push(Step::Child(c)));
        // No frame for a leaf. Even an empty Exits has its own events and V-34.
        if stack.steps.len() == base && !exits {
            self.env.close(env, of);
            return self.finish(finish);
        }
        stack.frames.push(Frame { finish, of, dest, var, env, exits, arms: false, looped: false, k: 0 });
        stack.steps.push(Step::Close);
        stack.steps[base..].reverse();
        Ok(())
    }

    fn close(&mut self, frame: Frame<'a>) -> R<()> {
        let Frame { finish, of, env: fr, exits, arms, looped, .. } = frame;
        self.env.close(fr, of);
        // V-34: of an `Exits` of a value, no path reaches the end of its last arm.
        if exits && !self.reach.dead && matches!(of, Of::Expr(x) if x.ty != Types::UNIT) {
            return Err(self.err(Rule::V34, "a path falls through the last arm of an `Exits` of a value"));
        }
        for (open, e) in [(arms, Event::Joined), (looped, Event::Looped), (exits, Event::Exited)] {
            if open {
                self.event(e)?;
            }
        }
        self.finish(finish)
    }

    /// A child in its context. The names defined in a block a backend opens
    /// or in a child not always evaluated (the right operand of a `Logic`,
    /// the condition of a `While`, a value a panic shows) are not seen past
    /// it; a block expression closes no name, as it ends no life (V-04).
    /// The body of a loop is in that loop; its condition is in the loop
    /// around it if any, as its source is for a `for` (§7, V-07). `var`, the
    /// variable of a `ForRange`, is defined in its body, with its interval,
    /// the sample loop of a `process` (V-25).
    fn child(&mut self, stack: &mut Stack<'a>, c: Child<'a>) -> R<()> {
        let f = stack.frames.last_mut().unwrap();
        let (of, dest, var) = (f.of, f.dest, f.var);
        let eval = c.eval();
        let arm = eval == Eval::Conditional && !f.exits;
        if arm && !std::mem::replace(&mut f.arms, true) {
            let skip = matches!(of, Of::Expr(Expr { kind: ExprKind::Logic { .. }, .. }));
            self.event(Event::Arms { skip })?;
        }
        if !arm && std::mem::take(&mut f.arms) {
            self.event(Event::Joined)?;
        }
        if eval == Eval::Loop && !std::mem::replace(&mut f.looped, true) {
            let literal = matches!(of, Of::Stmt(Stmt { kind: StmtKind::While(c, _), .. }) if matches!(c.kind, ExprKind::Lit(Lit::Bool(true))));
            let at = crate::walk::loop_at(of);
            self.event(Event::Loop { literal, var: var.map(|v| v.local), at })?;
        }
        match (arm, eval, c) {
            (true, ..) => {
                self.event(Event::Arm)?;
                self.owned_arm(of, f.k);
                f.k += 1;
            }
            (_, Eval::Loop, Child::Block(..)) => self.event(Event::Body)?,
            _ => {}
        }
        self.env.child(&mut f.env, &c);
        let (mark, outer, stood) = (self.undo.len(), (self.known, self.end), self.stand(of, dest, &c)?);
        let taking = self.owned_taking(of, &c);
        stack.steps.push(Step::After(c, Context { mark, outer, stood, taking }));
        match c {
            Child::Expr(x, ..) => self.start_expr(stack, x)?,
            Child::Block(b, scope, _) => {
                // V-07: at the end of an arm of an `Exits`, an arm, and a block of an `If` that is.
                self.end = match of {
                    Of::Expr(x) => matches!(x.kind, ExprKind::Exits { .. }),
                    Of::Stmt(s) => self.end && matches!(s.kind, StmtKind::If(..)),
                    Of::Place | Of::Block => false,
                };
                // V-25: a slow stage can emit in the outer sample loop,
                // before its ForRange. With event inputs, the ForRange of
                // segments already covers the whole interval.
                if matches!(of, Of::Stmt(Stmt { kind: StmtKind::While(..), .. }))
                    && !matches!(self.known, Some(SampleLoop::ForRange))
                {
                    let outer = self.opens == 0 && matches!(self.process, Some(SampleLoop::While));
                    self.known = outer.then_some(SampleLoop::While);
                }
                let saved = match var {
                    Some(v) => {
                        self.ends(of, true)?;
                        self.unwritten(v.local)?;
                        self.define(v.local, false)?;
                        self.known = self.process.map(|_| SampleLoop::ForRange);
                        self.env.enter(v)
                    }
                    None => None,
                };
                // V-32: the depth `lower::storage` counts a `let` at.
                let opens = u32::from(scope == Scope::Opens);
                self.opens += opens;
                stack.steps.push(Step::LeaveBlock(opens, saved));
                self.start_block(stack, b, self.normal.here.1);
            }
            Child::Place(p, role) => {
                self.pick_place(of, p, role)?;
                self.place(stack, p, role)?;
            }
        }
        Ok(())
    }

    fn after(&mut self, f: &mut Frame<'a>, c: Child<'a>, ctx: Context) -> R<()> {
        let Context { mark, outer, stood, taking } = ctx;
        let of = f.of;
        let closes = match c {
            Child::Expr(x, eval, role) => {
                if role == Role::Inout {
                    self.inout(x)?;
                }
                eval != Eval::Always
            }
            Child::Block(_, scope, eval) => scope == Scope::Opens || eval != Eval::Always,
            Child::Place(p, role) => {
                // An index needs its root now too. A field alone may be
                // written through a root restored by the value.
                if !matches!(of, Of::Place) && (role != PlaceRole::Write || p.indexed()) {
                    self.owned_place(of, p, role)?;
                }
                false
            }
        };
        if !self.m.facts.bulk.is_empty() {
            self.bulk_use(of, c)?;
        }
        self.owned_writes(of, Some(&c));
        self.pick_writes(of, Some(&c))?;
        if closes {
            self.owned_closed(mark)?;
            for l in self.undo.drain(mark..) {
                self.visible[l.0 as usize] = false;
            }
        }
        (self.known, self.end, self.owned.taking) = (outer.0, outer.1, taking);
        self.stood(stood);
        self.env.child_done(&mut f.env, &c);
        if f.arms { self.event(Event::Armed) } else { Ok(()) }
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
        self.build_defined(l)?;
        if self.alias_kind(l).is_some() != by_alias {
            return Err(self.err(Rule::V21, format!("local {} of an alias and its definition differ", l.0)));
        }
        if !std::mem::replace(&mut self.visible[l.0 as usize], true) {
            self.undo.push(l);
        }
        Ok(())
    }

    /// V-05: the root of a place written is no borrowed parameter (V-32: nor
    /// a local of a `Closure` type). A write through a view (`let v =
    /// xs.slice(…)`, then `v[0] = …`) has the view as its root: the verifier
    /// leaves it to sema. Through an alias, its place is written
    /// (`alias::resolve`): an alias written through is one of `write` (V-21).
    pub(super) fn writable(&self, root: LocalId) -> R<()> {
        if self.alias_kind(root) == Some(false) {
            return Err(self.err(Rule::V21, format!("a write through the alias {} not written through", root.0)));
        }
        let root = crate::alias::resolve(self.aliases, &Place::Local(root)).root();
        self.unwritten(root)?;
        self.closure_local(root, "written")?;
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
        crate::alias::written(self.aliases, x, &mut |p| {
            if let (Ok(()), Some(l)) = (&r, p.place_root()) {
                r = self.writable(l)
            }
        });
        r.and_then(|()| self.unbounded(Unbounded::Arg(x), "an `inout` argument of"))
    }

    /// V-26: `w` lets be written of any value no field below a length
    /// ([`crate::bounds::Env::unbounded`]): an `inout` argument, an alias written through
    /// (of an alt of a `Pick` too), as `what`.
    pub(super) fn unbounded(&self, w: Unbounded<'_>, what: &str) -> R<()> {
        let mut found = None;
        self.env.unbounded(self.f.map_or(&[], |f| &f.locals), w, &mut |base, i| {
            if found.is_none() && base.is_ok_and(|b| self.env.below(b, i).is_some()) {
                found = Some(i);
            }
        });
        let Some(i) = found else { return Ok(()) };
        Err(self.err(Rule::V26, format!("{what} the field {i} below a length")))
    }

    /// V-26: a value `v` written to the field `i` of a value of `base`
    /// below a length is proved below it. So every value of the type
    /// has it below its length, which its reads assume (V-25): of a struct
    /// literal or a write of the field, here; of a copy of another value, of
    /// that one; of a callee given it `inout`, of the writes of the callee.
    pub(super) fn below(&self, base: CTy, i: u32, v: &Expr) -> R<()> {
        let Some(n) = self.env.below(base, i) else { return Ok(()) };
        if self.env.within(v, crate::bounds::Iv::below(n)) {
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

    /// V-28 and V-24: the variable of a `for` or a `Build`, and a local an
    /// end of a `for` in the normal form, are not written in its body: no
    /// assignment, `inout` argument, `let` or `for` has it as its root.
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

    /// V-25 (S-196, §9.2): an index `index` of `base` (of the type `ty`) known in range is in
    /// the sample loop of a `process`, or proved below its length (of a
    /// span, of the local the base is).
    pub(super) fn known(&self, index: &Expr, ty: CTy, base: Base<'_>) -> R<()> {
        if self.known.is_none() && !self.env.proved(index, ty, base) {
            let msg = "an index known in range outside the sample loop of `process` and not proved in range";
            return Err(self.err(Rule::V25, msg));
        }
        Ok(())
    }
}
