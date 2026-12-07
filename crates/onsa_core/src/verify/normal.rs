//! The normal form of the order (W8-03, `Form::Normal`) on the one walk of
//! `scope.rs`: V-09, V-10, V-30, V-31 and V-13 of the value of an assignment.
//! Where each child stands is [`stand`]: a statement, the value of a block
//! and a child that stands `Own` begin a tree, whose nodes of effects are
//! counted together (V-10): a node `effects::own` does not call `Pure`, a
//! checked step of a place, and a form of statements that acts; an element
//! made apart (`Own`) of a literal comes after none of its tree. A form
//! acts when, in it, a node is of effects, a step is checked, a statement
//! loops or leaves, or a place is written that is not of a local a `Let` in
//! it declares first. The value of an assignment acts the same way, across
//! the trees of the elements made apart, and is counted once with its
//! place. The writes are kept while a form or an assignment is walked
//! (`writes::Seen`, the record the normalization reads too): of a call, by
//! the one door of what it writes (`Writes::call`, V-29), and the place of
//! a `Let` and of an assignment, read here; a place through a view or an
//! alias not named is of no known place (`writes::Known`). O(nodes); an assignment compares the places written
//! in its value with those its indices read.

use onsa_diag::Span;

use super::{Broken, R, Rule, V, VerifyError};
use crate::alias::Table;
use crate::effects::{self, Own};
use crate::ir::*;
use crate::paths::{self, Path};
use crate::walk::{Child, Eval, Of, PlaceRole, Shape, Stand, chain, read_as_place, shape, stand};
use crate::writes::{Known, Seen, SeenMark};

#[derive(Default)]
pub(super) struct Normal {
    /// The rules are checked: of a function in `Form::Normal`.
    pub(super) on: bool,
    /// How the next expression walked stands, and whether its value goes
    /// where its parent's goes.
    pub(super) here: (Stand, bool),
    /// Of the tree walked: its nodes of effects up to 2, the first, its name.
    count: u8,
    first: Option<Span>,
    unit: &'static str,
    /// The right operands of `Logic` and the values a panic shows around the node.
    rhs: u32,
    observed: u32,
    /// The effects met so far: of a form, whether it acts. The nodes of
    /// effects (a call that writes too), the checked steps, the statements
    /// that loop or leave; an assignment is in `seen`.
    events: u32,
    /// While a form or an assignment is walked, what is written and declared.
    seen: Seen,
    /// Of the locals, those of a known place.
    known: Known,
    /// Of the assignment walked, where it began, and where its value ends in `seen`.
    assign: Option<(Mark, usize)>,
    /// The errors, when they are collected (`normal_errors`).
    pub(super) found: Option<Vec<Broken>>,
}

/// Where a form or an assignment began: the effects, and what was written and declared.
#[derive(Clone, Copy)]
pub(super) struct Mark(u32, SeenMark);

/// What a statement saved: the tree around it, and the assignment around it.
pub(super) type Begun = Option<((u8, Option<Span>, &'static str), Option<(Mark, usize)>)>;

/// What a child saved of its parent's tree: of a tree of its own, that tree.
pub(super) struct Saved(Option<(u8, Option<Span>, &'static str)>, u32, u32);

impl Normal {
    /// Of function `f` of `m`, its rules checked when `on`, its errors collected when `collect`.
    pub(super) fn new(on: bool, collect: bool, f: &FnDef, m: &Module) -> Normal {
        let (seen, known) = (Seen::new(f.locals.len()), Known::of(on.then_some(f), m));
        Normal { on, found: collect.then(Vec::new), seen, known, ..Normal::default() }
    }

    fn open(&mut self, unit: &'static str) -> (u8, Option<Span>, &'static str) {
        (std::mem::replace(&mut self.count, 0), self.first.take(), std::mem::replace(&mut self.unit, unit))
    }

    fn begin(&mut self) -> Mark {
        Mark(self.events, self.seen.begin())
    }

    /// Whether what was walked since `m` acts, its writes those before `end`.
    fn acts(&self, m: Mark, end: usize) -> bool {
        self.events > m.0 || self.seen.outside(m.1, end)
    }
}

impl<'a> V<'a> {
    /// An error of the normal form, at `at` or else at the node walked:
    /// collected, or returned.
    fn fail(&mut self, rule: Rule, at: Option<Span>, message: String) -> R<()> {
        let n = &mut self.normal;
        let error = VerifyError { rule, fn_name: self.name.clone(), span: at.or(self.at), message };
        let (unit, rhs) = (n.unit, n.rhs > 0);
        match &mut n.found {
            Some(found) => {
                found.push(Broken { error, unit, rhs });
                Ok(())
            }
            None => Err(error),
        }
    }

    /// Where the tree walked is, for a message.
    fn unit(&self) -> String {
        let rhs = if self.normal.rhs > 0 { " (in the right operand of a `Logic`)" } else { "" };
        format!("{}{rhs}", self.normal.unit)
    }

    /// A node of effects at `at` (V-10).
    fn effect(&mut self, at: Span) -> R<()> {
        let n = &mut self.normal;
        if n.observed > 0 || n.count >= 2 {
            return Ok(());
        }
        n.count += 1;
        let Some(first) = n.first.replace(at) else { return Ok(()) };
        let msg = format!("a second node of effects in {}, the first at {}..{}", self.unit(), first.start, first.end);
        self.fail(Rule::V10, Some(at), msg)
    }

    /// Before child `c` of `of`, whose value goes where `of`'s does when
    /// `dest`: how it stands, and a tree of its own begun; an element of a
    /// literal made apart after a node of effects of the literal's tree is
    /// V-10 (D2); before the place of an assignment, its value counted once
    /// (with its place, P1).
    pub(super) fn stand(&mut self, of: Of<'a>, dest: bool, c: &Child<'a>) -> R<Saved> {
        let n = &mut self.normal;
        let saved = Saved(None, n.rhs, n.observed);
        if !n.on {
            return Ok(saved);
        }
        if let (Of::Stmt(Stmt { kind: StmtKind::Assign(_, e), .. }), Child::Place(..), Some((m, _))) = (of, c, n.assign)
        {
            let acts = n.acts(m, n.seen.written());
            n.assign = Some((m, n.seen.written()));
            if acts && n.count == 0 {
                self.effect(e.span)?;
            }
        }
        // V-31 (N6): C reads it as an lvalue; a value a panic shows is not evaluated by C.
        if let Child::Expr(x, ..) = c
            && self.normal.observed == 0
            && read_as_place(of, c, &self.m.tys)
            && !chain(x)
        {
            self.fail(Rule::V31, Some(x.span), "a child read as a place is no chain of a local or a constant".into())?;
        }
        let n = &mut self.normal;
        n.here = stand(of, c, dest, &self.m.tys);
        // An element made apart (D2) is evaluated before the tree of its literal.
        if let (Of::Expr(l), Child::Expr(x, ..), Stand::Own, Some(first)) = (of, c, n.here.0, n.first)
            && shape(l) == Shape::Literal
        {
            let msg = format!(
                "an element made apart after a node of effects in {}, the first at {}..{}",
                self.unit(),
                first.start,
                first.end
            );
            self.fail(Rule::V10, Some(x.span), msg)?;
        }
        let n = &mut self.normal;
        n.rhs += matches!(
            (of, c),
            (Of::Expr(Expr { kind: ExprKind::Logic { .. }, .. }), Child::Expr(_, Eval::Conditional, _))
        ) as u32;
        n.observed += matches!(c, Child::Expr(_, Eval::Observed, _)) as u32;
        let unit = match (of, c) {
            (Of::Block, _) => "the value of a block",
            (Of::Expr(Expr { kind: ExprKind::IfExpr { .. }, .. }), _) => "the condition of an `if` expression",
            (Of::Expr(Expr { kind: ExprKind::Switch { .. }, .. }), _) => "the scrutinee of a `switch`",
            _ => "an element made apart",
        };
        let own = matches!(c, Child::Expr(..)) && n.here.0 == Stand::Own || matches!(of, Of::Block);
        Ok(Saved(own.then(|| n.open(unit)), saved.1, saved.2))
    }

    pub(super) fn stood(&mut self, Saved(tree, rhs, observed): Saved) {
        let n = &mut self.normal;
        if let Some(t) = tree {
            (n.count, n.first, n.unit) = t;
        }
        (n.rhs, n.observed) = (rhs, observed);
    }

    /// Before the children of `s`: its tree, and of an assignment where it begins.
    pub(super) fn stmt_begin(&mut self, s: &Stmt) -> Begun {
        let n = &mut self.normal;
        if !n.on {
            return None;
        }
        let unit = match s.kind {
            StmtKind::Let(..) => "a `let`",
            StmtKind::Assign(..) => "an assignment",
            StmtKind::Alias(..) => "an `alias`",
            StmtKind::Expr(_) => "a statement of an expression",
            StmtKind::Return(_) => "a `return`",
            StmtKind::If(..) => "the condition of an `if`",
            StmtKind::While(..) => "the condition of a `while`",
            StmtKind::ForRange { .. } => "the ends of a `for`",
            StmtKind::Break(_) | StmtKind::Continue(_) | StmtKind::Exits(_) | StmtKind::Leave => "a statement",
            StmtKind::Drop { .. } => "a `drop`",
        };
        let assign = matches!(s.kind, StmtKind::Assign(..)).then(|| n.begin()).map(|m| (m, m.1.writes));
        Some((n.open(unit), std::mem::replace(&mut n.assign, assign)))
    }

    /// After `s` and its checks, given what [`V::stmt_begin`] gave: of an
    /// assignment, V-30 and V-13; what it writes and declares kept.
    pub(super) fn stmt_end(&mut self, s: &Stmt, begun: Begun) -> R<()> {
        let Some((tree, outer)) = begun else { return Ok(()) };
        if let (StmtKind::Assign(p, e), Some((m, end))) = (&s.kind, self.normal.assign) {
            self.assigned(p, e, m, end)?;
            self.normal.seen.end();
        }
        let n = &mut self.normal;
        if n.seen.kept() {
            // Of a local seen, a `Let` writes it (a second definition, V-04).
            let first = |l: &LocalId| !self.visible[l.0 as usize];
            let (seen, known) = (&mut n.seen, &n.known);
            let known = |p| known.path(Path::of_place(&self.aliases, p));
            match &s.kind {
                StmtKind::Let(l, _) | StmtKind::Alias(l, _) if first(l) => seen.declare(*l),
                StmtKind::Let(l, _) => seen.write(known(&Place::Local(*l))),
                StmtKind::Assign(p, _) => seen.write(known(p)),
                _ => {}
            }
        }
        n.events += (effects::stmt(s) == Own::Effect) as u32;
        (n.count, n.first, n.unit) = tree;
        n.assign = outer;
        Ok(())
    }

    /// V-30: no place the value of `p = e` writes (since `m`, before `end`)
    /// is read by an index of `p`, but of a local defined in it, which `p`
    /// is not of and does not read (a block of the value does not close its
    /// names, V-04). V-13: `e`, made in `p`, reads no place that meets `p`
    /// while it is made (`paths::built_reads`, the reading of (DST)).
    fn assigned(&mut self, p: &Place, e: &Expr, m: Mark, end: usize) -> R<()> {
        let (n, place, views) = (&self.normal, Child::Place(p, PlaceRole::Write), |t| self.m.facts(t).views);
        let (seen, m) = (&n.seen, m.1);
        let (writes, defined) = (seen.writes(m, end), seen.declared(m));
        if !writes.is_empty() || defined {
            let (mut reads, mut inner) = (Vec::new(), defined && seen.since(m, p.root()));
            paths::reads(&self.aliases, place, &views, &mut |r| reads.push(r.and_then(|r| n.known.path(r))));
            if defined {
                paths::reads(&Table::default(), place, &views, &mut |r| {
                    inner |= r.is_none_or(|r| seen.since(m, r.root))
                });
            }
            let meets = |w: &Option<Path>| match w {
                Some(w) if seen.since(m, w.root) => false,
                w => reads.iter().any(|r| paths::meets(r.as_ref(), w.as_ref())),
            };
            if inner || writes.iter().any(meets) {
                let msg = "the value of an assignment writes a place an index of its place reads".to_string();
                self.fail(Rule::V30, None, msg)?;
            }
        }
        let (to, mut meets) = (Path::of_place(&self.aliases, p), false);
        paths::built_reads(&self.aliases, e, &self.m.tys, &views, &mut |r| {
            meets |= paths::meets(r.as_ref(), Some(&to))
        });
        if meets {
            self.fail(Rule::V13, None, "a value made where it is assigned reads its place as it is made".to_string())?;
        }
        Ok(())
    }

    /// Before the children of `e`: of a form, where it begins.
    pub(super) fn expr_begin(&mut self, e: &Expr) -> Option<Mark> {
        (self.normal.on && effects::form(e)).then(|| self.normal.begin())
    }

    /// After `e` and its checks, standing `here`: V-09 and V-10; what it writes kept.
    pub(super) fn expr_end(&mut self, e: &'a Expr, here: (Stand, bool), form: Option<Mark>) -> R<()> {
        if !self.normal.on {
            return Ok(());
        }
        let own = effects::own(e, &self.m.tys);
        // A `Build` made apart is made in its part of the literal (`walk::made_apart`).
        let apart = here == (Stand::Own, true) && matches!(e.kind, ExprKind::Build { .. });
        if here.0 != Stand::Root && !apart && (form.is_some() || own == Own::Writes) {
            let what = if form.is_some() { "a form of statements" } else { "a node that writes" };
            self.fail(Rule::V09, None, format!("{what} in {}, not at a statement", self.unit()))?;
        }
        let acts = match form {
            Some(m) => self.normal.acts(m, self.normal.seen.written()),
            None => own != Own::Pure,
        };
        if acts {
            self.effect(e.span)?;
        }
        let n = &mut self.normal;
        n.events += (form.is_none() && own != Own::Pure) as u32;
        if n.seen.kept() && own == Own::Writes {
            let (seen, known) = (&mut n.seen, &n.known);
            if !self.m.writes.call(e, &self.aliases, &mut |_, path| seen.write(known.path(path))) {
                seen.write(None);
            }
        }
        if form.is_some() {
            self.normal.seen.end();
        }
        Ok(())
    }

    /// After place `p`: a checked step is a node of effects.
    pub(super) fn place_end(&mut self, p: &Place) -> R<()> {
        if let (true, Place::Index(_, _, at, _)) = (self.normal.on, p)
            && effects::place(p) != Own::Pure
        {
            self.normal.events += 1;
            self.effect(*at)?;
        }
        Ok(())
    }
}
