//! V-39. Prove that the literal fill of an array is dead. A local can
//! start once, at a top-level Let. Only a prefix is remembered, and
//! writes inside a loop take effect together at its exit. No fixed point
//! or unrolling: each node, local and pending write costs O(1) in total.

use super::Tables;
use crate::ir::*;
use crate::walk::{self, Child, Eval};

#[cfg(test)]
thread_local! {
    pub(crate) static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Clone, Copy)]
enum State {
    New,
    Prefix { end: i64, len: i64 },
    Done,
    Excluded,
}

struct Scan {
    locals: Vec<State>,
    // Each candidate enters once. A barrier drains this list, leaving
    // completed proofs intact. Only a second definition revokes those.
    started: Vec<LocalId>,
}

pub(crate) fn collect_no_fill(m: &Module, f: &FnDef, tables: &mut Option<Tables>) -> Vec<LocalId> {
    let Some(body) = &f.body else { return Vec::new() };
    if !body.stmts.iter().any(|s| matches!(s.kind, StmtKind::Let(_, Expr { kind: ExprKind::Repeat { .. }, .. }))) {
        return Vec::new();
    }
    no_fill(f, body, tables.get_or_insert_with(|| super::tables(m)))
}

pub(crate) fn no_fill(f: &FnDef, body: &Block, tables: &Tables) -> Vec<LocalId> {
    let mut scan = Scan { locals: vec![State::New; f.locals.len()], started: Vec::new() };
    // V-04 allows a Let to redefine an inout parameter.
    for l in f.params.iter().map(|p| p.local).chain(f.homes.iter().map(|h| h.at.root())) {
        *scan.state(l) = State::Excluded;
    }
    for s in &body.stmts {
        match &s.kind {
            StmtKind::Let(l, e) => {
                scan.expr(e);
                // V-01 checks the type and length of Repeat and its element.
                let state = scan.state(*l);
                if matches!(state, State::New)
                    && f.locals[l.0 as usize].kind == LocalKind::Value
                    && let ExprKind::Repeat { elem, n } = &e.kind
                    && *n > 0
                    && matches!(elem.kind, ExprKind::Lit(Lit::Int(_) | Lit::F32(_) | Lit::F64(_) | Lit::Bool(_)))
                {
                    *state = State::Prefix { end: 0, len: i64::from(*n) };
                    scan.started.push(*l);
                } else {
                    *state = State::Excluded;
                }
            }
            StmtKind::ForRange { local, lo, hi, inclusive: false, body } => {
                // §3.5, V-24: both ends evaluated once, before the loop.
                // V-28: no write to local in the body, even via an alias.
                scan.expr(lo);
                scan.expr(hi);
                let range = end(lo, tables).zip(end(hi, tables)).filter(|(a, b)| a < b);
                let mut writes = Vec::new();
                for s in &body.stmts {
                    if let Some((l, i)) = scan.stmt(s)
                        && let Some((a, b)) = range
                        && let Some(span) = index(i, Some((*local, a, b)))
                    {
                        writes.push((l, span));
                    }
                }
                if let Some(v) = &body.value {
                    scan.expr(v);
                }
                for (l, span) in writes {
                    scan.write(l, span);
                }
            }
            _ => {
                if let Some((l, i)) = scan.stmt(s)
                    && let Some(span) = index(i, None)
                {
                    scan.write(l, span);
                }
            }
        }
    }
    if let Some(v) = &body.value {
        scan.expr(v);
    }
    scan.locals.iter().enumerate().filter_map(|(i, s)| matches!(s, State::Done).then_some(LocalId(i as u32))).collect()
}

impl Scan {
    fn state(&mut self, l: LocalId) -> &mut State {
        #[cfg(test)]
        VISITS.set(VISITS.get() + 1);
        &mut self.locals[l.0 as usize]
    }

    fn write(&mut self, l: LocalId, (a, b): (i64, i64)) {
        let state = self.state(l);
        // V-25 trusts Known in process loops. Ignore spans crossing either end.
        if let State::Prefix { end, len } = state
            && 0 <= a
            && a <= *end
            && b <= *len
        {
            *end = b.max(*end);
            if end == len {
                *state = State::Done;
            }
        }
    }

    fn used(&mut self, l: LocalId) {
        let state = self.state(l);
        if matches!(state, State::Prefix { .. }) {
            *state = State::Excluded;
        }
    }

    fn stop(&mut self) {
        while let Some(l) = self.started.pop() {
            self.used(l);
        }
    }

    // Only a direct write can contribute. Even then, inspect the index
    // and RHS before counting it (§3.5).
    fn stmt<'a>(&mut self, s: &'a Stmt) -> Option<(LocalId, &'a Expr)> {
        if let StmtKind::Assign(Place::Index(base, i, _, Bounds::Known), rhs) = &s.kind
            && let Place::Local(l) = **base
        {
            self.expr(i);
            self.expr(rhs);
            return Some((l, i));
        }
        self.inspect(s);
        None
    }

    fn inspect(&mut self, s: &Stmt) {
        match s.kind {
            // A nested Let can redefine even a completed candidate (V-04).
            StmtKind::Let(l, _) => *self.state(l) = State::Excluded,
            StmtKind::Break(_) | StmtKind::Continue(_) | StmtKind::Return(_) | StmtKind::Leave(_) => self.stop(),
            _ => {}
        }
        walk::stmt_children(s, &mut |c| self.child(c));
    }

    fn expr(&mut self, e: &Expr) {
        match e.kind {
            ExprKind::Local(l) => self.used(l),
            // Unlike Exits (V-34), a Switch on an empty enum can have no Conditional child.
            ExprKind::Panic { .. } | ExprKind::Switch { .. } => self.stop(),
            _ => {}
        }
        walk::expr_children(e, &mut |c| self.child(c));
    }

    fn child(&mut self, c: Child<'_>) {
        // Even an empty while or nested loop ends the straight-line proof.
        if matches!(c.eval(), Eval::Conditional | Eval::Loop) {
            self.stop();
        }
        match c {
            Child::Expr(e, ..) => self.expr(e),
            Child::Place(Place::Local(l), _) => self.used(*l),
            Child::Place(p, role) => walk::place_children(p, role, &mut |c| self.child(c)),
            Child::Block(b, ..) => {
                for s in &b.stmts {
                    self.inspect(s);
                }
                if let Some(v) = &b.value {
                    self.expr(v);
                }
            }
        }
    }
}

fn literal(e: &Expr) -> Option<i64> {
    let ExprKind::Lit(Lit::Int(n)) = e.kind else { return None };
    (e.ty == Types::U32).then_some(n).and_then(|n| u32::try_from(n).ok()).map(i64::from)
}

fn end(e: &Expr, t: &Tables) -> Option<i64> {
    if let ExprKind::Const(c) = e.kind
        && e.ty == Types::U32
    {
        let n = t.consts[c.0 as usize]?.value()?;
        Some(i64::from(u32::try_from(n).ok()?))
    } else {
        literal(e)
    }
}

// All operands fit U32. Translate both exclusive-range endpoints in
// i64. A single shift cannot wrap on the way to a span inside [0,len).
fn index(e: &Expr, range: Option<(LocalId, i64, i64)>) -> Option<(i64, i64)> {
    if let Some(j) = literal(e) {
        return Some((j, j + 1));
    }
    let (i, a, b) = range?;
    let (x, d) = match &e.kind {
        ExprKind::Binary { op, overflow: Overflow::Checked, lhs, rhs } => {
            let c = literal(rhs)?;
            (
                lhs.as_ref(),
                match op {
                    BinOp::Add => c,
                    BinOp::Sub => -c,
                    _ => return None,
                },
            )
        }
        _ => (e, 0),
    };
    matches!(x.kind, ExprKind::Local(l) if l == i).then_some((a + d, b + d))
}
