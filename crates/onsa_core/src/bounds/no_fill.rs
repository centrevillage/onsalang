//! V-39. Prove that a literal fill or a copy is dead. A local can
//! start once, at a top-level Let. Keep a prefix and suffix per leaf.
//! Writes inside a loop take effect together at its exit. No fixed point
//! or unrolling. Compare at most eight paths per access.

use super::Tables;
use crate::ir::*;
use crate::walk::{self, Child, Eval};

#[cfg(test)]
thread_local! {
    pub(crate) static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Clone)]
struct Leaf {
    path: Vec<u32>,
    end: i64,
    suffix: i64,
    len: i64,
}

impl Leaf {
    fn full(&self) -> bool {
        self.end >= self.suffix
    }

    fn covers(&self, (a, b): (i64, i64)) -> bool {
        0 <= a && b <= self.len && (b <= self.end || self.suffix <= a)
    }
}

#[derive(Clone)]
enum State {
    New,
    Writing(Vec<Leaf>),
    Done,
    Excluded,
}

type Range = (LocalId, i64, i64);

struct Scan<'a> {
    tables: &'a Tables,
    range: Option<Range>,
    aliases: crate::alias::Table,
    locals: Vec<State>,
    // Each candidate enters once. A barrier drains this list, leaving
    // completed proofs intact. Only a second definition revokes those.
    started: Vec<LocalId>,
}

// Only projections of fields are free of index checks and other effects.
fn field_base(mut e: &Expr) -> &Expr {
    while let ExprKind::Field { base, .. } = &e.kind {
        e = base;
    }
    e
}

fn candidate(m: &Module, e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Repeat { .. })
        || (m.tys.is_aggregate(e.ty) && matches!(field_base(e).kind, ExprKind::Local(_)))
}

fn start(m: &Module, f: &FnDef, l: LocalId, e: &Expr) -> Option<State> {
    if !candidate(m, e) || f.locals[l.0 as usize].kind != LocalKind::Value {
        return None;
    }
    if let ExprKind::Repeat { elem, .. } = &e.kind {
        if !matches!(elem.kind, ExprKind::Lit(Lit::Int(_) | Lit::F32(_) | Lit::F64(_) | Lit::Bool(_))) {
            return None;
        }
    } else if !m.facts(e.ty).copy
        || m.facts(e.ty).views
        || f.same_storage(&Place::Local(l), e)
        || f.homes_of(l).first().is_some_and(|h| h.part.is_some())
        || (f.reuse.is_some() && f.result_local() == Some(l))
    {
        return None;
    }
    // Types can be deeper than the body. A direct write to the
    // deepest leaf must itself fit within V-22.
    if m.facts(e.ty).depth > crate::CORE_DEPTH_LIMIT {
        return None;
    }
    let mut leaves = Vec::new();
    descend(m, e.ty, &mut Vec::new(), &mut leaves)?;
    Some(State::Writing(leaves))
}

fn descend(m: &Module, t: CTy, path: &mut Vec<u32>, leaves: &mut Vec<Leaf>) -> Option<()> {
    if leaves.len() == 8 {
        return None;
    }
    let mut field = |i, ty| {
        path.push(i);
        descend(m, ty, path, leaves)?;
        path.pop();
        Some(())
    };
    match *m.tys.kind(t) {
        TyKind::Struct(id) => {
            let TypeDefKind::Struct { fields } = &m.ty(id).kind else { return None };
            if fields.is_empty() {
                return None;
            }
            for (i, &(_, ty)) in (0..).zip(fields) {
                field(i, ty)?;
            }
        }
        TyKind::Tuple(ref ts) if !ts.is_empty() => {
            for (i, &ty) in (0..).zip(ts.iter()) {
                field(i, ty)?;
            }
        }
        _ => {
            let len = match *m.tys.kind(t) {
                TyKind::Array(el, n) if n > 0 && m.tys.is_scalar(el) => i64::from(n),
                _ if m.tys.is_scalar(t) => 1,
                _ => return None,
            };
            leaves.push(Leaf { path: path.clone(), end: 0, suffix: len, len });
        }
    }
    Some(())
}

struct Write {
    local: LocalId,
    path: Vec<u32>,
    span: Option<(i64, i64)>, // None writes the whole leaf.
}

pub(crate) fn collect_no_fill(m: &Module, f: &FnDef, tables: &mut Option<Tables>) -> Vec<LocalId> {
    let Some(body) = &f.body else { return Vec::new() };
    if !body.stmts.iter().any(|s| matches!(&s.kind, StmtKind::Let(_, e) if candidate(m, e))) {
        return Vec::new();
    }
    no_fill(m, f, body, tables.get_or_insert_with(|| super::tables(m)))
}

pub(crate) fn no_fill(m: &Module, f: &FnDef, body: &Block, tables: &Tables) -> Vec<LocalId> {
    let mut scan = Scan {
        tables,
        range: None,
        aliases: crate::alias::table(f, &m.tys),
        locals: vec![State::New; f.locals.len()],
        started: Vec::new(),
    };
    // V-04 allows a Let to redefine an inout parameter.
    for l in f.params.iter().map(|p| p.local).chain(f.homes.iter().map(|h| h.at.root())) {
        *scan.state(l) = State::Excluded;
    }
    let mut stmts = body.stmts.iter();
    while let Some(s) = stmts.next() {
        match &s.kind {
            StmtKind::Let(l, e) => {
                scan.expr(e);
                let state = scan.state(*l);
                if matches!(state, State::New)
                    && let Some(init) = start(m, f, *l, e)
                {
                    *state = init;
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
                scan.range =
                    point(lo, tables).zip(point(hi, tables)).filter(|(a, b)| a < b).map(|(a, b)| (*local, a, b));
                let mut writes = Vec::new();
                let mut inner = body.stmts.iter();
                while let Some(s) = inner.next() {
                    if let Some(w) = scan.stmt(s, &mut inner)
                        && scan.range.is_some()
                    {
                        writes.push(w);
                    }
                }
                if let Some(v) = &body.value {
                    scan.expr(v);
                }
                scan.range = None;
                for w in writes {
                    scan.write(w);
                }
            }
            _ => {
                if let Some(w) = scan.stmt(s, &mut stmts) {
                    scan.write(w);
                }
            }
        }
    }
    if let Some(v) = &body.value {
        scan.expr(v);
    }
    scan.locals
        .iter()
        .enumerate()
        .filter_map(|(i, s)| {
            let l = LocalId(i as u32);
            // A partial array must have its own storage. Roots of homes
            // were excluded at entry. A whole-value use would have excluded it too.
            let partial = matches!(s, State::Writing(_))
                && matches!(m.tys.kind(f.locals[i].ty), TyKind::Array(..))
                && f.homes_of(l).is_empty();
            (matches!(s, State::Done) || partial).then_some(l)
        })
        .collect()
}

impl Scan<'_> {
    fn state(&mut self, l: LocalId) -> &mut State {
        #[cfg(test)]
        VISITS.set(VISITS.get() + 1);
        &mut self.locals[l.0 as usize]
    }

    fn write(&mut self, w: Write) {
        let state = self.state(w.local);
        let State::Writing(leaves) = state else { return };
        let Some(leaf) = leaves.iter_mut().find(|x| x.path == w.path) else { return };
        // V-25 trusts Known in process loops. Ignore spans crossing either end.
        let (a, b) = w.span.unwrap_or((0, leaf.len));
        if 0 <= a && b <= leaf.len {
            if a <= leaf.end {
                leaf.end = b.max(leaf.end);
            }
            if b >= leaf.suffix {
                leaf.suffix = a.min(leaf.suffix);
            }
            if leaves.iter().all(Leaf::full) {
                *state = State::Done;
            }
        }
    }

    fn used(&mut self, l: LocalId) {
        let state = self.state(l);
        if matches!(state, State::Writing(_)) {
            *state = State::Excluded;
        }
    }

    fn stop(&mut self) {
        while let Some(l) = self.started.pop() {
            self.used(l);
        }
    }

    // A normalized write may bind its destination first. Consume both
    // statements only for a single use (V-21), checking the RHS before credit.
    fn stmt(&mut self, s: &Stmt, rest: &mut std::slice::Iter<'_, Stmt>) -> Option<Write> {
        if let StmtKind::Alias(l, Place::Index(base, i, _, Bounds::Known)) = &s.kind
            && let Place::Local(root) = **base
            && let Some(Stmt { kind: StmtKind::Assign(Place::Local(dst), rhs), .. }) = rest.as_slice().first()
            && l == dst
            && self.aliases.uses(*l) == 1
            && let Some(span) = index(i, self.range, self.tables)
        {
            self.expr(i);
            self.expr(rhs);
            rest.next();
            return Some(Write { local: root, path: Vec::new(), span: Some(span) });
        }
        if let StmtKind::Assign(p, rhs) = &s.kind {
            let (mut base, i) = match p {
                Place::Index(b, i, _, Bounds::Known) => (b.as_ref(), Some(i)),
                _ => (p, None),
            };
            let mut path = Vec::new();
            while let Place::Field(b, k) = base {
                path.push(*k);
                base = b;
            }
            if let Place::Local(l) = base
                && (i.is_some() || !path.is_empty())
            {
                path.reverse();
                if let Some(i) = i {
                    self.expr(i);
                }
                self.expr(rhs);
                let span = match i {
                    Some(i) => Some(index(i, self.range, self.tables)?),
                    None => None,
                };
                return Some(Write { local: *l, path, span });
            }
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
            ExprKind::Index { ref base, ref index, bounds: Bounds::Known }
                if matches!(field_base(base).kind, ExprKind::Local(_)) =>
            {
                self.read(base, Some(index));
                self.expr(index);
                return;
            }
            ExprKind::Field { .. } => return self.read(e, None),
            // Unlike Exits (V-34), a Switch on an empty enum can have no Conditional child.
            ExprKind::Panic { .. } | ExprKind::Switch { .. } => self.stop(),
            _ => {}
        }
        walk::expr_children(e, &mut |c| self.child(c));
    }

    fn read(&mut self, e: &Expr, i: Option<&Expr>) {
        let root = field_base(e);
        let ExprKind::Local(l) = root.kind else { return self.expr(root) };
        let span = i.and_then(|i| index(i, self.range, self.tables));
        let state = self.state(l);
        let State::Writing(leaves) = state else { return };
        let mut path = Vec::new();
        let mut base = e;
        while let ExprKind::Field { base: b, index } = &base.kind {
            path.push(*index);
            base = b;
        }
        path.reverse();
        for leaf in leaves {
            if leaf.path.starts_with(&path)
                && !leaf.full()
                && !(leaf.path == path && span.is_some_and(|s| leaf.covers(s)))
            {
                *state = State::Excluded;
                break;
            }
        }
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

// Require every intermediate result to fit, not just the final index.
fn point(e: &Expr, t: &Tables) -> Option<i64> {
    if e.ty != Types::U32 {
        return None;
    }
    let n = match &e.kind {
        ExprKind::Lit(Lit::Int(n)) => u32::try_from(*n).ok()?,
        ExprKind::Const(c) => u32::try_from(t.consts[c.0 as usize]?.value()?).ok()?,
        ExprKind::Binary { op, overflow: Overflow::Checked | Overflow::Known, lhs, rhs } => {
            let a = point(lhs, t)?;
            let b = point(rhs, t)?;
            u32::try_from(match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                _ => return None,
            })
            .ok()?
        }
        _ => return None,
    };
    Some(i64::from(n))
}

// All operands fit U32. Translate both exclusive-range endpoints in
// i64. A single shift cannot wrap on the way to a span inside [0,len).
fn index(e: &Expr, range: Option<Range>, t: &Tables) -> Option<(i64, i64)> {
    if let Some(j) = point(e, t) {
        return Some((j, j + 1));
    }
    let (i, a, b) = range?;
    let (x, d) = match &e.kind {
        ExprKind::Binary { op, overflow: Overflow::Checked | Overflow::Known, lhs, rhs } => {
            let c = point(rhs, t)?;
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
