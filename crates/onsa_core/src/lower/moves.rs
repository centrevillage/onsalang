//! Copies of aggregate values (spec §12.7, T4-9): the places where a struct,
//! array, tuple or enum value is copied byte by byte from where it is,
//! rather than built where it goes. `onsa audit --memory` (M9) lists the
//! ones above a threshold.
//!
//! Where a copy may be is read from the roles of `walk` (D-15): a value put
//! where it goes ([`Role::Dest`]: of a `let`, an assignment, a `return`, a
//! body or an arm, an element of a literal, a `Repeat`) and a value given by
//! `move` ([`Role::Consume`]). A borrowed argument, a base, a condition and
//! an `inout` argument are read where they are, and the values a panic
//! shows ([`Eval::Observed`]) are not evaluated by the backends: no copy.
//!
//! At such a place, the tails of the value (`owns::tails`: of a block, an
//! `if` and a `switch`, the values of their arms, nested or not, of an
//! `Exits` those of its `Leave`s, judged with it; a panic and an arm that
//! leaves give none) are looked at once. A tail that reads the
//! place an assignment writes is not written (C's `same_path`, R-539), and
//! is no tail here. One copy is counted for the whole choice, however its
//! tree is shaped, when a tail at least is copied: its bytes read from where
//! they are, of an aggregate type (`Cx::copied`: a read of a place, a
//! `Move`, a `Dup`, a `Payload`, a chain on a constant). Its kind:
//! - given by `move`, `MoveArg`;
//! - else, two tails or more, one of them at least copied, `Branch`
//!   (`if c { a } else { b }`, `if c { a } else { mk() }`);
//! - else, of its one tail, `Payload` (a payload, `?`, `match`) or `Copy`.
//!
//! Omit tails and literal elements already at their destination (V-38).
//! A call with a reusable result copies the borrowed argument unless both
//! places coincide. Count this at the call, including tails of choices,
//! or at the definition for functions also called through values.
//! Not counted: other calls, literals, a `Build` (built where
//! they go; the value of the body of a `Build` is put in its element). A
//! value returned goes to the local of the result (`FnDef::ret_local`): a
//! tail that reads it (NRVO) is none, as of an assignment.

use crate::ir::{Block, Callee, CopyWhy, Expr, ExprKind, FnId, Lit, Module, MoveKind, MoveSite, Place, Stmt, StmtKind};
use crate::owns::tails as tails_of;
use crate::walk::{Child, Eval, Part, Role, block_children, expr_children, place_children, stmt_children};
use onsa_sema::clock::ClockStage;
use std::collections::{BTreeMap, HashSet};

type Calls = BTreeMap<FnId, Option<u32>>;
type Edge = (FnId, FnId, Option<u32>);

fn product(a: Option<u32>, b: Option<u32>) -> Option<u32> {
    if a == Some(0) || b == Some(0) { Some(0) } else { a?.checked_mul(b?) }
}

fn add(total: &mut Option<u32>, n: Option<u32>) {
    *total = total.zip(n).and_then(|(a, b)| a.checked_add(b));
}

pub fn collect(m: &Module) -> Vec<MoveSite> {
    collect_except(m, &m.init_fns()).0
}

pub(super) fn collect_except(m: &Module, init: &HashSet<FnId>) -> (Vec<MoveSite>, Vec<Edge>) {
    let taken = m.graph.taken();
    let mut omit = init.clone();
    let render: Vec<_> = m.flows.iter().filter_map(|fl| fl.fns.render).collect();
    if !render.is_empty() {
        let mut entries = crate::export::roots(m);
        entries.extend(m.flows.iter().flat_map(|fl| fl.fns.entries()));
        let rendered = m.graph.reach_from_entries(m, &render);
        let emitted = m.graph.reach_from_entries(m, &entries);
        for (i, &node) in m.graph.fn_node.iter().enumerate() {
            if rendered[node as usize] && !emitted[node as usize] {
                omit.insert(FnId(i as u32));
            }
        }
    }
    let mut edges = Vec::new();
    let mut out = Vec::new();
    // `lower_with` appends the interpreter-only roots and their helpers last.
    let end = m.soft.values().min().map_or(m.fns.len(), |id| id.0 as usize);
    for (i, f) in m.fns.iter().take(end).enumerate() {
        if omit.contains(&FnId(i as u32)) {
            continue;
        }
        let Some(body) = &f.body else { continue };
        let ret = f.result_local().map(Place::Local);
        let mut cx = Cx {
            m,
            taken: &taken,
            seen: HashSet::new(),
            f: FnId(i as u32),
            out: &mut out,
            ret: ret.as_ref(),
            placed: Default::default(),
            count: Some(1),
            calls: Calls::new(),
        };
        block_children(body, Role::Dest, &mut |p| match p {
            Part::Stmt(s) => cx.stmt(s),
            Part::Value(v, role) => cx.expr(v, role, ret.as_ref(), false),
        });
        edges.extend(cx.calls.into_iter().map(|(g, n)| (cx.f, g, n)));
    }
    (out, edges)
}

struct Cx<'a> {
    m: &'a Module,
    taken: &'a HashSet<FnId>,
    seen: HashSet<crate::values::ValueId>,
    placed: HashSet<*const Expr>,
    count: Option<u32>,
    calls: Calls,
    f: FnId,
    out: &'a mut Vec<MoveSite>,
    /// The place a value returned is put in.
    ret: Option<&'a Place>,
}

impl Cx<'_> {
    /// Expression `e` of `role`; `dest`, the place an assignment of it
    /// writes or a value returned is put in; `judged`, whether it was looked
    /// at with a choice it is a tail of. The tails of a form put somewhere are
    /// judged with it.
    fn expr(&mut self, e: &Expr, role: Role, dest: Option<&Place>, judged: bool) {
        let put = matches!(role, Role::Dest | Role::Consume);
        if self.m.tys.is_aggregate(e.ty)
            && (put || matches!(e.kind, ExprKind::Call { .. } | ExprKind::EventRead(..)))
            && !judged
            && !self.placed.remove(&std::ptr::from_ref(e))
        {
            self.site(e, role, dest, self.count);
        }
        // The value of its body is put in an element: judged there, not with it.
        match &e.kind {
            ExprKind::Exits { arms } => {
                let mut best = Calls::new();
                for b in arms {
                    self.exit_arm(b, &mut best);
                }
                return self.join(best);
            }
            ExprKind::Build { body, n, .. } => {
                let outer = self.count;
                self.count = product(outer, Some(*n));
                self.block(body, Role::Dest, false);
                self.count = outer;
                return;
            }
            ExprKind::Repeat { elem, n } => {
                // The element expression is evaluated once. Only its copy repeats.
                if self.m.tys.is_aggregate(elem.ty) {
                    let count = product(self.count, Some(*n));
                    let (ty, kind) = (elem.ty, MoveKind::Copy);
                    self.out.push(MoveSite { fn_: self.f, span: e.span, ty, kind, count, why: None });
                }
                return self.expr(elem, Role::Dest, None, true);
            }
            ExprKind::Call { callee: Callee::Fn(g), .. } => self.call(*g, self.count),
            ExprKind::Const(c) | ExprKind::ConstOnPath(c) => {
                if let Some(v) = self.m.const_value(*c) {
                    for g in self.m.values.fns(v, &mut self.seen) {
                        self.call(g, None);
                    }
                }
            }
            ExprKind::FnRef(g) | ExprKind::Closure { fn_: g, .. } => self.call(*g, None),
            _ => {}
        }
        let mut arms = Calls::new();
        expr_children(e, &mut |c| self.child(c, put || judged, &mut arms));
        self.join(arms);
    }

    fn call(&mut self, g: FnId, n: Option<u32>) {
        add(self.calls.entry(g).or_insert(Some(0)), n);
    }

    fn join(&mut self, arms: Calls) {
        for (g, n) in arms {
            self.call(g, n);
        }
    }

    // In a general match several guards can run in sequence. Only blocks
    // that leave the choice are exclusive, down the final Ifs (walk::leaving).
    fn exit_arm(&mut self, b: &Block, arms: &mut Calls) {
        if b.diverges() {
            self.arm(b, true, arms);
        } else if let Some((Stmt { kind: StmtKind::If(cond, yes, no), .. }, before)) = b.stmts.split_last() {
            for s in before {
                self.stmt(s);
            }
            self.expr(cond, Role::Read, None, false);
            self.exit_arm(yes, arms);
            self.exit_arm(no, arms);
        } else {
            self.block(b, Role::Read, true);
        }
    }

    // Count each alternative separately. Only one selected body runs.
    fn arm(&mut self, b: &Block, judged: bool, arms: &mut Calls) {
        let seq = std::mem::take(&mut self.calls);
        self.block(b, Role::Read, judged);
        for (g, n) in std::mem::replace(&mut self.calls, seq) {
            let best = arms.entry(g).or_insert(Some(0));
            *best = best.zip(n).map(|(a, b)| a.max(b));
        }
    }

    /// Child `c` of a node; `judged`, of a block, whether its value is judged
    /// with its parent's.
    fn child(&mut self, c: Child<'_>, judged: bool, arms: &mut Calls) {
        match c {
            Child::Expr(_, Eval::Observed, _) => {}
            Child::Expr(x, _, r) => self.expr(x, r, None, false),
            Child::Block(b, _, Eval::Conditional) => self.arm(b, judged, arms),
            Child::Block(b, ..) => self.block(b, Role::Read, judged),
            Child::Place(p, r) => place_children(p, r, &mut |c| self.child(c, false, arms)),
        }
    }

    /// A block's value is put only where its parent is put, which looks at it
    /// as a tail ([`Cx::site`]): of a form put somewhere it is `judged`, of
    /// another node or a statement it goes nowhere, so it is read here (of
    /// `role` `Read`); of a `Build`, it is put in an element (`Dest`).
    fn block(&mut self, b: &Block, role: Role, judged: bool) {
        block_children(b, role, &mut |p| match p {
            Part::Stmt(s) => self.stmt(s),
            Part::Value(v, r) => self.expr(v, r, None, judged),
        });
    }

    fn stmt(&mut self, s: &Stmt) {
        let f = self.m.fn_(self.f);
        let local;
        let dest = match &s.kind {
            StmtKind::Let(l, _) if f.skips_fill(*l) => return,
            StmtKind::Let(l, _) => {
                local = Place::Local(*l);
                Some(&local)
            }
            StmtKind::Assign(p, _) => Some(p),
            StmtKind::Return(_) => self.ret,
            _ => None,
        };
        // The value of a `Leave` is a tail of its `Exits`, judged with it.
        let judged = matches!(s.kind, StmtKind::Leave(_));
        let outer = self.count;
        let mut arms = Calls::new();
        stmt_children(s, &mut |c| {
            if matches!(c, Child::Expr(_, Eval::Loop, _) | Child::Block(_, _, Eval::Loop)) {
                self.count = product(outer, iterations(self.m, s));
            }
            match c {
                Child::Expr(x, _, r) => self.expr(x, r, dest, judged),
                c => self.child(c, false, &mut arms),
            }
            self.count = outer;
        });
        self.join(arms);
    }

    /// The one copy of `e`, put where it goes or given by `move`, if any of
    /// its tails is copied.
    fn site(&mut self, e: &Expr, role: Role, dest: Option<&Place>, count: Option<u32>) {
        let mut tails = Vec::new();
        tails_of(e, &mut |v| tails.push(v));
        let f = self.m.fn_(self.f);
        if let Some(p) = dest {
            for v in &tails {
                f.same_fields(p, v, |x| {
                    self.placed.insert(x);
                });
                // A call that builds an element where its `reuse` argument is (M11-02 K2c).
                for (i, x) in v.literal_fields().into_iter().flatten() {
                    let field = Place::Field(Box::new(p.clone()), i);
                    if self.copied(x, None).is_some() && self.copied(x, Some(&field)).is_none() {
                        self.placed.insert(x);
                    }
                }
            }
        }
        let itself = |v: &&Expr| dest.is_some_and(|p| self.kept(p, v));
        let all = tails.len();
        let tails: Vec<&Expr> = tails.into_iter().filter(|v| !itself(v)).collect();
        let Some((v, one)) = tails.iter().find_map(|v| Some((*v, self.copied(v, dest)?))) else { return };
        let kind = match role {
            Role::Consume => MoveKind::MoveArg,
            _ if tails.len() > 1 => MoveKind::Branch,
            _ => one,
        };
        // Of the home refused (`lower::homes`): of the local of the Let, else of the root it copies.
        let why = |l: Option<Place>| self.m.copy_why.get(&(self.f, e.span, l?.root())).copied();
        // Of `reuse` refused (`lower::homes::reuse`): a copy of the parameter whole to the result.
        let reused = || match (&v.kind, dest) {
            (&ExprKind::Local(b), Some(p)) if f.reused_copy_of(b, p, v) => {
                self.m.copy_why.get(&(self.f, f.span, b)).copied()
            }
            _ => None,
        };
        // A choice only if an arm is not copied, there already or fresh (S-1538 8).
        let chosen = tails.len() < all || tails.iter().any(|v| self.copied(v, dest).is_none());
        let why = if tails.len() > 1 && chosen {
            Some(CopyWhy::Chosen(v.span))
        } else {
            reused()
                .or_else(|| why(dest.filter(|p| matches!(p, Place::Local(_))).cloned()))
                .or_else(|| why(copied_place(self.m, v)))
        };
        self.out.push(MoveSite { fn_: self.f, span: e.span, ty: e.ty, kind, count, why });
    }

    /// Whether `v` put at `p` is there already: of its storage, or the
    /// `reuse` argument of a function not used as a value, whose callers
    /// count the copy (M11-02 K3).
    fn kept(&self, p: &Place, v: &Expr) -> bool {
        let f = self.m.fn_(self.f);
        f.same_storage(p, v) || !self.taken.contains(&self.f) && f.reused_copy(p, v)
    }

    /// Whether the bytes of tail `v` are copied from where they are: an
    /// aggregate read from a place or a constant, or a payload of one.
    fn copied(&self, v: &Expr, dest: Option<&Place>) -> Option<MoveKind> {
        if !self.m.tys.is_aggregate(v.ty) {
            return None;
        }
        match &v.kind {
            ExprKind::Payload { .. } | ExprKind::Move(Place::Payload(..)) | ExprKind::Dup(Place::Payload(..)) => {
                Some(MoveKind::Payload)
            }
            ExprKind::Call { callee: Callee::Fn(g), args } => {
                let i = self.m.fn_(*g).reuse_index()?;
                if self.taken.contains(g) {
                    return None;
                }
                (!dest.is_some_and(|p| self.kept(p, &args[i].expr))).then_some(MoveKind::Copy)
            }
            ExprKind::Dup(_) | ExprKind::EventRead(..) => Some(MoveKind::Copy),
            _ if v.read_place().is_some() || v.const_chain() => Some(MoveKind::Copy),
            _ => None,
        }
    }
}

/// The place tail `v` copies: read, or passed to the reusable parameter of a call.
fn copied_place(m: &Module, v: &Expr) -> Option<Place> {
    match &v.kind {
        ExprKind::Call { callee: Callee::Fn(g), args } => args[m.fn_(*g).reuse_index()?].expr.read_place(),
        _ => v.read_place(),
    }
}

fn iterations(m: &Module, s: &Stmt) -> Option<u32> {
    let StmtKind::ForRange { lo, hi, inclusive, .. } = &s.kind else { return None };
    let bound = |e: &Expr| match e.kind {
        ExprKind::Lit(Lit::Int(n)) => Some(n),
        ExprKind::Const(c) => {
            let crate::values::ValueNode::Scalar(bits) = *m.values.node(m.const_value(c)?) else { return None };
            let Lit::Int(n) = crate::values::literal(e.ty, bits) else { return None };
            Some(n)
        }
        _ => None,
    };
    let (a, b) = (bound(lo)?, bound(hi)?);
    u32::try_from(b.checked_sub(a)?.checked_add(i128::from(*inclusive))?.max(0)).ok()
}

/// Root function, clock (none for an exported function), upper bound per invocation.
pub type Run = (FnId, Option<ClockStage>, Option<u32>);

/// One list per site in `m.moves`. Only the tables are needed, and only
/// readers of the counts pay for propagation. Work per root is linear in
/// functions, edges and sites, independent of the number of paths.
pub fn runs(m: &Module) -> Vec<Vec<Run>> {
    let mut out = vec![Vec::new(); m.moves.len()];
    let mut edges = vec![Vec::new(); m.fns.len()];
    for &(f, g, n) in &m.move_calls {
        edges[f.0 as usize].push((g.0 as usize, n));
    }
    let flows = m.flows.iter().flat_map(|fl| fl.fns.move_roots().map(|(s, f)| (f, Some(s))));
    let exports = m.exports.fns.iter().map(|&(_, f, _)| (f, None));
    for (root, stage) in flows.chain(exports) {
        // Restrict incoming degrees to this root's reachable subgraph.
        let start = root.0 as usize;
        let mut reached = vec![false; edges.len()];
        let mut degree = vec![0usize; edges.len()];
        let mut stack = vec![start];
        reached[start] = true;
        while let Some(f) = stack.pop() {
            for &(g, _) in &edges[f] {
                degree[g] += 1;
                if !reached[g] {
                    reached[g] = true;
                    stack.push(g);
                }
            }
        }
        let mut visits = vec![Some(0); edges.len()];
        visits[start] = Some(1);
        if degree[start] == 0 {
            stack.push(start);
        }
        while let Some(f) = stack.pop() {
            for &(g, n) in &edges[f] {
                let calls = product(visits[f], n);
                add(&mut visits[g], calls);
                degree[g] -= 1;
                if degree[g] == 0 {
                    stack.push(g);
                }
            }
        }
        for (site, list) in m.moves.iter().zip(&mut out) {
            let f = site.fn_.0 as usize;
            if reached[f] {
                // A cycle and its dependents still have incoming edges.
                let count = if degree[f] == 0 { product(visits[f], site.count) } else { None };
                list.push((root, stage, count));
            }
        }
    }
    out
}
