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
//! Not counted: calls, literals, a `Build` (built where
//! they go; the value of the body of a `Build` is put in its element). A
//! value returned goes to the local of the result (`FnDef::ret_local`): a
//! tail that reads it (NRVO) is none, as of an assignment.

use crate::ir::{Block, Expr, ExprKind, FnId, Module, MoveKind, MoveSite, Place, Stmt, StmtKind};
use crate::owns::tails as tails_of;
use crate::walk::{Child, Eval, Part, Role, block_children, expr_children, place_children, stmt_children};

pub fn collect(m: &Module) -> Vec<MoveSite> {
    collect_except(m, &m.init_fns())
}

pub(super) fn collect_except(m: &Module, init: &std::collections::HashSet<FnId>) -> Vec<MoveSite> {
    let mut out = Vec::new();
    // `lower_with` appends the interpreter-only roots and their helpers last.
    let end = m.soft.values().min().map_or(m.fns.len(), |id| id.0 as usize);
    for (i, f) in m.fns.iter().take(end).enumerate() {
        if init.contains(&FnId(i as u32)) {
            continue;
        }
        let Some(body) = &f.body else { continue };
        let ret = f.result_local().map(Place::Local);
        let mut cx = Cx { m, f: FnId(i as u32), out: &mut out, ret: ret.as_ref(), placed: Default::default() };
        block_children(body, Role::Dest, &mut |p| match p {
            Part::Stmt(s) => cx.stmt(s),
            Part::Value(v, role) => cx.expr(v, role, ret.as_ref(), false),
        });
    }
    out
}

struct Cx<'a> {
    m: &'a Module,
    placed: std::collections::HashSet<*const Expr>,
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
        if put && !judged && !self.placed.remove(&std::ptr::from_ref(e)) {
            self.site(e, role, dest);
        }
        // The value of its body is put in an element: judged there, not with it.
        if let ExprKind::Build { body, .. } = &e.kind {
            return self.block(body, Role::Dest, false);
        }
        expr_children(e, &mut |c| self.child(c, put || judged));
    }

    /// Child `c` of a node; `judged`, of a block, whether its value is judged
    /// with its parent's.
    fn child(&mut self, c: Child<'_>, judged: bool) {
        match c {
            Child::Expr(_, Eval::Observed, _) => {}
            Child::Expr(x, _, r) => self.expr(x, r, None, false),
            Child::Block(b, ..) => self.block(b, Role::Read, judged),
            Child::Place(p, r) => place_children(p, r, &mut |c| self.child(c, false)),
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
        let local;
        let dest = match &s.kind {
            StmtKind::Let(l, _) if self.m.fn_(self.f).skips_fill(*l) => return,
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
        stmt_children(s, &mut |c| match c {
            Child::Expr(x, _, r) => self.expr(x, r, dest, judged),
            c => self.child(c, false),
        });
    }

    /// The one copy of `e`, put where it goes or given by `move`, if any of
    /// its tails is copied.
    fn site(&mut self, e: &Expr, role: Role, dest: Option<&Place>) {
        let mut tails = Vec::new();
        tails_of(e, &mut |v| tails.push(v));
        let f = self.m.fn_(self.f);
        if let Some(p) = dest {
            for v in &tails {
                f.same_fields(p, v, |x| {
                    self.placed.insert(x);
                });
            }
        }
        let itself = |v: &&Expr| dest.is_some_and(|p| f.same_storage(p, v));
        let tails: Vec<&Expr> = tails.into_iter().filter(|v| !itself(v)).collect();
        let Some(one) = tails.iter().find_map(|v| self.copied(v)) else { return };
        let kind = match role {
            Role::Consume => MoveKind::MoveArg,
            _ if tails.len() > 1 => MoveKind::Branch,
            _ => one,
        };
        self.out.push(MoveSite { fn_: self.f, span: e.span, ty: e.ty, kind });
    }

    /// Whether the bytes of tail `v` are copied from where they are: an
    /// aggregate read from a place or a constant, or a payload of one.
    fn copied(&self, v: &Expr) -> Option<MoveKind> {
        if !self.m.tys.is_aggregate(v.ty) {
            return None;
        }
        match &v.kind {
            ExprKind::Payload { .. } | ExprKind::Move(Place::Payload(..)) | ExprKind::Dup(Place::Payload(..)) => {
                Some(MoveKind::Payload)
            }
            ExprKind::Dup(_) => Some(MoveKind::Copy),
            _ if v.read_place().is_some() || v.const_chain() => Some(MoveKind::Copy),
            _ => None,
        }
    }
}
