//! Differential tests only. Express the chosen storage with the interpreter's
//! ordinary Alias and Assign instructions in a private copy of the module.
//! This catches overlaps that change values when the entire RHS is evaluated
//! before writing, while comparison with C checks its field-by-field stores.
//! The default interpreter never needs a lookup or a mode check.
use onsa_core::{
    walk::{self, ChildMut},
    *,
};
use std::collections::HashMap;

// An array Unset already has one slot per element. Structs and
// tuples need their own field slots before a projected write.
fn slots(m: &Module, t: CTy, span: onsa_diag::Span, empty: impl Fn(CTy) -> Expr) -> Expr {
    let kind = match *m.tys.kind(t) {
        TyKind::Tuple(ref ts) => ExprKind::Tuple(ts.iter().copied().map(empty).collect()),
        TyKind::Struct(ty) => {
            let TypeDefKind::Struct { fields } = &m.ty(ty).kind else { unreachable!() };
            ExprKind::Struct { ty, fields: (0..).zip(fields.iter().map(|x| empty(x.1))).collect() }
        }
        _ => ExprKind::Unset,
    };
    Expr::new(t, span, kind)
}

fn unset(m: &Module, t: CTy, span: onsa_diag::Span) -> Expr {
    slots(m, t, span, |ty| unset(m, ty, span))
}

/// For use with Interp::new only, after verification and constant evaluation.
pub fn with_homes(m: &Module) -> Module {
    let mut out = m.clone();
    // Replace the top-level fills (V-39) before binding aliases, so
    // even a reused slot starts with every element unset.
    for (f, copy) in m.fns.iter().zip(&mut out.fns).filter(|(f, _)| !f.no_fill.is_empty()) {
        for s in &mut copy.body.as_mut().unwrap().stmts {
            if let StmtKind::Let(l, e) = &mut s.kind
                && f.skips_fill(*l)
            {
                *e = unset(m, e.ty, e.span);
            }
        }
    }
    let mut clones = HashMap::new();
    for f in out.fns.iter_mut().filter(|f| !f.homes.is_empty()) {
        let mut split = HashMap::new();
        for h in &f.homes {
            if let Some(k) = h.part {
                let TyKind::Tuple(ts) = m.tys.kind(f.locals[h.local.0 as usize].ty) else { unreachable!() };
                split.insert((h.local, k), LocalId(f.locals.len() as u32));
                f.locals.push(Local::value("", ts[k as usize]));
            }
        }
        let saved = f.saved_reads().into_iter().map(|(l, x)| (l, x.clone())).collect();
        let mut body = f.body.take().unwrap();
        let result = f.ret_local.filter(|r| r.by != ResultBy::Fields && f.homes.iter().any(|h| h.at.root() == r.local));
        let mut cx = Bind { m, saved, clones: &mut clones, f, split, result: result.map(|r| r.local) };
        cx.block(&mut body);
        // The result can already be addressed before its Let. Reserve
        // its slot and, for a literal, the slots of its individual fields.
        if let Some(r) = result {
            let span = f.span;
            let empty = |ty| Expr::new(ty, span, ExprKind::Unset);
            let init = slots(m, f.ret, span, empty);
            body.stmts.insert(0, Stmt { span, kind: StmtKind::Let(r.local, init) });
        }
        f.body = Some(body);
    }
    // Clone after binding homes, so nested calls have also been redirected.
    let mut originals: Vec<_> = clones.into_iter().collect();
    originals.sort_by_key(|(_, id)| id.0);
    for (g, id) in originals {
        let mut f = out.fn_(g).clone();
        let i = f.reuse_index().unwrap();
        f.params[i].mode = Mode::Inout;
        let (r, b) = (f.result_local().unwrap(), f.reuse.unwrap());
        // With a home at the result, its Let is that of its slots (`result` above).
        let homed = f.homes.iter().any(|h| h.at.root() == r);
        let stmts = &mut f.body.as_mut().unwrap().stmts;
        if let Some(k) = stmts.iter().position(|s| matches!(s.kind, StmtKind::Let(l, _) if l == r)) {
            let span = stmts[k].span;
            if let StmtKind::Let(_, e) = std::mem::replace(&mut stmts[k].kind, StmtKind::Alias(r, Place::Local(b)))
                && !homed
                && !matches!(e.kind, ExprKind::Local(l) if l == b)
            {
                stmts.insert(k + 1, Stmt { span, kind: StmtKind::Assign(Place::Local(r), e) });
            }
        }
        assert_eq!(out.fns.len(), id.0 as usize);
        out.fns.push(f);
    }
    out
}

struct Bind<'a> {
    m: &'a Module,
    clones: &'a mut HashMap<FnId, FnId>,
    f: &'a FnDef,
    split: HashMap<(LocalId, u32), LocalId>,
    result: Option<LocalId>,
    saved: HashMap<LocalId, Expr>,
}

impl Bind<'_> {
    fn child(&mut self, c: ChildMut<'_>) {
        match c {
            ChildMut::Block(b, ..) => self.block(b),
            ChildMut::Place(p, r) => {
                if let Place::Field(b, k) = p
                    && let Place::Local(l) = **b
                    && let Some(&a) = self.split.get(&(l, *k))
                {
                    *p = Place::Local(a);
                } else {
                    walk::place_children_mut(p, r, &mut |c| self.child(c));
                }
            }
            ChildMut::Expr(e, ..) => {
                if let ExprKind::Field { base, index } = &e.kind
                    && let ExprKind::Local(l) = base.kind
                    && let Some(&a) = self.split.get(&(l, *index))
                {
                    e.kind = ExprKind::Local(a);
                } else {
                    walk::expr_children_mut(e, &mut |c| self.child(c));
                }
            }
        }
    }

    fn in_range(&self, x: &Expr, op: CmpOp) -> Expr {
        let ExprKind::Index { base, index, .. } = &x.kind else { unreachable!() };
        let TyKind::Array(_, n) = self.m.tys.kind(base.ty) else { unreachable!() };
        let rhs = Box::new(Expr::new(Types::U32, x.span, ExprKind::Lit(Lit::Int((*n).into()))));
        Expr::new(Types::BOOL, x.span, ExprKind::Cmp { op, lhs: index.clone(), rhs })
    }

    fn block(&mut self, b: &mut Block) {
        use StmtKind::{Alias, Assign, Let};
        for mut s in std::mem::take(&mut b.stmts) {
            walk::stmt_children_mut(&mut s, &mut |c| self.child(c));
            let span = s.span;
            let mut emit = |kind| b.stmts.push(Stmt { span, kind });
            let Let(l, ref x) = s.kind else {
                b.stmts.push(s);
                continue;
            };
            let homes = self.f.homes_of(l);
            // On the invalid path only the original expression can panic.
            if let Some(y) = homes.first().and_then(|h| h.save) {
                let read = &self.saved[&y];
                let tail = |e| Block { stmts: vec![], value: Some(Box::new(e)) };
                let guard = ExprKind::IfExpr {
                    cond: Box::new(self.in_range(read, CmpOp::Lt)),
                    then: tail(read.clone()),
                    else_: tail(unset(self.m, read.ty, span)),
                };
                emit(Let(y, Expr::new(read.ty, span, guard)));
            }
            if self.saved.contains_key(&l) {
                let fail = Stmt { span, kind: StmtKind::Expr(x.clone()) };
                emit(StmtKind::If(
                    self.in_range(x, CmpOp::Ge),
                    Block { stmts: vec![fail], value: None },
                    Block { stmts: vec![], value: None },
                ));
                continue;
            }
            if self.result == Some(l) {
                emit(Assign(Place::Local(l), x.clone()));
            } else if let [h] = homes
                && h.part.is_none()
            {
                emit(Alias(l, h.at.clone()));
                if !self.f.same_storage(&Place::Local(l), x) {
                    let mut value = x.clone();
                    owns::tails_mut(&mut value, &mut |t| {
                        if let ExprKind::Call { callee: Callee::Fn(g), args } = &mut t.kind
                            && let Some(i) = self.m.fn_(*g).reuse_index()
                            && self.f.same_storage(&Place::Local(l), &args[i].expr)
                        {
                            args[i].mode = Mode::Inout;
                            let next = FnId((self.m.fns.len() + self.clones.len()) as u32);
                            *g = *self.clones.entry(*g).or_insert(next);
                        }
                    });
                    emit(Assign(Place::Local(l), value));
                }
            } else {
                let ty = x.ty;
                emit(s.kind);
                // Evaluate the tuple once. Only the projections backed by
                // homes use an alias from here on.
                for h in homes {
                    let index = h.part.unwrap();
                    let a = self.split[&(l, index)];
                    let base = Box::new(Expr::new(ty, span, ExprKind::Local(l)));
                    let field = ExprKind::Field { base, index };
                    emit(Alias(a, h.at.clone()));
                    emit(Assign(Place::Local(a), Expr::new(self.f.locals[a.0 as usize].ty, span, field)));
                }
            }
        }
        if let Some(v) = &mut b.value {
            self.child(ChildMut::Expr(v, walk::Eval::Always, walk::Role::Dest));
        }
    }
}
