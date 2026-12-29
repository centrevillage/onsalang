//! Schedule children on a work stack in evaluation order. Labels refer to
//! instruction offsets once the final pass has resolved forward jumps.
use super::*;
use onsa_core::{Callee, Mode};

enum Work<'m> {
    WBlock(&'m Block, bool),
    Statement(&'m [Stmt], usize),
    WExpr(&'m Expr),
    WPlace(&'m Place, Span),
    Emit(Op<'m>),
    Label(usize),
}

struct Translation<'i, 'm> {
    it: &'i Interp<'m>,
    todo: Vec<Work<'m>>,
    labels: Vec<usize>,
}

use Work::*;

impl<'m> Interp<'m> {
    pub(crate) fn code(&self, g: FnId) -> &[Op<'m>] {
        self.code[g.0 as usize].get_or_init(|| {
            let f = self.m.fn_(g);
            let Some(b) = &f.body else { self.no_body(g) };
            // Includes the parameters and the result built field by field.
            for l in &f.locals {
                self.check_depth(l.ty, 0, f.span);
            }
            let omit = self.steps.get().is_some() && !self.m.probe_start.is_empty();
            let mut code = self.translate(WBlock(b, true), omit.then_some(&f.locals));
            if self.observer.is_some()
                && let Some(i) = self.m.flows.iter().position(|fl| fl.fns.render == Some(g))
            {
                code.insert(code.len() - 1, Op::Rendered(i));
            }
            code
        })
    }
    pub(crate) fn execute_expr(&self, e: &'m Expr) -> R<Value> {
        let code = self.translate(WExpr(e), None);
        self.execute(&code, Frame::new(vec![]), None)
    }
    fn translate(&self, root: Work<'m>, omit_probes: Option<&[onsa_core::Local]>) -> Vec<Op<'m>> {
        let mut t = Translation { it: self, todo: vec![root], labels: vec![] };
        let mut code = vec![];
        while let Some(w) = t.todo.pop() {
            // Schedule children in evaluation order, reverse just that suffix.
            let base = t.todo.len();
            match w {
                Emit(op) => code.push(op),
                Label(k) => t.labels[k] = code.len(),
                WBlock(b, value) => {
                    for k in 0..b.stmts.len() {
                        // Constant evaluation has its own interpreter. Omit the write-only
                        // audition stores so their reads do not spend initializer steps.
                        if let Some(locals) = omit_probes
                            && let S::Assign(Place::Field(base, i), _) = &b.stmts[k].kind
                            && let Place::Local(l) = **base
                            && let onsa_core::TyKind::Struct(id) = self.kind(locals[l.0 as usize].ty)
                            && self.m.probe_start.get(id).is_some_and(|start| i >= start)
                        {
                            continue;
                        }
                        t.todo.push(Statement(&b.stmts, k));
                    }
                    if let Some(x) = b.value.as_deref() {
                        t.todo.push(WExpr(x));
                        if !value {
                            t.emit(Op::Value(ValueOp::Pop));
                        }
                    } else if value {
                        t.emit(Op::Value(ValueOp::Unit));
                    }
                }
                Statement(stmts, k) => t.statement(stmts, k),
                WExpr(e) => t.expr(e),
                WPlace(p, at) => t.place(p, at),
            }
            t.todo[base..].reverse();
        }
        code.push(Op::End);
        let resolve = |k: &mut usize| *k = t.labels[*k];
        for op in &mut code {
            match op {
                Op::Branch(BranchOp::Switch(_, table, d)) => {
                    table.iter_mut().for_each(resolve);
                    resolve(d);
                }
                Op::Place(PlaceOp::Pick(_, _, table)) => table.iter_mut().for_each(resolve),
                Op::Branch(BranchOp::While(targets, _)) | Op::Branch(BranchOp::For(_, targets)) => {
                    resolve(&mut targets.next);
                    resolve(&mut targets.end);
                }
                Op::Invoke(InvokeOp::Drop(_, _, k))
                | Op::Branch(BranchOp::Jump(k))
                | Op::Branch(BranchOp::Unless(k, _))
                | Op::Branch(BranchOp::Logic(_, k))
                | Op::Branch(BranchOp::Exits(k))
                | Op::Construct(ConstructOp::CheckDrop(_, k))
                | Op::Construct(ConstructOp::Build(_, k))
                | Op::Construct(ConstructOp::Append(k))
                | Op::Branch(BranchOp::Next(k, _)) => resolve(k),
                _ => {}
            }
        }
        code
    }
}

fn leaf(e: &Expr) -> bool {
    matches!(e.kind, E::Local(_) | E::Lit(_) | E::Const(_) | E::FnRef(_))
}

impl<'m> Translation<'_, 'm> {
    fn emit(&mut self, op: Op<'m>) {
        self.todo.push(Emit(op));
    }
    fn label(&mut self) -> usize {
        self.labels.push(0);
        self.labels.len() - 1
    }
    fn branch(&mut self, c: &'m Expr, t: &'m Block, f: &'m Block, value: bool) {
        let other = self.label();
        let end = self.label();
        self.todo.extend([
            WExpr(c),
            Emit(Op::Branch(BranchOp::Unless(other, c.span))),
            WBlock(t, value),
            Emit(Op::Branch(BranchOp::Jump(end))),
            Label(other),
            WBlock(f, value),
            Label(end),
        ]);
    }
    fn statement(&mut self, stmts: &'m [Stmt], k: usize) {
        let s = &stmts[k];
        let at = s.span;
        match &s.kind {
            S::Let(l, x) => self.todo.extend([WExpr(x), Emit(Op::Place(PlaceOp::Let(*l)))]),
            S::Alias(l, p) => self.todo.extend([WPlace(p, at), Emit(Op::Place(PlaceOp::Alias(*l)))]),
            S::Assign(onsa_core::Place::Local(l), x) => {
                self.todo.extend([WExpr(x), Emit(Op::Place(PlaceOp::Set(*l, at)))])
            }
            S::Assign(p, x) => {
                // Check indices first. A field-only RHS may restore the root.
                let pre = p.indexed();
                if pre {
                    self.todo.push(WPlace(p, at));
                }
                self.todo.push(WExpr(x));
                if !pre {
                    self.todo.push(WPlace(p, at));
                }
                self.emit(Op::Place(PlaceOp::Write(at, pre)));
            }
            S::Expr(x) => {
                self.chain(x);
                self.emit(Op::Place(PlaceOp::Discard(x.span)));
            }
            S::If(c, t, f) => self.branch(c, t, f, false),
            S::While(c, b) => {
                let start = self.label();
                let next = self.label();
                let end = self.label();
                self.todo.extend([
                    Label(start),
                    WExpr(c),
                    Emit(Op::Branch(BranchOp::While(Loop { next, end }, c.span))),
                    WBlock(b, false),
                    Label(next),
                    Emit(Op::Branch(BranchOp::Next(start, c.span))),
                    Label(end),
                ]);
            }
            S::ForRange { lo, hi, body, .. } => {
                let start = self.label();
                let next = self.label();
                let end = self.label();
                self.todo.extend([
                    WExpr(lo),
                    WExpr(hi),
                    Emit(Op::Branch(BranchOp::For(s, Loop { next, end }))),
                    Label(start),
                    WBlock(body, false),
                    Label(next),
                    Emit(Op::Branch(BranchOp::Next(start, at))),
                    Label(end),
                ]);
            }
            S::Break(n) => self.emit(Op::JumpLoop(false, *n)),
            S::Continue(n) => self.emit(Op::JumpLoop(true, *n)),
            S::Leave(x) | S::Return(x) => {
                self.todo.push(x.as_ref().map_or(Emit(Op::Value(ValueOp::Unit)), WExpr));
                self.emit(if matches!(s.kind, S::Leave(_)) { Op::Leave } else { Op::Return });
            }
            S::Drop { place, .. } => {
                let end = self.label();
                let pair = onsa_core::walk::overwritten(stmts, k);
                self.todo.extend([
                    Emit(Op::Construct(ConstructOp::CheckDrop(s, end))),
                    WPlace(place, at),
                    Emit(Op::Invoke(InvokeOp::Drop(s, pair, end))),
                    Emit(Op::Construct(ConstructOp::Finish(place, pair))),
                    Label(end),
                ]);
            }
        }
    }
    fn index(&mut self, x: &'m Expr, b: Bounds, at: Span) {
        let source = if leaf(x) {
            Source::Leaf
        } else {
            self.todo.push(WExpr(x));
            Source::Stack
        };
        self.emit(Op::Place(PlaceOp::Index(b, at, x, source)));
    }
    fn place(&mut self, p: &'m Place, at: Span) {
        use onsa_core::Place as P;
        match p {
            P::Local(l) => self.emit(Op::Place(PlaceOp::Addr(*l, at))),
            P::Field(b, i) => self.todo.extend([WPlace(b, at), Emit(Op::Place(PlaceOp::Field(*i, at)))]),
            P::Payload(b, t, i) => self.todo.extend([WPlace(b, at), Emit(Op::Place(PlaceOp::Payload(*t, *i, at)))]),
            P::Index(b, x, s, bounds) => {
                self.todo.push(WPlace(b, at));
                self.index(x, *bounds, *s);
            }
            P::Pick { choice, alts } => {
                let end = self.label();
                let table: Vec<_> = alts.iter().map(|_| self.label()).collect();
                self.todo.extend([WExpr(choice), Emit(Op::Place(PlaceOp::Pick(p, at, table.clone())))]);
                for (k, alt) in table.into_iter().zip(alts) {
                    self.todo.extend([Label(k), WPlace(alt, at), Emit(Op::Branch(BranchOp::Jump(end)))]);
                }
                self.todo.push(Label(end));
            }
        }
    }
    // Lower a whole chain once. A temporary is consumed link by link;
    // a place keeps its projections and only the final leaf is copied.
    fn chain(&mut self, mut e: &'m Expr) -> bool {
        let mut links = vec![];
        while let E::Field { base, .. } | E::Index { base, .. } | E::Payload { base, .. } = &e.kind {
            links.push(e);
            e = base;
        }
        let place = match e.kind {
            E::Local(l) => {
                self.emit(Op::Place(PlaceOp::Addr(l, e.span)));
                true
            }
            E::ConstOnPath(c) if !self.it.m.const_(c).replicas.is_empty() => {
                // Read through all table dimensions before applying any
                // projections of the element itself.
                for _ in &self.it.m.const_(c).replicas {
                    let E::Index { index, .. } = &links.pop().expect("replica index").kind else { unreachable!() };
                    self.todo.push(WExpr(index));
                }
                self.emit(Op::Place(PlaceOp::Replica(c)));
                true
            }
            E::Const(c) => {
                self.emit(Op::Place(PlaceOp::Constant(c)));
                true
            }
            _ => {
                self.todo.push(WExpr(e));
                false
            }
        };
        for x in links.into_iter().rev() {
            if place {
                match &x.kind {
                    E::Field { index, .. } => self.emit(Op::Place(PlaceOp::Field(*index, x.span))),
                    E::Payload { tag, index, .. } => self.emit(Op::Place(PlaceOp::Payload(*tag, *index, x.span))),
                    E::Index { index, bounds, .. } => self.index(index, *bounds, x.span),
                    _ => unreachable!(),
                }
            } else {
                if let E::Index { index, .. } = &x.kind {
                    self.todo.push(WExpr(index));
                }
                self.emit(Op::Place(PlaceOp::Temporary(x)));
            }
        }
        place
    }
    fn arg(&mut self, mode: Mode, x: &'m Expr) {
        if self.it.by_place(mode, x) {
            self.chain(x);
        } else {
            self.todo.push(WExpr(x));
        }
    }
    fn expr(&mut self, e: &'m Expr) {
        self.it.check_depth(e.ty, 0, e.span);
        let op = match &e.kind {
            E::Local(_) | E::Lit(_) | E::Const(_) | E::ConstOnPath(_) | E::FnRef(_) => Op::Value(ValueOp::Leaf(e)),
            E::Unset => Op::Value(ValueOp::Unset(e)),
            E::Unary(_, x) | E::EventRead(x, _) | E::Cast(x) | E::AsClosure(x) | E::Repeat { elem: x, .. } => {
                self.todo.push(WExpr(x));
                Op::Value(ValueOp::Apply(e))
            }
            E::Binary { lhs, rhs, .. } | E::Cmp { lhs, rhs, .. } => {
                // Only a trailing run of leaves can be read by the operation.
                let operands = if !leaf(rhs) {
                    self.todo.extend([WExpr(lhs), WExpr(rhs)]);
                    Operands::Stack
                } else if leaf(lhs) {
                    Operands::BothLeaves
                } else {
                    self.todo.push(WExpr(lhs));
                    Operands::RightLeaf
                };
                Op::Value(ValueOp::Two(e, operands))
            }
            E::Block(b) => return self.todo.push(WBlock(b, true)),
            E::IfExpr { cond, then, else_ } => return self.branch(cond, then, else_, true),
            E::Logic { .. } | E::Switch { .. } | E::Exits { .. } | E::Build { .. } => return self.control(e),
            E::RefOf(p) => {
                self.todo.push(WPlace(p, e.span));
                Op::Place(PlaceOp::RefOf)
            }
            E::Move(p) | E::Dup(p) => {
                self.todo.push(WPlace(p, e.span));
                Op::Place(PlaceOp::Read(e))
            }
            E::Field { .. } | E::Payload { .. } | E::Index { .. } => {
                if !self.chain(e) {
                    return;
                }
                Op::Place(PlaceOp::Read(e))
            }
            E::Tag(x) => {
                self.chain(x);
                Op::Place(PlaceOp::Tag(e))
            }
            E::SpanOf(x) => {
                self.chain(x);
                Op::Place(PlaceOp::Sequence(e.span))
            }
            E::Call { callee, args } => {
                let g = match callee {
                    Callee::Fn(g) => Some(*g),
                    Callee::Value(x) => {
                        self.todo.extend([WExpr(x), Emit(Op::Invoke(InvokeOp::Callable(x.span)))]);
                        None
                    }
                };
                for a in args {
                    self.arg(a.mode, &a.expr);
                }
                Op::Invoke(InvokeOp::Call(g, args.len(), e.span))
            }
            E::Prim { prim, args } => {
                for (i, a) in args.iter().enumerate() {
                    if crate::prim::sequence(prim, i) {
                        self.arg(a.mode, &a.expr);
                        self.emit(Op::Place(PlaceOp::Sequence(a.expr.span)));
                    } else {
                        self.todo.push(WExpr(&a.expr));
                    }
                }
                Op::Invoke(if *prim == onsa_core::prim::Prim::Check { InvokeOp::Check(e) } else { InvokeOp::Prim(e) })
            }
            E::Closure { caps, .. } => {
                for x in caps {
                    self.it.check_depth(x.ty, 1, e.span);
                    self.arg(Mode::Borrow, x);
                }
                Op::Construct(ConstructOp::Pack(e, caps.len()))
            }
            E::Tuple(xs) | E::Array(xs) | E::Variant { fields: xs, .. } => {
                self.todo.extend(xs.iter().map(WExpr));
                Op::Construct(ConstructOp::Pack(e, xs.len()))
            }
            E::Event { fields, .. } => {
                self.todo.extend(fields.iter().map(WExpr));
                Op::Construct(ConstructOp::Pack(e, fields.len()))
            }
            E::Struct { fields, .. } => {
                for (_, x) in fields {
                    self.todo.push(WExpr(x));
                }
                Op::Construct(ConstructOp::Pack(e, fields.len()))
            }
            E::Panic { shown, .. } => {
                if let [l, r] = shown.as_slice() {
                    self.todo.extend([WExpr(l), Emit(Op::Show(l)), WExpr(r)]);
                }
                Op::Panic(e)
            }
        };
        self.emit(op);
    }

    fn control(&mut self, e: &'m Expr) {
        match &e.kind {
            E::Logic { lhs, rhs, .. } => {
                let end = self.label();
                self.todo.extend([
                    WExpr(lhs),
                    Emit(Op::Branch(BranchOp::Logic(e, end))),
                    WExpr(rhs),
                    Emit(Op::Value(ValueOp::Apply(e))),
                    Label(end),
                ]);
            }
            E::Switch { scrutinee, arms, default } => {
                self.chain(scrutinee);
                let end = self.label();
                let d = self.label();
                let table: Vec<_> = arms.iter().map(|_| self.label()).collect();
                self.emit(Op::Branch(BranchOp::Switch(e, table.clone(), d)));
                for (k, (_, b)) in table.into_iter().zip(arms) {
                    self.todo.extend([Label(k), WBlock(b, true), Emit(Op::Branch(BranchOp::Jump(end)))]);
                }
                self.todo.push(Label(d));
                if let Some(b) = default {
                    self.todo.push(WBlock(b, true));
                }
                self.todo.push(Label(end));
            }
            E::Exits { arms } => {
                let end = self.label();
                self.emit(Op::Branch(BranchOp::Exits(end)));
                for b in arms {
                    self.todo.push(WBlock(b, false));
                }
                self.todo.extend([Emit(Op::Branch(BranchOp::Fallthrough(e))), Label(end)]);
            }
            E::Build { body, .. } => {
                let start = self.label();
                let end = self.label();
                self.todo.extend([
                    Emit(Op::Construct(ConstructOp::Build(e, end))),
                    Label(start),
                    WBlock(body, true),
                    Emit(Op::Construct(ConstructOp::Append(start))),
                    Label(end),
                ]);
            }
            _ => unreachable!(),
        }
    }
}

#[cfg(test)]
mod tests;
