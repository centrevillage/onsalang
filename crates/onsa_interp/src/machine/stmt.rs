use super::*;
use crate::numeric::{bool_of, int_kind_of, int_of};
use crate::place::Loc;
use crate::value::{Slot, int_value, slot};
use onsa_core::{IntKind, Place, StmtKind};

pub(super) enum Cont<'m> {
    Discard,
    Statement(&'m Stmt),
    Branch(Span, &'m Block, &'m Block),
    Arm(&'m [Block]),
    Right(&'m Expr, &'m Expr),
    Apply(&'m Expr),
    Hi(&'m Stmt, &'m Expr),
    Select(&'m Expr),
    Children(&'m Expr, usize),
    DropAfter(&'m Place, bool),
}

pub(super) enum Next<'m> {
    While(&'m Stmt, &'m Expr),
    For(Box<Range<'m>>),
}

pub(super) struct Range<'m> {
    var: Slot,
    kind: IntKind,
    i: i128,
    end: i128,
    body: &'m Block,
    span: Span,
}

impl<'m> Machine<'_, 'm> {
    pub(super) fn block(&mut self, b: &'m Block, k: usize) -> R<()> {
        let Some(s) = b.stmts.get(k) else {
            return self.value(b.value.as_deref());
        };
        self.tasks.push(Task::Block(b, k + 1));
        use StmtKind::*;
        let c = Cont::Statement(s);
        match &s.kind {
            Let(_, e) | Assign(Place::Local(_), e) => self.after(c, e),
            Expr(e) => self.after(Cont::Discard, e),
            If(cond, t, f) => {
                self.tasks.push(Task::Cont(Cont::Discard));
                self.after(Cont::Branch(cond.span, t, f), cond)
            }
            While(cond, _) => self.after(c, cond),
            ForRange { lo, hi, .. } => self.after(Cont::Hi(s, hi), lo),
            Return(Some(e)) | Leave(Some(e)) => self.after(c, e),
            Return(e) | Leave(e) => {
                self.tasks.push(Task::Cont(c));
                self.value(e.as_ref())
            }
            Break(n) => Err(Signal::Break(*n)),
            Continue(n) => Err(Signal::Continue(*n)),
            Drop { place, when, via } => {
                let paired = onsa_core::walk::overwritten(&b.stmts, k);
                if let Some((g, v)) = self.it.start_drop(self.frame(), place, *when, *via, s.span, paired)? {
                    self.tasks.push(Task::Cont(Cont::DropAfter(place, paired)));
                    return self.call(g, vec![ArgVal::Val(v)], s.span);
                }
                Ok(())
            }
            Alias(..) | Assign(..) => self.it.exec(self.frame(), s, false),
        }
    }

    fn value(&mut self, e: Option<&'m Expr>) -> R<()> {
        if let Some(e) = e {
            return self.child(e);
        }
        self.push(Value::Unit);
        Ok(())
    }

    pub(super) fn resume(&mut self, c: Cont<'m>) -> R<()> {
        match c {
            Cont::Discard => drop(self.pop()),
            Cont::Statement(s) => return self.statement(s),
            Cont::Branch(at, t, f) => {
                let b = if bool_of(&self.pop(), at) { t } else { f };
                self.tasks.push(Task::Block(b, 0));
            }
            Cont::Arm(arms) => {
                if let Some((b, rest)) = arms.split_first() {
                    self.tasks.push(Task::Cont(Cont::Arm(rest)));
                    self.tasks.push(Task::Cont(Cont::Discard));
                    self.tasks.push(Task::Block(b, 0));
                }
            }
            Cont::Right(e, rhs) => {
                let lhs = self.pop();
                return self.right(e, lhs, rhs);
            }
            Cont::Apply(e) => return self.apply(e),
            Cont::Hi(s, hi) => return self.after(Cont::Statement(s), hi),
            Cont::Select(e) => return self.select(e),
            Cont::Children(e, k) => return self.children(e, k),
            Cont::DropAfter(p, paired) => {
                self.pop();
                Interp::finish_drop(self.frame(), p, paired);
            }
        }
        Ok(())
    }

    fn statement(&mut self, s: &'m Stmt) -> R<()> {
        use StmtKind::*;
        let v = self.pop();
        let span = s.span;
        match &s.kind {
            Let(l, _) => {
                self.frame().locals[l.0 as usize] = Some(Loc::Slot(slot(v)));
                self.frame().part(*l, false);
            }
            Assign(p, _) => return self.it.assign(self.frame(), p, v, span),
            Return(_) => return Err(Signal::Return(v)),
            Leave(_) => return Err(Signal::Leave(v)),
            While(cond, body) => {
                if bool_of(&v, cond.span) {
                    self.iteration(Next::While(s, cond), body);
                }
            }
            ForRange { local, body, inclusive, .. } => {
                let lo = self.pop();
                let kind = int_kind_of(&lo, span);
                let i = int_of(&lo, kind, span);
                let end = int_of(&v, kind, span) + i128::from(*inclusive);
                let var = slot(lo);
                self.frame().locals[local.0 as usize] = Some(Loc::Slot(var.clone()));
                self.range(Box::new(Range { var, kind, i, end, body, span }));
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    fn iteration(&mut self, next: Next<'m>, b: &'m Block) {
        self.tasks.push(Task::Mark(Mark::Loop(self.ops.len(), next)));
        self.tasks.push(Task::Block(b, 0));
    }

    fn range(&mut self, mut r: Box<Range<'m>>) {
        if r.i < r.end {
            *r.var.borrow_mut() = int_value(r.kind, r.i);
            r.i += 1;
            let body = r.body;
            self.iteration(Next::For(r), body);
        }
    }

    // A jump in the condition is outside this loop's mark (§7).
    pub(super) fn next(&mut self, next: Next<'m>) -> R<()> {
        let at = match &next {
            Next::While(_, c) => c.span,
            Next::For(r) => r.span,
        };
        self.it.spend(1, at)?;
        match next {
            Next::While(s, c) => self.after(Cont::Statement(s), c),
            Next::For(r) => {
                self.range(r);
                Ok(())
            }
        }
    }
}
