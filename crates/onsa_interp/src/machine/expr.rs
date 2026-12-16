use super::*;
use crate::numeric::bool_of;
use onsa_core::{Callee, ExprKind, LogicOp};

impl<'m> Machine<'_, 'm> {
    // Only a leaf can resume here. All other expressions go back to the loop.
    #[inline]
    pub(super) fn after(&mut self, c: Cont<'m>, e: &'m Expr) -> R<()> {
        self.child(e)?;
        if self.current.is_none() {
            return self.resume(c);
        }
        self.tasks.push(Task::Cont(c));
        Ok(())
    }

    pub(super) fn child(&mut self, e: &'m Expr) -> R<()> {
        if let Some(v) = self.leaf(e)? {
            self.push(v);
        } else {
            self.current = Some(e);
        }
        Ok(())
    }

    #[inline]
    fn leaf(&mut self, e: &Expr) -> R<Option<Value>> {
        use ExprKind::*;
        let v = match &e.kind {
            Lit(l) => self.it.eval_lit(l, e.ty, e.span),
            Local(l) => self.it.eval_local(self.frame(), *l, e.span)?,
            Const(c) => self.it.const_val(*c)?,
            FnRef(g) => Value::Fn(*g),
            _ => return Ok(None),
        };
        Ok(Some(v))
    }

    pub(super) fn eval(&mut self, e: &'m Expr) -> R<()> {
        use ExprKind::*;
        match &e.kind {
            Unset => self.push(crate::value::unset(self.it.m, &self.it.states, e.ty)),
            Unary(_, x) | Cast(x) | AsClosure(x) => return self.after(Cont::Apply(e), x),
            Binary { lhs, rhs, .. } | Cmp { lhs, rhs, .. } => {
                if let Some(v) = self.leaf(lhs)? {
                    return self.right(e, v, rhs);
                }
                self.tasks.push(Task::Cont(Cont::Right(e, rhs)));
                self.current = Some(lhs);
            }
            IfExpr { cond, then, else_ } => return self.after(Cont::Branch(cond.span, then, else_), cond),
            Logic { lhs, .. } => return self.after(Cont::Select(e), lhs),
            Switch { scrutinee, .. } => return self.after(Cont::Select(e), scrutinee),
            Block(b) => self.tasks.push(Task::Block(b, 0)),
            Exits { arms } => {
                self.tasks.push(Task::Mark(Mark::Exits(self.ops.len(), e)));
                self.tasks.push(Task::Cont(Cont::Arm(arms)));
            }
            Call { callee: Callee::Value(x), .. } => return self.after(Cont::Args(e, 0), x),
            Call { .. } => return self.args(e, 0),
            _ => {
                let v = self.it.eval(self.frame(), e)?;
                self.push(v);
            }
        }
        Ok(())
    }

    #[inline]
    pub(super) fn right(&mut self, e: &'m Expr, lhs: Value, rhs: &'m Expr) -> R<()> {
        if let Some(v) = self.leaf(rhs)? {
            return self.binary(e, lhs, v);
        }
        self.push(lhs);
        self.tasks.push(Task::Cont(Cont::Apply(e)));
        self.current = Some(rhs);
        Ok(())
    }

    #[inline]
    fn binary(&mut self, e: &Expr, lhs: Value, rhs: Value) -> R<()> {
        let it = self.it;
        let v = match &e.kind {
            ExprKind::Binary { op, overflow, .. } => {
                it.binary(*op, *overflow, lhs, rhs, e.span).or_else(|s| it.own_panic(e, s))?
            }
            ExprKind::Cmp { op, .. } => Value::Bool(it.compare(*op, &lhs, &rhs, e.span)?),
            _ => unreachable!(),
        };
        self.push(v);
        Ok(())
    }

    pub(super) fn apply(&mut self, e: &Expr) -> R<()> {
        use ExprKind::*;
        let v = self.pop();
        let it = self.it;
        let at = e.span;
        let result = match &e.kind {
            Unary(op, _) => it.unary(*op, v, at).or_else(|s| it.own_panic(e, s))?,
            Binary { .. } | Cmp { .. } => {
                let lhs = self.pop();
                return self.binary(e, lhs, v);
            }
            Cast(x) => it.cast(v, it.kind(x.ty), it.kind(e.ty), at)?,
            Logic { rhs, .. } => Value::Bool(bool_of(&v, rhs.span)),
            AsClosure(x) => match v {
                Value::Fn(fn_) => Value::Closure { fn_, caps: [].into() },
                _ => internal(x.span, "a value as a closure of no function"),
            },
            _ => unreachable!(),
        };
        self.push(result);
        Ok(())
    }

    pub(super) fn select(&mut self, e: &'m Expr) -> R<()> {
        let v = self.pop();
        match &e.kind {
            ExprKind::Logic { op, lhs, rhs } => {
                if bool_of(&v, lhs.span) == (*op == LogicOp::And) {
                    return self.after(Cont::Apply(e), rhs);
                }
                self.push(v);
            }
            ExprKind::Switch { arms, default, .. } => {
                let Value::Enum { tag, .. } = v else { internal(e.span, "switch on a non-enum") };
                let b = arms.iter().find(|(t, _)| *t == tag).map(|(_, b)| b).or(default.as_ref());
                let Some(b) = b else { internal(e.span, "switch without a matching arm") };
                self.tasks.push(Task::Block(b, 0));
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    pub(super) fn args(&mut self, e: &'m Expr, k: usize) -> R<()> {
        let ExprKind::Call { callee, args } = &e.kind else { unreachable!() };
        if k == 0
            && let Callee::Value(x) = callee
            && !matches!(self.ops.last(), Some(Operand::Val(Value::Fn(_) | Value::Closure { .. })))
        {
            internal(x.span, "a call of a value of no function type");
        }
        for (i, a) in args.iter().enumerate().skip(k) {
            if let Some(p) = self.it.arg_place(a.mode, &a.expr) {
                let pr = self.it.resolve_place(self.frame(), &p, a.expr.span)?;
                self.ops.push(Operand::Arg(ArgVal::Place(pr)));
            } else {
                self.child(&a.expr)?;
                if self.current.is_some() {
                    self.tasks.push(Task::Cont(Cont::Args(e, i + 1)));
                    return Ok(());
                }
            }
        }
        let mut values: Vec<_> = self
            .ops
            .drain(self.ops.len() - args.len()..)
            .map(|op| match op {
                Operand::Val(v) => ArgVal::Val(v),
                Operand::Arg(a) => a,
            })
            .collect();
        let g = match callee {
            Callee::Fn(g) => *g,
            Callee::Value(_) => match self.pop() {
                Value::Fn(g) => g,
                Value::Closure { fn_, caps } => {
                    values.extend(caps.iter().cloned());
                    fn_
                }
                _ => unreachable!(),
            },
        };
        self.call(g, values, e.span)
    }
}
