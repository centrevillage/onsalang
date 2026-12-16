use super::*;
use crate::numeric::bool_of;
use crate::place::Loc;
use crate::prim::{Primitive, sequence};
use crate::value::{ArrayData, Slot, int_value, slot};
use onsa_core::{CTy, Callee, ExprKind, IntKind, LogicOp, Mode, TyKind};

impl Operand {
    fn argument(self) -> ArgVal {
        match self {
            Self::Val(v) => ArgVal::Val(v),
            Self::Place(r) => ArgVal::Place(r),
            Self::Shown(_) => unreachable!(),
        }
    }
}

pub(super) struct Building<'m> {
    var: Slot,
    n: u32,
    elem: CTy,
    body: &'m onsa_core::Block,
    pub(super) out: Vec<Value>,
    pub(super) span: Span,
    pub(super) call: bool,
}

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
    pub(super) fn leaf(&mut self, e: &Expr) -> R<Option<Value>> {
        use ExprKind::*;
        let v = match &e.kind {
            Lit(l) => self.it.eval_lit(l, e.ty, e.span),
            Local(l) => self.it.eval_local(self.frame(), *l, e)?,
            Const(c) => self.it.const_val(*c, e.span)?,
            FnRef(g) => Value::Fn(*g),
            _ if shallow(e, SHALLOW) => self.at_once(e)?,
            _ => return Ok(None),
        };
        Ok(Some(v))
    }

    /// The value of `e`, [`shallow`] (W9-11 E1c): without the loop, so the
    /// Rust calls nest by its fuel and not by the program. The leaves are
    /// read here again, not by [`Self::leaf`]: its `Option` in this
    /// recursion took back what the path gains (`w_ops` 1.37 -> 1.58).
    fn at_once(&mut self, e: &Expr) -> R<Value> {
        use ExprKind::*;
        match &e.kind {
            Binary { lhs, rhs, .. } | Cmp { lhs, rhs, .. } => {
                let a = self.at_once(lhs)?;
                let b = self.at_once(rhs)?;
                self.two(e, a, b)
            }
            Lit(l) => Ok(self.it.eval_lit(l, e.ty, e.span)),
            Local(l) => self.it.eval_local(self.frame(), *l, e),
            Const(c) => self.it.const_val(*c, e.span),
            _ => unreachable!(),
        }
    }

    pub(super) fn eval(&mut self, e: &'m Expr) -> R<()> {
        use ExprKind::*;
        match &e.kind {
            Unset => self.push(crate::value::unset(self.it.m, &self.it.states, e.ty)),
            Unary(_, x) | Cast(x) | AsClosure(x) | Repeat { elem: x, .. } => return self.after(Cont::Apply(e), x),
            Binary { lhs, rhs, .. } | Cmp { lhs, rhs, .. } => {
                if let Some(v) = self.leaf(lhs)? {
                    return self.right(e, v, rhs);
                }
                self.tasks.push(Task::Cont(Cont::Right(e, rhs)));
                self.current = Some(lhs);
            }
            IfExpr { cond, then, else_ } => return self.after(Cont::Branch(cond.span, then, else_), cond),
            Logic { lhs, .. } => return self.after(Cont::Select(e), lhs),
            Switch { scrutinee, .. } => {
                self.tasks.push(Task::Cont(Cont::Select(e)));
                return self.chain(scrutinee, Use::Read(e));
            }
            Block(b) => self.tasks.push(Task::Block(b, 0)),
            Exits { arms } => {
                self.tasks.push(Task::Mark(Mark::Exits(self.ops.len(), e)));
                self.tasks.push(Task::Cont(Cont::Arm(arms)));
            }
            Call { callee: Callee::Value(x), .. } => return self.after(Cont::Children(e, 0), x),
            Call { .. } | Closure { .. } | Tuple(_) | Struct { .. } | Variant { .. } | Array(_) | Panic { .. } => {
                return self.children(e, 0);
            }
            Build { var, n, body, call } => {
                let TyKind::Array(elem, _) = self.it.kind(e.ty) else {
                    internal(e.span, "a `Build` of a type not an array")
                };
                self.it.array_steps(*elem, *n, e.span)?;
                let i = slot(int_value(IntKind::U32, 0));
                self.frame().locals[var.0 as usize] = Some(Loc::Slot(i.clone()));
                self.build_next(Box::new(Building {
                    var: i,
                    n: *n,
                    elem: *elem,
                    body,
                    call: *call,
                    span: e.span,
                    out: Vec::with_capacity(*n as usize),
                }));
            }
            Move(p) | Dup(p) => return self.place(p, e.span, Use::Read(e)),
            Field { base, .. } | Index { base, .. } | Payload { base, .. } | Tag(base) | SpanOf(base) => {
                return self.chain(base, Use::Read(e));
            }
            Lit(_) | Local(_) | Const(_) | FnRef(_) => unreachable!(),
            Prim { .. } => return self.children(e, 0),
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
        let v = self.two(e, lhs, rhs)?;
        self.push(v);
        Ok(())
    }

    #[inline]
    fn two(&self, e: &Expr, lhs: Value, rhs: Value) -> R<Value> {
        let it = self.it;
        match &e.kind {
            ExprKind::Binary { op, overflow, .. } => {
                it.binary(*op, *overflow, lhs, rhs, e.span).or_else(|s| it.own_panic(e, s))
            }
            ExprKind::Cmp { op, .. } => Ok(Value::Bool(it.compare(*op, &lhs, &rhs, e.span)?)),
            _ => unreachable!(),
        }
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
            Repeat { elem, n } => it.repeat(elem, *n, v)?,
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
                let Value::U32(tag) = v else { unreachable!() };
                let b = arms.iter().find(|(t, _)| *t == tag).map(|(_, b)| b).or(default.as_ref());
                let Some(b) = b else { internal(e.span, "switch without a matching arm") };
                self.tasks.push(Task::Block(b, 0));
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    // k children already on the operand stack, in source order. Only a
    // non-leaf needs a continuation. Captures use the borrowed argument path.
    pub(super) fn children(&mut self, e: &'m Expr, mut k: usize) -> R<()> {
        use ExprKind::*;
        if k == 0
            && let Call { callee: Callee::Value(x), .. } = &e.kind
            && !matches!(self.ops.last(), Some(Operand::Val(Value::Fn(_) | Value::Closure { .. })))
        {
            internal(x.span, "a call of a value of no function type");
        }
        loop {
            let next = match &e.kind {
                Tuple(xs) | Array(xs) | Variant { fields: xs, .. } => xs.get(k).map(|x| (x, None)),
                Struct { fields, .. } => fields.get(k).map(|(_, x)| (x, None)),
                Closure { caps, .. } => caps.get(k).map(|x| (x, Some(Mode::Borrow))),
                Call { args, .. } => args.get(k).map(|a| (&a.expr, Some(a.mode))),
                Prim { prim, args } => {
                    if k > 0 && sequence(prim, k - 1) {
                        let arg = self.ops.pop().unwrap().argument();
                        self.push(self.it.seq_of_arg(arg, args[k - 1].expr.span)?);
                    }
                    args.get(k).map(|a| (&a.expr, sequence(prim, k).then_some(a.mode)))
                }
                Panic { shown, .. } if shown.len() == 2 => {
                    // Render the left before evaluating the right, as in eval_panic.
                    if k == 1 {
                        let left = self.it.shown(&shown[0], &self.pop());
                        self.ops.push(Operand::Shown(left));
                    }
                    shown.get(k).map(|x| (x, None))
                }
                Panic { .. } => None,
                _ => unreachable!(),
            };
            let Some((x, mode)) = next else { break };
            k += 1;
            if mode.is_some_and(|m| self.it.by_place(m, x)) {
                self.chain(x, Use::Argument(e, k))?;
            } else {
                self.child(x)?;
                if self.current.is_some() {
                    self.tasks.push(Task::Cont(Cont::Children(e, k)));
                }
            }
            if self.current.is_some() {
                return Ok(());
            }
        }
        self.assemble(e, k)
    }

    fn assemble(&mut self, e: &Expr, k: usize) -> R<()> {
        use ExprKind::*;
        let v = match &e.kind {
            Call { callee, .. } => {
                let args = self.arguments(k);
                return self.invoke(callee, args, e.span);
            }
            Prim { prim, args } => {
                let vs = self.values(k).collect();
                match self.it.primitive(prim, args, vs, e)? {
                    Primitive::Value(v) => v,
                    Primitive::Soft(g, args) => return self.call(g, args, e.span),
                }
            }
            Closure { fn_, .. } => Value::Closure { fn_: *fn_, caps: self.arguments(k).into() },
            Panic { msg, origin, shown } => {
                let values = if let [_, r] = shown.as_slice() {
                    let right = self.it.shown(r, &self.pop());
                    let Some(Operand::Shown(left)) = self.ops.pop() else { unreachable!() };
                    Some([left, right])
                } else {
                    None
                };
                return Err(self.it.panic_signal(*msg, *origin, values, e.span));
            }
            Struct { fields, .. } => {
                let mut out = Vec::with_capacity(k);
                for ((index, _), value) in fields.iter().zip(self.values(k)) {
                    if *index as usize == out.len() {
                        out.push(value);
                    } else {
                        out.resize(k, Value::Unit);
                        out[*index as usize] = value;
                    }
                }
                Value::Struct(out)
            }
            Tuple(_) => Value::Tuple(self.values(k).collect()),
            Variant { tag, .. } => Value::Enum { tag: *tag, fields: self.values(k).collect() },
            Array(_) => self.it.array(e, self.values(k).collect()),
            _ => unreachable!(),
        };
        self.push(v);
        Ok(())
    }

    fn values(&mut self, k: usize) -> impl Iterator<Item = Value> + '_ {
        self.ops.drain(self.ops.len() - k..).map(|op| {
            let Operand::Val(v) = op else { unreachable!() };
            v
        })
    }

    fn arguments(&mut self, k: usize) -> Vec<ArgVal> {
        self.ops.drain(self.ops.len() - k..).map(Operand::argument).collect()
    }

    fn invoke(&mut self, callee: &Callee, mut values: Vec<ArgVal>, site: Span) -> R<()> {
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
        self.call(g, values, site)
    }

    pub(super) fn build_next(&mut self, b: Box<Building<'m>>) {
        let k = b.out.len();
        if k == b.n as usize {
            self.push(Value::Array(ArrayData::from_values(b.elem, b.out, Some(b.span))));
        } else {
            *b.var.borrow_mut() = int_value(IntKind::U32, k as i128);
            let body = b.body;
            self.tasks.push(Task::Mark(Mark::Build(self.ops.len(), b)));
            self.tasks.push(Task::Block(body, 0));
        }
    }
}
/// The operators one over another that [`Machine::at_once`] takes
/// (`(a + b) % n` has two): a try of [`shallow`] reads at most 31 nodes.
const SHALLOW: u32 = 4;

/// Whether `e` is a tree of binary operators and comparisons on leaves, at
/// most `fuel` of them one over another.
fn shallow(e: &Expr, fuel: u32) -> bool {
    use ExprKind::*;
    match &e.kind {
        Lit(_) | Local(_) | Const(_) => true,
        Binary { lhs, rhs, .. } | Cmp { lhs, rhs, .. } => fuel > 0 && shallow(lhs, fuel - 1) && shallow(rhs, fuel - 1),
        _ => false,
    }
}
