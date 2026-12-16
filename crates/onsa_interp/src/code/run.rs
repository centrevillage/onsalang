//! Each mark saves an operand height. Only unwinding to that mark can
//! resume its caller, loop or Exits, after discarding partial operands.
use super::*;
use crate::calls::out_of_call;
use crate::numeric::{bool_of, int_kind_of, int_of};
use crate::place::{Loc, PlaceRef};
use crate::prim::Primitive;
use crate::value::{Slot, int_value, slot};
use crate::{Signal, internal};
use onsa_core::{IntKind, LogicOp, TyKind};

struct Range(Slot, IntKind, i128, i128);
struct Building<'m> {
    index: Slot,
    n: u32,
    out: Vec<Value>,
    expr: &'m Expr,
    call: bool,
}
enum Mark<'m> {
    Call(FnId, Span, bool),
    Loop(Loop, Option<Box<Range>>),
    Exits(usize),
    Build(Box<Building<'m>>),
    Shown(String),
}
fn value(a: A) -> Value {
    let A::Val(v) = a else { unreachable!() };
    v
}
fn place(a: A) -> PlaceRef {
    let A::Place(p) = a else { unreachable!() };
    p
}

impl<'m> Interp<'m> {
    pub(crate) fn execute_body(&self, g: FnId, args: Vec<A>) -> R<Value> {
        self.execute(self.code(g), self.bind_params(g, args)?, Some(g))
    }

    #[inline]
    fn leaf_value(&self, f: &Frame, x: &Expr) -> R<Value> {
        match &x.kind {
            E::Local(l) => self.eval_local(f, *l, x),
            E::Lit(l) => Ok(self.eval_lit(l, x.ty, x.span)),
            E::Const(c) => self.const_val(*c, x.span),
            E::FnRef(g) => Ok(Value::Fn(*g)),
            _ => unreachable!(),
        }
    }

    fn pack(&self, e: &Expr, args: std::vec::Drain<'_, A>) -> Value {
        match &e.kind {
            E::Closure { fn_, .. } => Value::Closure { fn_: *fn_, caps: args.collect::<Vec<_>>().into() },
            E::Struct { fields, .. } => {
                let mut out = Vec::with_capacity(fields.len());
                for ((i, _), v) in fields.iter().zip(args.map(value)) {
                    if *i as usize == out.len() {
                        out.push(v);
                    } else {
                        out.resize(fields.len(), Value::Unit);
                        out[*i as usize] = v;
                    }
                }
                Value::Struct(out)
            }
            E::Array(_) => self.array(e, args.map(value).collect()),
            E::Tuple(_) => Value::Tuple(args.map(value).collect()),
            E::Variant { tag, .. } => Value::Enum { tag: *tag, fields: args.map(value).collect() },
            _ => unreachable!(),
        }
    }

    pub(super) fn execute<'i>(&'i self, code: &'i [Op<'m>], frame: Frame, entry: Option<FnId>) -> R<Value> {
        let mut run = Run { it: self, code, pc: 0, frame, stack: vec![], marks: vec![], calls: vec![] };
        loop {
            match run.dispatch() {
                Ok(v) => return Ok(v),
                Err(signal) => {
                    if let Err(s) = run.unwind(signal) {
                        return match (entry, s) {
                            (Some(_), Signal::Return(v)) => Ok(v),
                            (Some(g), Signal::Break(_) | Signal::Continue(_) | Signal::Leave(_)) => escaped(self, g),
                            (_, s) => Err(s),
                        };
                    }
                }
            }
        }
    }
}

fn escaped(it: &Interp, g: FnId) -> ! {
    internal(it.m.fn_(g).span, "a `break`, `continue` or `leave` outside its loop or `Exits`")
}

struct Run<'i, 'm> {
    it: &'i Interp<'m>,
    code: &'i [Op<'m>],
    pc: usize,
    frame: Frame,
    stack: Vec<A>,
    marks: Vec<(usize, Mark<'m>)>,
    calls: Vec<(&'i [Op<'m>], usize, Frame)>,
}

// Evaluate the operand (which can pop from the stack) before borrowing the stack to push.
macro_rules! push {
    ($run:ident, $v:expr) => {{
        let v = $v;
        $run.stack.push(A::Val(v));
    }};
}

impl<'i, 'm> Run<'i, 'm> {
    fn mark(&mut self, m: Mark<'m>) {
        self.marks.push((self.stack.len(), m));
    }

    fn pop(&mut self) -> Value {
        value(self.stack.pop().unwrap())
    }

    fn addr(&mut self) -> PlaceRef {
        place(self.stack.pop().unwrap())
    }

    fn dispatch(&mut self) -> R<Value> {
        loop {
            let op = &self.code[self.pc];
            self.pc += 1;
            match *op {
                Op::End if self.calls.is_empty() => return Ok(self.pop()),
                Op::End | Op::Return => return Err(Signal::Return(self.pop())),
                Op::Leave => return Err(Signal::Leave(self.pop())),
                Op::JumpLoop(cont, n) => return Err(if cont { Signal::Continue(n) } else { Signal::Break(n) }),
                Op::Unit | Op::Pop | Op::Leaf(_) | Op::Unset(_) | Op::Apply(_) | Op::Two(..) => self.eval_value(op)?,
                Op::Let(_)
                | Op::Set(..)
                | Op::Alias(_)
                | Op::Addr(..)
                | Op::Constant(_)
                | Op::Field(..)
                | Op::Payload(..)
                | Op::Index(..)
                | Op::Pick(..)
                | Op::Temporary(_)
                | Op::Read(_)
                | Op::Write(..)
                | Op::Discard(_)
                | Op::Sequence(_)
                | Op::Tag(_) => self.eval_place(op)?,
                Op::Unless(..)
                | Op::Jump(_)
                | Op::Logic(..)
                | Op::Switch(..)
                | Op::While(..)
                | Op::For(..)
                | Op::Next(..)
                | Op::Exits(_)
                | Op::Fallthrough(_) => self.branch(op)?,
                Op::Build(..) | Op::Append(_) | Op::Pack(..) | Op::CheckDrop(..) | Op::Finish(..) => {
                    self.construct(op)?
                }
                Op::Callable(_) | Op::Call(..) | Op::Prim(_) | Op::Drop(..) => self.invoke(op)?,
                Op::Show(l) => {
                    let text = self.it.shown(l, &self.pop());
                    self.mark(Mark::Shown(text));
                }
                Op::Panic(e) => {
                    let E::Panic { msg, origin, shown } = &e.kind else { unreachable!() };
                    let values = if let [_, r] = shown.as_slice() {
                        let right = self.it.shown(r, &self.pop());
                        let (_, Mark::Shown(left)) = self.marks.pop().unwrap() else { unreachable!() };
                        Some([left, right])
                    } else {
                        None
                    };
                    return Err(self.it.panic_signal(*msg, *origin, values, e.span));
                }
            }
        }
    }

    #[inline(always)]
    fn eval_value(&mut self, op: &Op<'m>) -> R<()> {
        match *op {
            Op::Unit => push!(self, Value::Unit),
            Op::Pop => drop(self.pop()),
            Op::Leaf(e) => push!(self, self.it.leaf_value(&self.frame, e)?),
            Op::Unset(e) => push!(self, crate::value::unset(self.it.m, &self.it.states, e.ty)),
            Op::Apply(e) => {
                let v = self.pop();
                push!(
                    self,
                    match &e.kind {
                        E::Unary(op, _) => self.it.unary(*op, v, e.span).or_else(|s| self.it.own_panic(e, s))?,
                        E::Cast(x) => self.it.cast(v, self.it.kind(x.ty), self.it.kind(e.ty), e.span)?,
                        E::Repeat { elem, n } => self.it.repeat(elem, *n, v)?,
                        E::Logic { rhs, .. } => Value::Bool(bool_of(&v, rhs.span)),
                        E::AsClosure(x) => match v {
                            Value::Fn(fn_) => Value::Closure { fn_, caps: [].into() },
                            _ => internal(x.span, "a value as a closure of no function"),
                        },
                        _ => unreachable!(),
                    }
                );
            }
            Op::Two(e, operands) => {
                let (l, r) = match &e.kind {
                    E::Binary { lhs, rhs, .. } | E::Cmp { lhs, rhs, .. } => (lhs, rhs),
                    _ => unreachable!(),
                };
                let (a, b) = match operands {
                    Operands::Stack => {
                        let b = self.pop();
                        (self.pop(), b)
                    }
                    Operands::RightLeaf => (self.pop(), self.it.leaf_value(&self.frame, r)?),
                    Operands::BothLeaves => (self.it.leaf_value(&self.frame, l)?, self.it.leaf_value(&self.frame, r)?),
                };
                push!(
                    self,
                    match &e.kind {
                        E::Binary { op, overflow, .. } =>
                            self.it.binary(*op, *overflow, a, b, e.span).or_else(|s| self.it.own_panic(e, s))?,
                        E::Cmp { op, .. } => Value::Bool(self.it.compare(*op, &a, &b, e.span)?),
                        _ => unreachable!(),
                    }
                );
            }

            _ => unreachable!(),
        }
        Ok(())
    }

    #[inline(always)]
    fn eval_place(&mut self, op: &Op<'m>) -> R<()> {
        match *op {
            Op::Let(l) => {
                self.frame.locals[l.0 as usize] = Some(Loc::Slot(slot(self.pop())));
                self.frame.part(l, false);
            }
            Op::Set(l, s) => {
                let v = self.pop();
                self.it.assign_local(&mut self.frame, l, v, s)?;
            }
            Op::Alias(l) => self.frame.locals[l.0 as usize] = Some(Loc::Alias(self.addr())),
            Op::Addr(l, s) => self.stack.push(A::Place(self.it.local_place(&self.frame, l, s)?)),
            Op::Constant(c) => self.stack.push(A::Place(PlaceRef { root: self.it.const_slot(c)?, projs: vec![] })),
            Op::Field(i, s) => {
                let p = self.it.project_field(self.addr(), i, s)?;
                self.stack.push(A::Place(p));
            }
            Op::Payload(t, i, s) => {
                let p = self.it.project_payload(self.addr(), t, i, s)?;
                self.stack.push(A::Place(p));
            }
            Op::Index(b, s, x, source) => {
                let v = match source {
                    Source::Leaf => self.it.leaf_value(&self.frame, x)?,
                    Source::Stack => self.pop(),
                };
                let i = int_of(&v, IntKind::U32, x.span) as u32;
                let p = self.it.project_index(self.addr(), i, b, s)?;
                self.stack.push(A::Place(p));
            }
            Op::Pick(p, s, ref table) => {
                let Place::Pick { choice, alts } = p else { unreachable!() };
                let i = int_of(&self.pop(), IntKind::U32, choice.span) as u32;
                Interp::pick(alts, i, s);
                self.pc = table[i as usize];
            }
            Op::Temporary(e) => push!(
                self,
                match &e.kind {
                    E::Field { index, .. } => Interp::field_value(self.pop(), *index, e.span)?,
                    E::Payload { tag, index, .. } => Interp::payload_value(self.pop(), *tag, *index, e.span)?,
                    E::Index { index, bounds, .. } => {
                        let i = int_of(&self.pop(), IntKind::U32, index.span) as u32;
                        self.it.index_value(self.pop(), i, *bounds, e.span)?
                    }
                    _ => unreachable!(),
                }
            ),
            Op::Read(e) => {
                push!(self, self.it.read(&self.addr(), e.ty, e.span)?);
                if let E::Move(p) = &e.kind {
                    Interp::finish_move(&mut self.frame, p);
                }
            }
            Op::Write(s, pre) => {
                let (p, v) = if pre {
                    let v = self.pop();
                    (self.addr(), v)
                } else {
                    (self.addr(), self.pop())
                };
                self.it.write(&p, v, s)?;
            }
            Op::Discard(s) => {
                if let A::Place(p) = self.stack.pop().unwrap() {
                    self.it.peek(&p, s, |_| ())?;
                }
            }
            Op::Sequence(s) => push!(self, self.it.seq_of_arg(self.stack.pop().unwrap(), s)?),
            Op::Tag(e) => push!(self, self.it.tag_value(self.stack.pop().unwrap(), e)?),

            _ => unreachable!(),
        }
        Ok(())
    }

    #[inline(always)]
    fn branch(&mut self, op: &Op<'m>) -> R<()> {
        match *op {
            Op::Unless(k, s) => {
                if !bool_of(&self.pop(), s) {
                    self.pc = k;
                }
            }
            Op::Jump(k) => self.pc = k,
            Op::Logic(e, k) => {
                let E::Logic { op, lhs, .. } = &e.kind else { unreachable!() };
                let v = self.pop();
                if bool_of(&v, lhs.span) != (*op == LogicOp::And) {
                    push!(self, v);
                    self.pc = k;
                }
            }
            Op::Switch(e, ref table, d) => {
                let E::Switch { arms, default, .. } = &e.kind else { unreachable!() };
                let Value::U32(tag) = self.it.tag_value(self.stack.pop().unwrap(), e)? else { unreachable!() };
                self.pc = match arms.iter().position(|(t, _)| *t == tag) {
                    Some(i) => table[i],
                    None if default.is_some() => d,
                    None => internal(e.span, "switch without a matching arm"),
                };
            }
            Op::While(targets, s) => {
                if bool_of(&self.pop(), s) {
                    self.mark(Mark::Loop(targets, None));
                } else {
                    self.pc = targets.end;
                }
            }
            Op::For(s, targets) => {
                let S::ForRange { local, inclusive, .. } = s.kind else { unreachable!() };
                let hi = self.pop();
                let lo = self.pop();
                let ty = int_kind_of(&lo, s.span);
                let i = int_of(&lo, ty, s.span);
                let limit = int_of(&hi, ty, s.span) + i128::from(inclusive);
                let var = slot(lo);
                self.frame.locals[local.0 as usize] = Some(Loc::Slot(var.clone()));
                if i < limit {
                    self.mark(Mark::Loop(targets, Some(Box::new(Range(var, ty, i, limit)))));
                } else {
                    self.pc = targets.end;
                }
            }
            Op::Next(k, s) => {
                self.it.spend(1, s)?;
                let (_, Mark::Loop(_, range)) = self.marks.last_mut().unwrap() else { unreachable!() };
                if let Some(r) = range {
                    r.2 += 1;
                    if r.2 >= r.3 {
                        self.marks.pop();
                        return Ok(());
                    }
                    *r.0.borrow_mut() = int_value(r.1, r.2);
                } else {
                    self.marks.pop();
                }
                self.pc = k;
            }
            Op::Exits(k) => self.mark(Mark::Exits(k)),
            Op::Fallthrough(e) => {
                if e.ty != onsa_core::Types::UNIT {
                    internal(e.span, "a path fell through the last arm of an `Exits` of a value");
                }
                self.marks.pop();
                push!(self, Value::Unit);
            }

            _ => unreachable!(),
        }
        Ok(())
    }

    #[inline(always)]
    fn construct(&mut self, op: &Op<'m>) -> R<()> {
        match *op {
            Op::Pack(e, n) => push!(self, self.it.pack(e, self.stack.drain(self.stack.len() - n..))),
            Op::Build(e, end) => {
                let E::Build { var, n, call, .. } = e.kind else { unreachable!() };
                let TyKind::Array(elem, _) = self.it.kind(e.ty) else {
                    internal(e.span, "a `Build` of a type not an array")
                };
                self.it.array_steps(*elem, n, e.span)?;
                let index = slot(Value::U32(0));
                self.frame.locals[var.0 as usize] = Some(Loc::Slot(index.clone()));
                let out = Vec::with_capacity(n as usize);
                if n == 0 {
                    push!(self, self.it.array(e, out));
                    self.pc = end;
                } else {
                    self.mark(Mark::Build(Box::new(Building { index, n, out, expr: e, call })));
                }
            }
            Op::Append(k) => {
                let v = self.pop();
                let (_, Mark::Build(b)) = self.marks.last_mut().unwrap() else { unreachable!() };
                b.out.push(v);
                if b.out.len() < b.n as usize {
                    *b.index.borrow_mut() = Value::U32(b.out.len() as u32);
                    self.pc = k;
                } else {
                    let (_, Mark::Build(b)) = self.marks.pop().unwrap() else { unreachable!() };
                    push!(self, self.it.array(b.expr, b.out));
                }
            }
            Op::CheckDrop(s, k) => {
                let S::Drop { place, when, .. } = &s.kind else { unreachable!() };
                if !Interp::should_drop(&self.frame, place, *when) {
                    self.pc = k;
                }
            }
            Op::Finish(p, pair) => {
                drop(self.pop());
                Interp::finish_drop(&mut self.frame, p, pair);
            }

            _ => unreachable!(),
        }
        Ok(())
    }

    #[inline(always)]
    fn invoke(&mut self, op: &Op<'m>) -> R<()> {
        let (g, base, site, indirect) = match *op {
            Op::Callable(s) => {
                if !matches!(self.stack.last(), Some(A::Val(Value::Fn(_) | Value::Closure { .. }))) {
                    internal(s, "a call of a value of no function type");
                }
                return Ok(());
            }
            Op::Call(Some(g), n, site) => (g, self.stack.len() - n, site, false),
            Op::Call(None, n, site) => {
                let base = self.stack.len() - n;
                // Leave the vacated slot below the arguments. Unwinding the
                // call removes it on success and on failure, including binding.
                let callee = std::mem::replace(&mut self.stack[base - 1], A::Val(Value::Unit));
                let g = match callee {
                    A::Val(Value::Fn(g)) => g,
                    A::Val(Value::Closure { fn_, caps }) => {
                        self.stack.extend(caps.iter().cloned());
                        fn_
                    }
                    _ => internal(site, "a call of a value of no function type"),
                };
                (g, base, site, true)
            }
            Op::Prim(e) => {
                let E::Prim { prim, args } = &e.kind else { unreachable!() };
                let base = self.stack.len() - args.len();
                let vs = self.stack.drain(base..).map(value).collect();
                match self.it.primitive(prim, args, vs, e)? {
                    Primitive::Value(v) => {
                        self.stack.push(A::Val(v));
                        return Ok(());
                    }
                    Primitive::Soft(g, args) => {
                        self.stack.extend(args);
                        (g, base, e.span, false)
                    }
                }
            }
            Op::Drop(s, paired, end) => {
                let S::Drop { place, via, .. } = &s.kind else { unreachable!() };
                let addr = self.addr();
                let Some((g, v)) = self.it.start_drop(&mut self.frame, place, addr, *via, s.span, paired)? else {
                    self.pc = end;
                    return Ok(());
                };
                self.stack.push(A::Val(v));
                (g, self.stack.len() - 1, s.span, false)
            }
            _ => unreachable!(),
        };
        let counted = self.it.begin_call(g, site)?;
        self.marks.push((base - usize::from(indirect), Mark::Call(g, site, counted)));
        self.calls.push((self.code, self.pc, std::mem::replace(&mut self.frame, Frame::new(vec![]))));
        self.code = self.it.code(g);
        self.frame = self.it.bind_params(g, self.stack.drain(base..))?;
        self.pc = 0;
        Ok(())
    }

    fn unwind(&mut self, mut signal: Signal) -> R<()> {
        while let Some((base, mark)) = self.marks.pop() {
            self.stack.truncate(base);
            match mark {
                Mark::Shown(_) => {}
                Mark::Exits(end) => {
                    if let Signal::Leave(v) = signal {
                        self.stack.push(A::Val(v));
                        self.pc = end;
                        return Ok(());
                    }
                }
                Mark::Loop(targets, r) => match signal {
                    Signal::Break(0) => {
                        self.pc = targets.end;
                        return Ok(());
                    }
                    Signal::Continue(0) => {
                        self.mark(Mark::Loop(targets, r));
                        self.pc = targets.next;
                        return Ok(());
                    }
                    s => signal = s.out_of_loop(),
                },
                Mark::Build(b) => match signal {
                    Signal::Fail(e) if b.call => signal = out_of_call(e, b.expr.span, None),
                    Signal::Fail(_) => {}
                    _ => internal(b.expr.span, "a way out of the body of a `Build`"),
                },
                Mark::Call(g, site, counted) => {
                    (self.code, self.pc, self.frame) = self.calls.pop().unwrap();
                    let callee = self.it.end_call(g, counted);
                    match signal {
                        Signal::Return(v) => {
                            self.stack.push(A::Val(v));
                            return Ok(());
                        }
                        Signal::Fail(e) if counted => signal = out_of_call(e, site, Some(callee)),
                        Signal::Fail(_) => {}
                        _ => escaped(self.it, g),
                    }
                }
            }
        }
        Err(signal)
    }
}
