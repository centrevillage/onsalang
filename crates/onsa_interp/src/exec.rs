//! The walk of the tree: statements and expressions.

use std::rc::Rc;

use onsa_core::effects::{Own, own};
use onsa_core::verify::Form;
use onsa_core::{
    Arg, BinOp, Block, Bounds, Callee, CmpOp, DropWhen, Expr, ExprKind, FnId, IntKind, Lit, LocalId, LogicOp, Mode,
    MsgId, Overflow, PanicOrigin, Place, Stmt, StmtKind, TyKind, UnOp,
};
use onsa_diag::Span;

use crate::numeric::{bool_of, int_kind_of, int_of, mismatch};
use crate::place::{ArgVal, Frame, Leaf, Loc, PlaceRef, SeqRef, written};
use crate::value::{ArrayData, SpanRef, Value, int_value, show_as, slot, unset};
use crate::{Failure, Interp, Panic, R, Signal, internal, out_of_range};

impl<'m> Interp<'m> {
    // ------------------------------------------------------------ statements

    /// Run a block; its value, or `()`.
    pub(super) fn exec_block(&self, f: &mut Frame, b: &Block) -> R<Value> {
        for (k, s) in b.stmts.iter().enumerate() {
            self.exec(f, s, onsa_core::walk::overwritten(&b.stmts, k))?;
        }
        match &b.value {
            Some(e) => self.eval(f, e),
            None => Ok(Value::Unit),
        }
    }

    /// A statement. Each kind with locals of its own is a function (R-05).
    /// `paired`: whether it is the `Drop` of an overwrite (`walk::overwritten`).
    pub(super) fn exec(&self, f: &mut Frame, s: &Stmt, paired: bool) -> R<()> {
        match &s.kind {
            StmtKind::Let(l, e) => self.exec_let(f, *l, e),
            StmtKind::Assign(p, e) => self.exec_assign(f, p, e, s.span),
            StmtKind::Alias(l, p) => self.exec_alias(f, *l, p, s.span),
            StmtKind::Expr(e) => self.exec_expr(f, e),
            StmtKind::If(c, t, e) => self.exec_if(f, c, t, e),
            StmtKind::While(c, body) => self.exec_while(f, c, body),
            StmtKind::ForRange { local, lo, hi, body, inclusive } => {
                self.exec_for(f, *local, [lo, hi], *inclusive, body, s.span)
            }
            StmtKind::Break(n) => Err(Signal::Break(*n)),
            StmtKind::Continue(n) => Err(Signal::Continue(*n)),
            StmtKind::Return(e) => self.exec_return(f, e.as_ref()),
            StmtKind::Leave(e) => self.exec_leave(f, e.as_ref()),
            StmtKind::Drop { place, when, via } => self.exec_drop(f, place, (*when, *via), (s.span, paired)),
        }
    }

    /// A drop (W8-04): `IfLive`, of a local not whole (not defined: moved,
    /// dropped, or of an arm not run; or taken by a path), nothing; of a `Parts` type, a
    /// call of its `__drop` (counted, §12.5, S-1278); of a leaf, a `Buf` whose
    /// storage is then `Freed`, which a read of it and a second drop find
    /// (internal errors). No other leaf reaches Core in phase 1. A whole local
    /// dropped is then gone, as moved: a `Sure` drop of it again, an internal
    /// error; but an `inout` parameter, the caller's place, which the
    /// assignment that overwrites it writes. Of a path, its root is partly
    /// so, but of the pair of an overwrite (`paired`), which leaves its state
    /// (`design/04-core.md`, W8-04 U5).
    #[inline(never)]
    fn exec_drop(&self, f: &mut Frame, p: &Place, (when, via): (DropWhen, Option<FnId>), at: (Span, bool)) -> R<()> {
        let (span, paired) = at;
        if !Self::should_drop(f, p, when) {
            return Ok(());
        }
        let r = self.resolve_place(f, p, span)?;
        if let Some((g, v)) = self.start_drop(f, p, r, via, span, paired)? {
            drop(self.call_with(g, vec![ArgVal::Val(v)], span)?);
            Self::finish_drop(f, p, paired);
        }
        Ok(())
    }

    pub(super) fn should_drop(f: &Frame, p: &Place, when: DropWhen) -> bool {
        when != DropWhen::IfLive || f.whole(p.root())
    }

    /// Finish a leaf here. For parts, leave the place live until the call returns.
    pub(super) fn start_drop(
        &self,
        f: &mut Frame,
        p: &Place,
        r: PlaceRef,
        via: Option<FnId>,
        span: Span,
        paired: bool,
    ) -> R<Option<(FnId, Value)>> {
        if let Some(g) = via {
            let ty = self.m.fn_(g).params[0].ty;
            return Ok(Some((g, self.read(&r, ty, span)?)));
        }
        let b = self.peek(&r, span, |v| match v {
            Leaf::Val(Value::Buf(b)) => b.clone(),
            Leaf::Val(v) => mismatch(span, "a `Buf` to drop", v),
            Leaf::F32(x) => mismatch(span, "a `Buf` to drop", &Value::F32(x)),
        })?;
        if let Value::Freed = std::mem::replace(&mut *b.borrow_mut(), Value::Freed) {
            internal(span, "a `Buf` dropped twice");
        }
        self.count_buf(-1);
        Self::finish_drop(f, p, paired);
        Ok(None)
    }

    pub(super) fn finish_drop(f: &mut Frame, p: &Place, paired: bool) {
        match p {
            Place::Local(l) if matches!(f.locals[l.0 as usize], Some(Loc::Alias(_))) => {}
            Place::Local(l) => f.locals[l.0 as usize] = None,
            _ if paired => {}
            _ => f.part(p.root(), true),
        }
    }

    /// The arms in order, until one leaves, with the value of its `Leave`;
    /// past the last arm, of an `Exits` of `()` (V-34), `()`.
    #[inline(never)]
    fn eval_exits(&self, f: &mut Frame, arms: &[Block], at: &Expr) -> R<Value> {
        for b in arms {
            match self.exec_block(f, b) {
                Ok(_) => {}
                Err(Signal::Leave(v)) => return Ok(v),
                Err(e) => return Err(e),
            }
        }
        if at.ty != onsa_core::Types::UNIT {
            internal(at.span, "a path fell through the last arm of an `Exits` of a value");
        }
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn exec_leave(&self, f: &mut Frame, e: Option<&Expr>) -> R<()> {
        let v = match e {
            Some(e) => self.eval(f, e)?,
            None => Value::Unit,
        };
        Err(Signal::Leave(v))
    }

    #[inline(never)]
    fn exec_let(&self, f: &mut Frame, l: LocalId, e: &Expr) -> R<()> {
        let v = self.eval(f, e)?;
        f.locals[l.0 as usize] = Some(Loc::Slot(slot(v)));
        f.part(l, false);
        Ok(())
    }

    #[inline(never)]
    fn exec_expr(&self, f: &mut Frame, e: &Expr) -> R<()> {
        match self.chain_place(f, e)? {
            Some(r) => self.peek(&r, e.span, |_| ()),
            None => self.eval(f, e).map(drop),
        }
    }

    #[inline(never)]
    fn exec_if(&self, f: &mut Frame, c: &Expr, t: &Block, e: &Block) -> R<()> {
        let c = self.eval_bool(f, c)?;
        self.exec_block(f, if c { t } else { e })?;
        Ok(())
    }

    #[inline(never)]
    fn exec_return(&self, f: &mut Frame, e: Option<&Expr>) -> R<()> {
        let v = match e {
            Some(e) => self.eval(f, e)?,
            None => Value::Unit,
        };
        Err(Signal::Return(v))
    }

    #[inline(never)]
    fn exec_assign(&self, f: &mut Frame, p: &Place, e: &Expr, span: Span) -> R<()> {
        // Only an indexed place needs evaluation before the value (§3.5).
        if p.indexed() {
            let r = self.resolve_place(f, p, span)?;
            let v = self.eval(f, e)?;
            return self.write(&r, v, span);
        }
        let v = self.eval(f, e)?;
        if let Place::Local(l) = p {
            return self.assign_local(f, *l, v, span);
        }
        let r = self.resolve_place(f, p, span)?;
        self.write(&r, v, span)
    }

    pub(super) fn assign_local(&self, f: &mut Frame, l: LocalId, v: Value, span: Span) -> R<()> {
        // A whole local gone (moved or dropped) is defined again, as by a
        // `let`; one taken by a path is whole again.
        f.part(l, false);
        if f.locals[l.0 as usize].is_none() {
            f.locals[l.0 as usize] = Some(Loc::Slot(slot(v)));
            return Ok(());
        }
        let r = self.local_place(f, l, span)?;
        self.write(&r, v, span)
    }

    /// The place, its indices evaluated and checked once, which a use of `l` uses.
    #[inline(never)]
    fn exec_alias(&self, f: &mut Frame, l: LocalId, p: &Place, span: Span) -> R<()> {
        let r = self.resolve_place(f, p, span)?;
        f.locals[l.0 as usize] = Some(Loc::Alias(r));
        Ok(())
    }

    #[inline(never)]
    fn exec_while(&self, f: &mut Frame, c: &Expr, body: &Block) -> R<()> {
        while self.eval_bool(f, c)? {
            match self.exec_block(f, body) {
                Ok(_) | Err(Signal::Continue(0)) => self.spend(1, c.span)?,
                Err(Signal::Break(0)) => break,
                Err(e) => return Err(e.out_of_loop()),
            }
        }
        Ok(())
    }

    /// `for l in lo..<hi`, or `lo..=hi` when `inclusive`: the values are
    /// `i128`, so no end is past a type's maximum (S-257).
    #[inline(never)]
    fn exec_for(
        &self,
        f: &mut Frame,
        l: LocalId,
        [lo, hi]: [&Expr; 2],
        inclusive: bool,
        body: &Block,
        span: Span,
    ) -> R<()> {
        let lo_v = self.eval(f, lo)?;
        let hi_v = self.eval(f, hi)?;
        let kind = int_kind_of(&lo_v, span);
        let (lo_i, hi_i) = (int_of(&lo_v, kind, span), int_of(&hi_v, kind, span));
        let var = slot(lo_v);
        f.locals[l.0 as usize] = Some(Loc::Slot(var.clone()));
        let mut i = lo_i;
        while if inclusive { i <= hi_i } else { i < hi_i } {
            *var.borrow_mut() = int_value(kind, i);
            match self.exec_block(f, body) {
                Ok(_) | Err(Signal::Continue(0)) => self.spend(1, span)?,
                Err(Signal::Break(0)) => break,
                Err(e) => return Err(e.out_of_loop()),
            }
            i += 1;
        }
        Ok(())
    }

    // ------------------------------------------------------------ expressions

    fn eval_bool(&self, f: &mut Frame, e: &Expr) -> R<bool> {
        let v = self.eval(f, e)?;
        Ok(bool_of(&v, e.span))
    }

    /// An index, a length, a bound of a slice: a `U32` and nothing else (R-92).
    #[inline(never)]
    pub(super) fn eval_u32(&self, f: &mut Frame, e: &Expr) -> R<u32> {
        let v = self.eval(f, e)?;
        Ok(int_of(&v, IntKind::U32, e.span) as u32)
    }

    /// An `inout` place is the caller's, and so is the place of an aggregate
    /// borrowed in the normal form, not copied (R-383), as C passes it: the
    /// callee writes no borrowed parameter (V-05), and the order names a read
    /// a later argument writes (R3, V-30). Of a Core not normalized (a test
    /// that compares the two), a copy.
    fn eval_args(&self, f: &mut Frame, args: &[Arg]) -> R<Vec<ArgVal>> {
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            out.push(self.eval_arg(f, a.mode, &a.expr)?);
        }
        Ok(out)
    }

    /// `e` given `mode`, as [`Interp::eval_args`] gives an argument (and a
    /// closure a capture, borrowed): by its place where the backends pass it
    /// by address ([`Mode::by_address`]), in the normal form, and an `inout`
    /// always (written through, a span too).
    pub(super) fn eval_arg(&self, f: &mut Frame, mode: Mode, e: &Expr) -> R<ArgVal> {
        if self.by_place(mode, e)
            && let Some(r) = self.chain_place(f, e)?
        {
            return Ok(ArgVal::Place(r));
        }
        Ok(ArgVal::Val(self.eval(f, e)?))
    }

    pub(super) fn by_place(&self, mode: Mode, e: &Expr) -> bool {
        mode == Mode::Inout || (self.m.form == Form::Normal && mode.by_address(&self.m.tys, e.ty))
    }

    /// The values of `xs`, in order.
    fn eval_all(&self, f: &mut Frame, xs: &[Expr]) -> R<Vec<Value>> {
        let mut out = Vec::with_capacity(xs.len());
        for x in xs {
            out.push(self.eval(f, x)?);
        }
        Ok(out)
    }

    /// An expression. The dispatch only: every kind with locals of its own is
    /// a function, so that this frame, which is on the way down every
    /// recursion, stays small (R-05).
    pub(super) fn eval(&self, f: &mut Frame, e: &Expr) -> R<Value> {
        let span = e.span;
        match &e.kind {
            ExprKind::Lit(l) => Ok(self.eval_lit(l, e.ty, e.span)),
            ExprKind::Local(l) => self.eval_local(f, *l, e),
            ExprKind::Const(c) => self.const_val(*c, span),
            ExprKind::Unset => Ok(unset(self.m, &self.states, e.ty)),
            ExprKind::Unary(op, x) => self.eval_unary(f, *op, x, e),
            ExprKind::Binary { op, overflow, lhs, rhs } => self.eval_binary(f, (*op, *overflow), lhs, rhs, e),
            ExprKind::Cmp { op, lhs, rhs } => self.eval_cmp(f, *op, lhs, rhs, e),
            ExprKind::Logic { op, lhs, rhs } => self.eval_logic(f, *op, lhs, rhs),
            ExprKind::Cast(x) => self.eval_cast(f, x, e),
            ExprKind::Call { callee: Callee::Fn(g), args } => self.eval_call(f, *g, args, e),
            ExprKind::Call { callee: Callee::Value(x), args } => self.eval_value_call(f, x, args, e),
            ExprKind::FnRef(g) => Ok(Value::Fn(*g)),
            ExprKind::Closure { fn_, caps } => self.eval_closure(f, *fn_, caps),
            ExprKind::AsClosure(x) => self.eval_as_closure(f, x),
            ExprKind::Prim { prim, args } => self.prim(f, prim, args, e),
            ExprKind::Field { base, index } => self.eval_field(f, base, *index, e),
            ExprKind::Index { base, index, bounds } => self.eval_index(f, base, index, *bounds, e),
            ExprKind::SpanOf(inner) => self.eval_span_of(f, inner, e),
            ExprKind::Struct { fields, .. } => self.eval_struct(f, fields),
            ExprKind::Variant { tag, fields, .. } => self.eval_variant(f, *tag, fields),
            ExprKind::Array(items) => self.eval_array(f, items, e),
            ExprKind::Repeat { elem, n } => self.eval_repeat(f, elem, *n),
            ExprKind::Tuple(items) => self.eval_tuple(f, items),
            ExprKind::Tag(x) => self.eval_tag(f, x, e),
            ExprKind::Payload { base, tag, index } => self.eval_payload(f, base, *tag, *index, e),
            ExprKind::IfExpr { cond, then, else_ } => self.eval_if(f, cond, then, else_),
            ExprKind::Switch { scrutinee, arms, default } => self.eval_switch(f, scrutinee, arms, default, e),
            ExprKind::Block(b) => self.exec_block(f, b),
            ExprKind::Exits { arms } => self.eval_exits(f, arms, e),
            ExprKind::Build { var, n, body, call } => self.eval_build(f, (*var, *n, *call), body, e),
            ExprKind::Move(p) => self.eval_move(f, p, e),
            ExprKind::Dup(p) => self.eval_place(f, p, e),
            ExprKind::Panic { msg, origin, shown } => self.eval_panic(f, (*msg, *origin), shown, span),
        }
    }

    /// The panic `s` of the node `at` itself, not of a child: an internal
    /// error when [`own`] classifies the node `Pure` (W8-03), which the order
    /// of the normal form does not keep. Read on the way of a panic only.
    #[cold]
    #[inline(never)]
    pub(super) fn own_panic<T>(&self, at: &Expr, s: Signal) -> R<T> {
        if let Signal::Fail(f) = &s
            && let Failure::Panic(p) = &**f
            && own(at, &self.m.tys) == Own::Pure
        {
            internal(p.span, format!("{}, of a node classified pure", p.message));
        }
        Err(s)
    }

    #[inline(never)]
    fn eval_unary(&self, f: &mut Frame, op: UnOp, x: &Expr, at: &Expr) -> R<Value> {
        let span = at.span;
        let v = self.eval(f, x)?;
        match self.unary(op, v, span) {
            Err(s) => self.own_panic(at, s),
            v => v,
        }
    }

    #[inline(never)]
    fn eval_cast(&self, f: &mut Frame, x: &Expr, e: &Expr) -> R<Value> {
        let v = self.eval(f, x)?;
        self.cast(v, self.kind(x.ty), self.kind(e.ty), e.span)
    }

    #[inline(never)]
    fn eval_call(&self, f: &mut Frame, fn_: FnId, args: &[Arg], at: &Expr) -> R<Value> {
        let span = at.span;
        let args = self.eval_args(f, args)?;
        self.call_with(fn_, args, span)
    }

    /// The value called first (§3.5), then the arguments, its captures after
    /// them: one call (S-229).
    #[inline(never)]
    fn eval_value_call(&self, f: &mut Frame, callee: &Expr, args: &[Arg], at: &Expr) -> R<Value> {
        let (fn_, caps) = match self.eval(f, callee)? {
            Value::Fn(g) => (g, None),
            Value::Closure { fn_, caps } => (fn_, Some(caps)),
            _ => internal(callee.span, "a call of a value of no function type"),
        };
        let mut args = self.eval_args(f, args)?;
        args.extend(caps.iter().flat_map(|c| c.iter().cloned()));
        self.call_with(fn_, args, at.span)
    }

    #[inline(never)]
    fn eval_closure(&self, f: &mut Frame, fn_: FnId, caps: &[Expr]) -> R<Value> {
        let mut out = Vec::with_capacity(caps.len());
        for c in caps {
            out.push(self.eval_arg(f, Mode::Borrow, c)?);
        }
        Ok(Value::Closure { fn_, caps: out.into() })
    }

    /// A function as a closure of no environment.
    #[inline(never)]
    fn eval_as_closure(&self, f: &mut Frame, x: &Expr) -> R<Value> {
        match self.eval(f, x)? {
            Value::Fn(fn_) => Ok(Value::Closure { fn_, caps: Rc::new([]) }),
            _ => internal(x.span, "a value as a closure of no function"),
        }
    }

    #[inline(never)]
    fn eval_struct(&self, f: &mut Frame, fields: &[(u32, Expr)]) -> R<Value> {
        // In the order written (V-01: each field once), each value at the
        // number of its field: pushed while the two orders agree.
        let mut out = Vec::with_capacity(fields.len());
        for (k, x) in fields {
            if *k as usize != out.len() {
                return self.eval_struct_placed(f, fields, out);
            }
            out.push(self.eval(f, x)?);
        }
        Ok(Value::Struct(out))
    }

    /// The rest of [`Interp::eval_struct`] from the first field written out
    /// of the order of the declaration, `out` the values before it.
    #[cold]
    #[inline(never)]
    fn eval_struct_placed(&self, f: &mut Frame, fields: &[(u32, Expr)], mut out: Vec<Value>) -> R<Value> {
        let done = out.len();
        out.resize(fields.len(), Value::Unit);
        for (k, x) in &fields[done..] {
            out[*k as usize] = self.eval(f, x)?;
        }
        Ok(Value::Struct(out))
    }

    #[inline(never)]
    fn eval_variant(&self, f: &mut Frame, tag: u32, fields: &[Expr]) -> R<Value> {
        Ok(Value::Enum { tag, fields: self.eval_all(f, fields)? })
    }

    #[inline(never)]
    fn eval_tuple(&self, f: &mut Frame, items: &[Expr]) -> R<Value> {
        Ok(Value::Tuple(self.eval_all(f, items)?))
    }

    #[inline(never)]
    fn eval_if(&self, f: &mut Frame, cond: &Expr, then: &Block, else_: &Block) -> R<Value> {
        let c = self.eval_bool(f, cond)?;
        self.exec_block(f, if c { then } else { else_ })
    }

    #[cold]
    #[inline(never)]
    fn eval_panic(&self, f: &mut Frame, (msg, origin): (MsgId, PanicOrigin), shown: &[Expr], span: Span) -> R<Value> {
        let mut value = |x: &Expr| Ok(self.shown(x, &self.eval(f, x)?));
        let shown = match shown {
            [l, r] => Some([value(l)?, value(r)?]),
            _ => None,
        };
        Err(self.panic_signal(msg, origin, shown, span))
    }

    pub(super) fn shown(&self, x: &Expr, v: &Value) -> String {
        onsa_diag::cut(&show_as(self.m, x.ty, v))
    }

    pub(super) fn panic_signal(
        &self,
        msg: MsgId,
        origin: PanicOrigin,
        shown: Option<[String; 2]>,
        span: Span,
    ) -> Signal {
        let message = self.m.messages[msg.0 as usize].clone();
        Signal::Fail(Box::new(Failure::Panic(Panic { message, span, calls: Vec::new(), origin, shown })))
    }

    #[inline(never)]
    pub(super) fn eval_lit(&self, l: &Lit, ty: onsa_core::CTy, at: Span) -> Value {
        match l {
            Lit::Int(n) => match self.kind(ty) {
                TyKind::Int(k) => int_value(*k, *n),
                _ => internal(at, "integer literal type"),
            },
            Lit::F32(x) => Value::F32(*x),
            Lit::F64(x) => Value::F64(*x),
            Lit::Bool(b) => Value::Bool(*b),
            Lit::Char(c) => Value::Char(*c),
            Lit::Unit => Value::Unit,
        }
    }

    /// The value at `p`; of a whole local, its slot of the frame is then
    /// empty, and a read of it an internal error; of a path, its root is
    /// partly so (W8-04).
    #[inline(never)]
    fn eval_move(&self, f: &mut Frame, p: &Place, e: &Expr) -> R<Value> {
        let v = self.eval_place(f, p, e)?;
        Self::finish_move(f, p);
        Ok(v)
    }

    pub(super) fn finish_move(f: &mut Frame, p: &Place) {
        match p {
            Place::Local(l) => f.locals[l.0 as usize] = None,
            _ => f.part(p.root(), true),
        }
    }

    /// The value at `p`, copied (of a `Dup`, of no `RefCount` in phase 1).
    #[inline(never)]
    fn eval_place(&self, f: &mut Frame, p: &Place, e: &Expr) -> R<Value> {
        let r = self.resolve_place(f, p, e.span)?;
        self.read(&r, e.ty, e.span)
    }

    #[inline]
    pub(super) fn eval_local(&self, f: &Frame, l: LocalId, e: &Expr) -> R<Value> {
        match &f.locals[l.0 as usize] {
            Some(Loc::Slot(s)) => self.copy_read(&s.borrow(), e.ty, e.span),
            Some(Loc::Alias(p)) => self.read(p, e.ty, e.span),
            None => internal(e.span, "local read before initialization"),
        }
    }

    #[inline(never)]
    fn eval_binary(&self, f: &mut Frame, op: (BinOp, Overflow), lhs: &Expr, rhs: &Expr, at: &Expr) -> R<Value> {
        let span = at.span;
        let a = self.eval(f, lhs)?;
        let b = self.eval(f, rhs)?;
        match self.binary(op.0, op.1, a, b, span) {
            Err(s) => self.own_panic(at, s),
            v => v,
        }
    }

    #[inline(never)]
    fn eval_cmp(&self, f: &mut Frame, op: CmpOp, lhs: &Expr, rhs: &Expr, at: &Expr) -> R<Value> {
        let span = at.span;
        let a = self.eval(f, lhs)?;
        let b = self.eval(f, rhs)?;
        Ok(Value::Bool(self.compare(op, &a, &b, span)?))
    }

    #[inline(never)]
    fn eval_logic(&self, f: &mut Frame, op: LogicOp, lhs: &Expr, rhs: &Expr) -> R<Value> {
        let a = self.eval_bool(f, lhs)?;
        Ok(Value::Bool(match op {
            LogicOp::And => a && self.eval_bool(f, rhs)?,
            LogicOp::Or => a || self.eval_bool(f, rhs)?,
        }))
    }

    #[inline(never)]
    fn eval_field(&self, f: &mut Frame, base: &Expr, index: u32, at: &Expr) -> R<Value> {
        let span = at.span;
        if let Some(r) = self.chain_place(f, base)? {
            let r = self.project_field(r, index, span)?;
            return self.read(&r, at.ty, span);
        }
        Self::field_value(self.eval(f, base)?, index, span)
    }

    pub(super) fn field_value(v: Value, index: u32, span: Span) -> R<Value> {
        match v {
            Value::Struct(fs) | Value::Tuple(fs) | Value::Enum { fields: fs, .. } => fs
                .into_iter()
                .nth(index as usize)
                .map_or_else(|| internal(span, "field out of range"), |v| Ok(written(v, span))),
            _ => internal(span, "field on a non-aggregate"),
        }
    }

    #[inline(never)]
    fn eval_index(&self, f: &mut Frame, base: &Expr, index: &Expr, bounds: Bounds, at: &Expr) -> R<Value> {
        let span = at.span;
        if let Some(r) = self.chain_place(f, base)? {
            let i = self.eval_u32(f, index)?;
            let r = self.project_index(r, i, bounds, span)?;
            return self.read(&r, at.ty, span);
        }
        let v = self.eval(f, base)?;
        let i = self.eval_u32(f, index)?;
        self.index_value(v, i, bounds, span)
    }

    /// Element `i` of the sequence `v`, off the way down a recursion (R-05).
    #[inline(never)]
    pub(super) fn index_value(&self, v: Value, i: u32, bounds: Bounds, span: Span) -> R<Value> {
        let s = self.seq_of_value(v, span)?;
        if i >= s.len {
            return out_of_range(bounds, span, format!("index {i} out of range for a sequence of length {}", s.len));
        }
        self.seq_get(&s, i, span)
    }

    #[inline(never)]
    fn eval_span_of(&self, f: &mut Frame, inner: &Expr, at: &Expr) -> R<Value> {
        let span = at.span;
        let s = match self.chain_place(f, inner)? {
            Some(r) => self.seq_of_place(r, span)?,
            None => {
                let v = self.eval(f, inner)?;
                self.seq_of_value(v, span)?
            }
        };
        Ok(Self::span_value(s))
    }

    pub(super) fn span_value(s: SeqRef) -> Value {
        Value::Span(SpanRef { root: s.root, projs: s.projs, start: s.start, len: s.len })
    }

    #[inline(never)]
    fn eval_array(&self, f: &mut Frame, items: &[Expr], e: &Expr) -> R<Value> {
        let out = self.eval_all(f, items)?;
        Ok(self.array(e, out))
    }

    pub(super) fn array(&self, e: &Expr, out: Vec<Value>) -> Value {
        let elem = match self.kind(e.ty) {
            TyKind::Array(el, _) => *el,
            _ => internal(e.span, "array literal type"),
        };
        Value::Array(ArrayData::from_values(elem, out, Some(e.span)))
    }

    /// A `Build` (V-36): its body for each `var` below `n`, increasing, its
    /// values the elements; a panic in that of a `call` is out of the call
    /// at its span (R-363). A way out of its body is an internal error.
    #[inline(never)]
    fn eval_build(&self, f: &mut Frame, (var, n, call): (LocalId, u32, bool), body: &Block, e: &Expr) -> R<Value> {
        let TyKind::Array(elem, _) = self.kind(e.ty) else { internal(e.span, "a `Build` of a type not an array") };
        self.array_steps(*elem, n, e.span)?;
        let i = slot(int_value(IntKind::U32, 0));
        f.locals[var.0 as usize] = Some(Loc::Slot(i.clone()));
        let mut out = Vec::with_capacity(n as usize);
        for k in 0..n {
            *i.borrow_mut() = int_value(IntKind::U32, k.into());
            match self.exec_block(f, body) {
                Ok(v) => out.push(v),
                Err(Signal::Fail(s)) if call => return Err(crate::calls::out_of_call(s, e.span, None)),
                Err(s @ Signal::Fail(_)) => return Err(s),
                Err(_) => internal(e.span, "a way out of the body of a `Build`"),
            }
        }
        Ok(Value::Array(ArrayData::from_values(*elem, out, Some(e.span))))
    }

    #[inline(never)]
    fn eval_repeat(&self, f: &mut Frame, elem: &Expr, n: u32) -> R<Value> {
        let v = self.eval(f, elem)?;
        self.repeat(elem, n, v)
    }

    pub(super) fn repeat(&self, elem: &Expr, n: u32, v: Value) -> R<Value> {
        self.array_steps(elem.ty, n, elem.span)?;
        Ok(Value::Array(match v {
            Value::F32(x) => ArrayData::F32(vec![x; n as usize]),
            v => ArrayData::Any(vec![v; n as usize]),
        }))
    }

    #[inline(never)]
    fn eval_tag(&self, f: &mut Frame, x: &Expr, e: &Expr) -> R<Value> {
        let arg = match self.chain_place(f, x)? {
            Some(r) => ArgVal::Place(r),
            None => ArgVal::Val(self.eval(f, x)?),
        };
        self.tag_value(arg, e)
    }

    pub(super) fn tag_value(&self, arg: ArgVal, e: &Expr) -> R<Value> {
        let span = e.span;
        let tag = match arg {
            ArgVal::Place(r) => self.peek(&r, span, |v| match v {
                Leaf::Val(Value::Enum { tag, .. }) => Some(*tag),
                _ => None,
            })?,
            ArgVal::Val(v) => match v {
                Value::Enum { tag, .. } => Some(tag),
                _ => None,
            },
        };
        if matches!(e.kind, ExprKind::Switch { .. }) {
            return Ok(Value::U32(tag.unwrap_or_else(|| internal(span, "switch on a non-enum"))));
        }
        let Some(tag) = tag else { internal(span, "tag of a non-enum") };
        match self.kind(e.ty) {
            TyKind::Int(k) => Ok(int_value(*k, tag as i128)),
            _ => internal(span, "tag type"),
        }
    }

    #[inline(never)]
    fn eval_payload(&self, f: &mut Frame, base: &Expr, tag: u32, index: u32, at: &Expr) -> R<Value> {
        let span = at.span;
        if let Some(r) = self.chain_place(f, base)? {
            let r = self.project_payload(r, tag, index, span)?;
            return self.read(&r, at.ty, span);
        }
        Self::payload_value(self.eval(f, base)?, tag, index, span)
    }

    pub(super) fn payload_value(v: Value, tag: u32, index: u32, span: Span) -> R<Value> {
        match v {
            Value::Enum { tag: t, fields } if t == tag => {
                fields.into_iter().nth(index as usize).map_or_else(|| internal(span, "payload field out of range"), Ok)
            }
            _ => internal(span, "payload of the wrong variant"),
        }
    }

    #[inline(never)]
    fn eval_switch(
        &self,
        f: &mut Frame,
        scrutinee: &Expr,
        arms: &[(u32, Block)],
        default: &Option<Block>,
        at: &Expr,
    ) -> R<Value> {
        let span = at.span;
        let Value::U32(tag) = self.eval_tag(f, scrutinee, at)? else { unreachable!() };
        match arms.iter().find(|(t, _)| *t == tag) {
            Some((_, b)) => self.exec_block(f, b),
            None => match default {
                Some(b) => self.exec_block(f, b),
                None => internal(span, "switch without a matching arm"),
            },
        }
    }
}
