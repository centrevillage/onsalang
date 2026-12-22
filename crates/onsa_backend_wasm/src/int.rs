use super::*;
use Ins::*;
use onsa_core::prim::{CheckedOp, Prim};

type Op = Ins<'static>;

pub(super) fn kind(ty: CTy) -> IntKind {
    let Some(TyKind::Int(k)) = Types::builtin(ty) else { unreachable!() };
    *k
}

pub(super) fn norm(ty: CTy) -> &'static [Op] {
    match Types::builtin(ty) {
        Some(TyKind::Bool) => &[I32Const(0), I32Ne],
        Some(TyKind::Int(IntKind::I8)) => &[I32Extend8S],
        Some(TyKind::Int(IntKind::I16)) => &[I32Extend16S],
        Some(TyKind::Int(IntKind::U8)) => &[I32Const(255), I32And],
        Some(TyKind::Int(IntKind::U16)) => &[I32Const(65535), I32And],
        _ => &[],
    }
}

fn width(k: IntKind) -> impl Fn(Op, Op) -> Op {
    move |small, wide| if k.bits() == 64 { wide } else { small }
}

pub(super) fn constant(k: IntKind, n: i128) -> Op {
    width(k)(I32Const(n as i32), I64Const(n as i64))
}

fn extend(k: IntKind) -> Op {
    if k.signed() { I64ExtendI32S } else { I64ExtendI32U }
}

pub(super) fn cmp(op: CmpOp, ty: CTy) -> Op {
    use CmpOp::*;
    if ty == Types::BOOL {
        return if op == Eq { I32Eq } else { I32Ne };
    }
    let k = if ty == Types::CHAR { IntKind::U32 } else { kind(ty) };
    let w = width(k);
    match (op, k.signed()) {
        (Eq, _) => w(I32Eq, I64Eq),
        (Ne, _) => w(I32Ne, I64Ne),
        (Lt, true) => w(I32LtS, I64LtS),
        (Lt, false) => w(I32LtU, I64LtU),
        (Le, true) => w(I32LeS, I64LeS),
        (Le, false) => w(I32LeU, I64LeU),
        (Gt, true) => w(I32GtS, I64GtS),
        (Gt, false) => w(I32GtU, I64GtU),
        (Ge, true) => w(I32GeS, I64GeS),
        (Ge, false) => w(I32GeU, I64GeU),
    }
}

impl Body<'_> {
    pub(super) fn check(&mut self, msg: Check, at: Span) {
        self.open(If(Empty), Label::Other);
        self.panic(msg.message(), at);
        self.end();
    }

    pub(super) fn normalize(&mut self, ty: CTy) {
        for op in norm(ty) {
            op.encode(&mut self.bytes);
        }
    }

    fn scratch(&self, k: IntKind) -> [Reg; 3] {
        if k.bits() == 64 { self.wide } else { self.small }
    }

    pub(super) fn cast(&mut self, x: &Expr, to: CTy) -> Result {
        self.expr(x)?;
        let from = kind(x.ty);
        if from.bits() < 64 && kind(to).bits() == 64 {
            self.put([extend(from)]);
        }
        self.normalize(to);
        Ok(())
    }

    pub(super) fn unary(&mut self, op: UnOp, x: &Expr, at: Span) -> Result {
        self.expr(x)?;
        match op {
            UnOp::Not if x.ty == Types::BOOL => self.put([I32Eqz]),
            UnOp::Not => {
                let k = kind(x.ty);
                self.put([constant(k, -1), width(k)(I32Xor, I64Xor)]);
                self.normalize(x.ty);
            }
            UnOp::Neg => self.negate(kind(x.ty), false, at),
        }
        Ok(())
    }

    fn negate(&mut self, k: IntKind, abs: bool, at: Span) {
        let a = self.scratch(k)[0];
        let w = width(k);
        self.put([a.store(), a.load(), constant(k, k.range().0), w(I32Eq, I64Eq)]);
        self.check(if abs { Check::Abs } else { Check::Neg }, at);
        self.put([constant(k, 0), a.load(), w(I32Sub, I64Sub)]);
        if abs {
            self.put([a.load(), a.load(), constant(k, 0), w(I32LtS, I64LtS), Select]);
        }
    }

    pub(super) fn int_prim(&mut self, prim: &Prim, args: &[Arg], at: Span) -> Result {
        use Prim::*;
        match *prim {
            IntAbs(k) => {
                self.expr(&args[0].expr)?;
                if k.signed() {
                    self.negate(k, true, at);
                }
            }
            IntMin(k) | IntMax(k) | DivEuclid(k) | RemEuclid(k) => {
                self.expr(&args[0].expr)?;
                self.expr(&args[1].expr)?;
                match prim {
                    IntMin(_) | IntMax(_) => {
                        let [a, b, _] = self.scratch(k);
                        let op = if matches!(prim, IntMin(_)) { CmpOp::Lt } else { CmpOp::Gt };
                        self.put([
                            b.store(),
                            a.store(),
                            a.load(),
                            b.load(),
                            a.load(),
                            b.load(),
                            cmp(op, Types::int(k)),
                            Select,
                        ]);
                    }
                    _ => self.division(k, matches!(prim, DivEuclid(_)), true, at),
                }
            }
            _ => return Err((at, prim.name())),
        }
        Ok(())
    }

    pub(super) fn binary(&mut self, op: BinOp, mode: Overflow, x: &Expr, y: &Expr, at: Span) -> Result {
        use BinOp::*;
        self.expr(x)?;
        self.expr(y)?;
        let k = kind(x.ty);
        let w = width(k);
        match (op, mode) {
            (BitAnd, Overflow::Checked) => self.put([w(I32And, I64And)]),
            (BitOr, Overflow::Checked) => self.put([w(I32Or, I64Or)]),
            (BitXor, Overflow::Checked) => self.put([w(I32Xor, I64Xor)]),
            (Shl | Shr, Overflow::Checked) => {
                // The count is always U32. Check it before WASM masks it.
                let b = self.small[1];
                self.put([b.store(), b.load(), I32Const(k.bits() as i32), I32GeU]);
                self.check(Check::Shift, at);
                self.put([b.load()]);
                if k.bits() == 64 {
                    self.put([I64ExtendI32U]);
                }
                let shr = if k.signed() { w(I32ShrS, I64ShrS) } else { w(I32ShrU, I64ShrU) };
                self.put([if op == Shl { w(I32Shl, I64Shl) } else { shr }]);
                self.normalize(x.ty);
            }
            (Div | Rem, Overflow::Checked) => self.division(k, op == Div, false, at),
            (Add | Sub | Mul, _) => self.arithmetic(k, op, mode, Some(at)),
            _ => return Err((at, format!("Binary {op:?} {mode:?}"))),
        }
        Ok(())
    }

    // Without a panic site, leave the failure flag for Parts.
    fn divisor(&mut self, k: IntKind, quotient: bool, at: Option<Span>) -> Op {
        let [a, b, _] = self.scratch(k);
        let w = width(k);
        self.put([b.store(), a.store(), b.load(), w(I32Eqz, I64Eqz)]);
        if let Some(at) = at {
            self.check(Check::Zero, at);
        }
        if quotient && k.signed() {
            let eq = || w(I32Eq, I64Eq);
            self.put([a.load(), constant(k, k.range().0), eq(), b.load(), constant(k, -1), eq(), I32And]);
            if let Some(at) = at {
                self.check(Check::Div, at);
            } else {
                self.put([I32Or]);
            }
        }
        if k.signed() { w(I32DivS, I64DivS) } else { w(I32DivU, I64DivU) }
    }

    fn division(&mut self, k: IntKind, quotient: bool, euclid: bool, at: Span) {
        let [a, b, r] = self.scratch(k);
        let w = width(k);
        let c = |v| constant(k, v);
        let div = self.divisor(k, quotient, Some(at));
        let rem = || if k.signed() { w(I32RemS, I64RemS) } else { w(I32RemU, I64RemU) };
        self.put([a.load(), b.load(), if quotient { div } else { rem() }]);
        if !euclid || !k.signed() {
            return;
        }
        // For negative remainder, add |b| to it and subtract sign(b) from q.
        self.put([r.store()]);
        if quotient {
            self.put([a.load(), b.load(), rem()]);
        } else {
            self.put([r.load()]);
        }
        self.put([c(0), w(I32LtS, I64LtS)]);
        self.open(If(w::BlockType::Result(if k.bits() == 64 { I64 } else { I32 })), Label::Other);
        self.put([r.load()]);
        if quotient {
            self.put([c(1), c(-1)]);
        } else {
            self.put([c(0), b.load(), w(I32Sub, I64Sub), b.load()]);
        }
        self.put([b.load(), c(0), w(I32LtS, I64LtS), Select, w(I32Add, I64Add), Else, r.load()]);
        self.end();
    }

    pub(super) fn arithmetic(&mut self, k: IntKind, op: BinOp, mode: Overflow, at: Option<Span>) {
        use BinOp::*;
        let (plain, wide, msg) = match op {
            Add => (I32Add, I64Add, Check::Add),
            Sub => (I32Sub, I64Sub, Check::Sub),
            _ => (I32Mul, I64Mul, Check::Mul),
        };
        let ty = Types::int(k);
        let w = width(k);
        if matches!(mode, Overflow::Known | Overflow::Wrap) {
            self.put([w(plain, wide)]);
            self.normalize(ty);
            return;
        }
        // Leave an overflow flag on the stack, and the low word in r.
        let [a, b, r] = self.scratch(k);
        self.put([b.store(), a.store(), a.load()]);
        match k.bits() {
            64 => {
                self.put([b.load(), wide, r.store()]);
                self.overflow64(k.signed(), op);
            }
            32 => {
                let full = self.wide[2];
                self.put([extend(k), b.load(), extend(k), wide, full.store(), full.load(), I32WrapI64, r.store()]);
                self.put([r.load(), extend(k), full.load(), I64Ne]);
            }
            _ => {
                self.put([b.load(), plain, r.store(), r.load()]);
                self.normalize(ty);
                self.put([r.load(), I32Ne]);
            }
        }
        let Some(at) = at else { return };
        if mode == Overflow::Checked {
            self.check(msg, at);
            self.put([r.load()]);
            return;
        }
        // On overflow the sign of the exact result is a's for + and -.
        let (lo, hi) = k.range();
        self.open(If(w::BlockType::Result(if k.bits() == 64 { I64 } else { I32 })), Label::Other);
        if k.signed() {
            self.put([constant(k, lo), constant(k, hi), a.load()]);
            if op == Mul {
                self.put([b.load(), w(I32Xor, I64Xor)]);
            }
            self.put([constant(k, 0), w(I32LtS, I64LtS), Select]);
        } else {
            self.put([constant(k, if op == Sub { lo } else { hi })]);
        }
        self.put([Else, r.load()]);
        self.end();
    }

    pub(super) fn parts(&mut self, prim: &Prim, args: &[Arg], dst: Option<Loc>, at: Span) -> Result {
        let k = match *prim {
            Prim::Parts(_, k) | Prim::NarrowParts { to: k, .. } => k,
            _ => return Err((at, prim.name())),
        };
        for a in args {
            self.expr(&a.expr)?;
        }
        let [a, b, r] = self.scratch(k);
        let mut div = None;
        match *prim {
            Prim::Parts(CheckedOp::Div, _) => div = Some(self.divisor(k, true, None)),
            Prim::Parts(op, _) => {
                let bin = match op {
                    CheckedOp::Add => BinOp::Add,
                    CheckedOp::Sub => BinOp::Sub,
                    CheckedOp::Mul => BinOp::Mul,
                    CheckedOp::Div => unreachable!(),
                };
                self.arithmetic(k, bin, Overflow::Checked, None);
            }
            Prim::NarrowParts { from, .. } => {
                let x = self.scratch(from)[0];
                let (lo, hi) = k.range();
                let ty = Types::int(from);
                self.put([x.store(), I32Const(0)]);
                if from.range().0 < lo {
                    self.put([x.load(), constant(from, lo), cmp(CmpOp::Lt, ty), I32Or]);
                }
                if from.range().1 > hi {
                    self.put([x.load(), constant(from, hi), cmp(CmpOp::Gt, ty), I32Or]);
                }
                self.put([x.load()]);
                if from.bits() == 64 && k.bits() < 64 {
                    self.put([I32WrapI64]);
                } else if from.bits() < 64 && k.bits() == 64 {
                    self.put([extend(from)]);
                }
                self.put([r.store()]);
            }
            _ => unreachable!(),
        }
        let Some(dst) = dst else {
            self.put([Drop]);
            return Ok(());
        };
        let ok = dst.field(self.cx, 0, at);
        let value = dst.field(self.cx, 1, at);
        self.open(If(Empty), Label::Other);
        self.write(ok, [I32Const(0)], at);
        self.write(value, [constant(k, 0)], at);
        self.put([Else]);
        self.write(ok, [I32Const(1)], at);
        if let Some(op) = div {
            self.write(value, [a.load(), b.load(), op], at);
        } else {
            self.write(value, [r.load()], at);
        }
        self.end();
        Ok(())
    }

    fn overflow64(&mut self, signed: bool, op: BinOp) {
        let [a, b, r] = self.wide;
        match op {
            BinOp::Add | BinOp::Sub if signed => {
                let other = if op == BinOp::Add { r } else { a };
                self.put([a.load(), r.load(), I64Xor, b.load(), other.load(), I64Xor, I64And, I64Const(0), I64LtS]);
            }
            BinOp::Add => self.put([r.load(), a.load(), I64LtU]),
            BinOp::Sub => self.put([a.load(), b.load(), I64LtU]),
            _ => {
                // r / a == b iff the product fits. Avoid both division traps.
                self.put([a.load(), I64Eqz]);
                self.open(If(w::BlockType::Result(I32)), Label::Other);
                self.put([I32Const(0), Else]);
                if signed {
                    self.put([a.load(), I64Const(-1), I64Eq, b.load(), I64Const(i64::MIN), I64Eq, I32And]);
                    self.open(If(w::BlockType::Result(I32)), Label::Other);
                    self.put([I32Const(1), Else]);
                }
                self.put([r.load(), a.load(), if signed { I64DivS } else { I64DivU }, b.load(), I64Ne]);
                if signed {
                    self.end();
                }
                self.end();
            }
        }
    }
}
