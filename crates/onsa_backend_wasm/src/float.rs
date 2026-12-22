use super::*;
use Ins::*;
use onsa_core::prim::{MathFn, NAN_BITS_F32, NAN_BITS_F64, Prim};

type Op = Ins<'static>;

pub(super) fn width(ty: CTy) -> impl Fn(Op, Op) -> Op {
    move |small, wide| if ty == Types::float(FloatKind::F32) { small } else { wide }
}

pub(super) fn cmp(op: CmpOp, ty: CTy) -> Op {
    use CmpOp::*;
    let w = width(ty);
    match op {
        Eq => w(F32Eq, F64Eq),
        Ne => w(F32Ne, F64Ne),
        Lt => w(F32Lt, F64Lt),
        Le => w(F32Le, F64Le),
        Gt => w(F32Gt, F64Gt),
        Ge => w(F32Ge, F64Ge),
    }
}

impl Body<'_> {
    pub(super) fn float_binary(&mut self, op: BinOp, x: &Expr, y: &Expr) -> Result {
        if op == BinOp::Rem {
            return self.remainder(x, y);
        }
        self.expr(x)?;
        self.expr(y)?;
        let w = width(x.ty);
        self.put([match op {
            BinOp::Add => w(F32Add, F64Add),
            BinOp::Sub => w(F32Sub, F64Sub),
            BinOp::Mul => w(F32Mul, F64Mul),
            BinOp::Div => w(F32Div, F64Div),
            _ => unreachable!(),
        }]);
        Ok(())
    }

    pub(super) fn convert_float(&mut self, x: &Expr, to: CTy) -> Result {
        self.expr(x)?;
        if x.ty == to {
            return Ok(());
        }
        let w = width(to);
        if self.cx.m.tys.is_float(x.ty) {
            self.put([w(F32DemoteF64, F64PromoteF32)]);
        } else {
            let k = int::kind(x.ty);
            self.put([match (k.bits() == 64, k.signed()) {
                (false, true) => w(F32ConvertI32S, F64ConvertI32S),
                (false, false) => w(F32ConvertI32U, F64ConvertI32U),
                (true, true) => w(F32ConvertI64S, F64ConvertI64S),
                (true, false) => w(F32ConvertI64U, F64ConvertI64U),
            }]);
        }
        Ok(())
    }

    pub(super) fn prim(&mut self, prim: &Prim, args: &[Arg], e: &Expr) -> Result {
        use MathFn::*;
        use Prim::*;
        let arg = |i: usize| &args[i].expr;
        match *prim {
            Len | Slice | Fill | CopyFrom | AddFrom => self.span_prim(prim, args, e.span)?,
            Math(Fmod, _) => self.remainder(arg(0), arg(1))?,
            Math(f, k) if !f.is_exact() => {
                let id = soft(self.cx.m, f, k, e.span);
                self.call(&Callee::Fn(id), args, None, e)?;
            }
            Math(f, k) => {
                let w = width(Types::float(k));
                let op = match f {
                    Floor => w(F32Floor, F64Floor),
                    Ceil => w(F32Ceil, F64Ceil),
                    Trunc => w(F32Trunc, F64Trunc),
                    Round => w(F32Nearest, F64Nearest),
                    Abs => w(F32Abs, F64Abs),
                    Min => w(F32Min, F64Min),
                    Max => w(F32Max, F64Max),
                    Sqrt => w(F32Sqrt, F64Sqrt),
                    _ => return Err((e.span, prim.name())),
                };
                for a in args {
                    self.expr(&a.expr)?;
                }
                self.put([op]);
            }
            IsNan(k) | ToBits(k) => {
                self.expr(arg(0))?;
                let w = width(Types::float(k));
                let x = self.float[(k == FloatKind::F64) as usize];
                self.put([x.store()]);
                let bits = matches!(prim, ToBits(_));
                if bits {
                    let nan = w(I32Const(NAN_BITS_F32 as i32), I64Const(NAN_BITS_F64 as i64));
                    self.put([nan, x.load(), w(I32ReinterpretF32, I64ReinterpretF64)]);
                }
                self.put([x.load(), x.load(), w(F32Ne, F64Ne)]);
                if bits {
                    self.put([Select]);
                }
            }
            IsFinite(k) => {
                self.expr(arg(0))?;
                let w = width(Types::float(k));
                let inf = w(I32Const(f32::INFINITY.to_bits() as i32), I64Const(f64::INFINITY.to_bits() as i64));
                self.put([w(F32Abs, F64Abs), w(I32ReinterpretF32, I64ReinterpretF64), inf, w(I32LtU, I64LtU)]);
            }
            FromBits(k) => {
                self.expr(arg(0))?;
                self.put([width(Types::float(k))(F32ReinterpretI32, F64ReinterpretI64)]);
            }
            IntToFloat { .. } | FloatToFloat { .. } => self.convert_float(arg(0), e.ty)?,
            TruncToInt { to, sat, .. } => self.truncate(arg(0), to, sat, e.span)?,
            _ => return self.int_prim(prim, args, e.span),
        }
        Ok(())
    }

    fn truncate(&mut self, arg: &Expr, k: IntKind, sat: bool, at: Span) -> Result {
        let (lo, hi) = k.range();
        let wide = k.bits() == 64;
        if sat {
            self.expr(arg)?;
            let w = width(arg.ty);
            self.put([match (wide, k.signed()) {
                (false, true) => w(I32TruncSatF32S, I32TruncSatF64S),
                (false, false) => w(I32TruncSatF32U, I32TruncSatF64U),
                (true, true) => w(I64TruncSatF32S, I64TruncSatF64S),
                (true, false) => w(I64TruncSatF32U, I64TruncSatF64U),
            }]);
            if k.bits() < 32 {
                let r = self.small[0];
                let c = |n| int::constant(k, n);
                if k.signed() {
                    self.put([r.store(), r.load(), c(lo), r.load(), c(lo), I32GtS, Select]);
                }
                let lt = if k.signed() { I32LtS } else { I32LtU };
                self.put([r.store(), r.load(), c(hi), r.load(), c(hi), lt, Select]);
            }
        } else {
            self.convert_float(arg, Types::float(FloatKind::F64))?;
            let x = self.float[1];
            self.put([x.store(), x.load(), x.load(), F64Ne]);
            self.check(Check::Nan, at);
            // lo - 1 is exact except for I64, whose next smaller double already fails.
            let c = |n: i128| F64Const((n as f64).into());
            if k == IntKind::I64 {
                self.put([x.load(), c(lo), F64Lt]);
            } else {
                self.put([x.load(), c(lo - 1), F64Le]);
            }
            self.put([x.load(), c(hi + 1), F64Ge, I32Or]);
            self.check(Check::Range, at);
            let op = match (wide, k.signed()) {
                (false, true) => I32TruncF64S,
                (false, false) => I32TruncF64U,
                (true, true) => I64TruncF64S,
                (true, false) => I64TruncF64U,
            };
            self.put([x.load(), op]);
        }
        self.normalize(Types::int(k));
        Ok(())
    }

    fn remainder(&mut self, x: &Expr, y: &Expr) -> Result {
        self.cx.uses_fmod.set(true);
        self.convert_float(x, Types::float(FloatKind::F64))?;
        self.convert_float(y, Types::float(FloatKind::F64))?;
        self.put([Call(self.cx.fmod)]);
        if x.ty == Types::float(FloatKind::F32) {
            self.put([F32DemoteF64]);
        }
        Ok(())
    }
}

// Binary long division on the two 53-bit significands. The remainder is
// exact, including for subnormals, so F32 can use the same function.
pub(super) fn fmod(out: &mut Sections) {
    out.signature(&[F64, F64], &[F64]);
    let mut f = w::Function::new([(5, I64)]);
    let [x, y, a, b, ex, ey, shift] = [0, 1, 2, 3, 4, 5, 6].map(Reg);
    let mut put = |ops: &[Op]| {
        for op in ops {
            f.instruction(op);
        }
    };
    let c = I64Const;
    let inf = f64::INFINITY.to_bits() as i64;
    let hidden = 1 << 52;
    put(&[x.load(), F64Abs, I64ReinterpretF64, a.store(), y.load(), F64Abs, I64ReinterpretF64, b.store()]);
    put(&[b.load(), I64Eqz, b.load(), c(inf), I64GtU, I32Or, a.load(), c(inf), I64GeU, I32Or]);
    put(&[If(Empty), F64Const(f64::NAN.into()), Return, End]);
    put(&[a.load(), b.load(), I64LtU, If(Empty), x.load(), Return, End]);

    for (m, e) in [(a, ex), (b, ey)] {
        put(&[m.load(), c(52), I64ShrU, e.store(), e.load(), I64Eqz, If(Empty)]);
        put(&[m.load(), I64Clz, c(11), I64Sub, shift.store(), c(1), shift.load(), I64Sub, e.store()]);
        put(&[m.load(), shift.load(), I64Shl, m.store(), Else]);
        put(&[m.load(), c(hidden - 1), I64And, c(hidden), I64Or, m.store(), End]);
    }
    // At most 2098 steps, each leaving a < b before the next shift.
    put(&[Block(Empty), Loop(Empty)]);
    put(&[a.load(), b.load(), I64GeU, If(Empty), a.load(), b.load(), I64Sub, a.store(), End]);
    put(&[ex.load(), ey.load(), I64Eq, BrIf(1)]);
    put(&[a.load(), c(1), I64Shl, a.store(), ex.load(), c(1), I64Sub, ex.store(), Br(0), End, End]);

    // Normalize a nonzero remainder and restore the sign even for zero.
    put(&[a.load(), c(0), I64Ne, If(Empty)]);
    put(&[a.load(), I64Clz, c(11), I64Sub, shift.store(), a.load(), shift.load(), I64Shl, a.store()]);
    put(&[ex.load(), shift.load(), I64Sub, ex.store(), ex.load(), c(0), I64GtS, If(Empty)]);
    put(&[a.load(), ex.load(), c(1), I64Sub, c(52), I64Shl, I64Add, a.store(), Else]);
    put(&[a.load(), c(1), ex.load(), I64Sub, I64ShrU, a.store(), End, End]);
    put(&[a.load(), F64ReinterpretI64, x.load(), F64Copysign, End]);
    out.code.function(&f);
}
