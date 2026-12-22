//! Span operations. Keep both words live across evaluation of later arguments.
use super::*;
use Ins::*;
use onsa_core::prim::Prim;

impl Body<'_> {
    fn span_element(&mut self, data: Reg, i: Reg, elem: CTy) -> Loc {
        let p = Reg::allocate(&mut self.types, I32);
        self.put([i.load()]);
        self.element(Loc::Local(data), 0, elem, p)
    }

    fn span_value(&mut self, x: &Expr) -> Result<(Reg, Reg)> {
        let data = Reg::allocate(&mut self.types, I32);
        let len = Reg::allocate(&mut self.types, I32);
        self.build(Some(Loc::Pair(data, len, x.ty)), x)?;
        Ok((data, len))
    }

    pub(super) fn span_prim(&mut self, prim: &Prim, args: &[Arg], at: Span) -> Result {
        let m = self.cx.m;
        let x = &args[0].expr;
        let elem = match *m.tys.kind(x.ty) {
            TyKind::Array(_, n) if matches!(prim, Prim::Len) => {
                self.put([I32Const(n as i32)]);
                return Ok(());
            }
            TyKind::Span(t) => t,
            _ => return Err((x.span, dump::type_name(m, x.ty))),
        };
        let (data, len) = self.span_value(x)?;
        let size = size_align(m, elem).0;
        match prim {
            Prim::Len => self.put([len.load()]),
            Prim::Slice => {
                let [from, to, _] = self.small;
                self.expr(&args[1].expr)?;
                self.expr(&args[2].expr)?;
                self.put([to.store(), from.store(), from.load(), to.load(), I32GtU]);
                self.put([to.load(), len.load(), I32GtU, I32Or]);
                self.check(Check::Slice, at);
                self.put([data.load(), from.load(), I32Const(size as i32), I32Mul, I32Add]);
                self.put([to.load(), from.load(), I32Sub]);
            }
            Prim::Fill => {
                let value = &args[1].expr;
                let aggregate = m.tys.is_aggregate(elem);
                let src = if aggregate {
                    Some(self.location(value)?)
                } else {
                    let tmp = Loc::allocate(&mut self.types, elem, value_types(m, elem, at)?);
                    self.build(tmp, value)?;
                    tmp
                };
                if let Some(src) = src {
                    let i = Reg::allocate(&mut self.types, I32);
                    self.elements(i, len.load(), |code| {
                        let dst = code.span_element(data, i, elem);
                        if aggregate {
                            code.copy(dst, src, size, at);
                        } else {
                            code.address(dst, at);
                            code.load(src);
                            code.put([place::store(m, elem, 0)]);
                        }
                        Ok(())
                    })?;
                }
            }
            Prim::CopyFrom | Prim::AddFrom => {
                let (src, n) = self.span_value(&args[1].expr)?;
                self.put([len.load(), n.load(), I32Ne]);
                self.check(Check::Length, at);
                if matches!(prim, Prim::CopyFrom) {
                    self.put([
                        data.load(),
                        src.load(),
                        len.load(),
                        I32Const(size as i32),
                        I32Mul,
                        MemoryCopy { src_mem: 0, dst_mem: 0 },
                    ]);
                } else {
                    let i = Reg::allocate(&mut self.types, I32);
                    self.elements(i, len.load(), |code| {
                        let d = code.span_element(data, i, elem);
                        let s = code.span_element(src, i, elem);
                        code.address(d, at);
                        code.load(d);
                        code.load(s);
                        match *m.tys.kind(elem) {
                            TyKind::Int(k) => code.arithmetic(k, BinOp::Add, Overflow::Checked, Some(at)),
                            TyKind::Float(_) => code.put([float::width(elem)(F32Add, F64Add)]),
                            _ => unreachable!(),
                        }
                        code.put([place::store(m, elem, 0)]);
                        Ok(())
                    })?;
                }
            }
            _ => unreachable!(),
        }
        Ok(())
    }
}
