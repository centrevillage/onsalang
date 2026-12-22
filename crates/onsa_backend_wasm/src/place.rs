//! A scalar WASM local or a typed location in linear memory.
use super::*;
use Ins::*;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Loc {
    Local(Reg),
    Mem(Reg, u32, CTy),
}
use Loc::*;

fn access(m: &Module, t: CTy, offset: u32) -> (Ins<'static>, Ins<'static>) {
    let (size, align) = size_align(m, t);
    let arg = w::MemArg { offset: offset.into(), align: align.ilog2(), memory_index: 0 };
    match (m.tys.kind(t), size) {
        (TyKind::Int(IntKind::I8), _) => (I32Load8S(arg), I32Store8(arg)),
        (TyKind::Int(IntKind::I16), _) => (I32Load16S(arg), I32Store16(arg)),
        (TyKind::Float(_), 4) => (F32Load(arg), F32Store(arg)),
        (TyKind::Float(_), 8) => (F64Load(arg), F64Store(arg)),
        (_, 1) => (I32Load8U(arg), I32Store8(arg)),
        (_, 2) => (I32Load16U(arg), I32Store16(arg)),
        (_, 4) => (I32Load(arg), I32Store(arg)),
        (_, 8) => (I64Load(arg), I64Store(arg)),
        _ => unreachable!(),
    }
}

pub(super) fn store(m: &Module, t: CTy, offset: u32) -> Ins<'static> {
    access(m, t, offset).1
}

impl Loc {
    fn memory(self, at: Span) -> (Reg, u32, CTy) {
        let Mem(r, off, t) = self else { onsa_diag::internal::bug(Some(at), "address of WASM local") };
        (r, off, t)
    }

    fn tag(self, m: &Module, at: Span) -> Self {
        let (r, off, t) = self.memory(at);
        Mem(r, off, memory::tag_type(m, t))
    }

    fn payload(self, m: &Module, tag: u32, i: u32, at: Span) -> Self {
        let (r, off, t) = self.memory(at);
        let (delta, ty) = memory::payload(m, t, tag, i);
        Mem(r, off + delta, ty)
    }

    pub(super) fn field(self, cx: &Context, i: u32, at: Span) -> Self {
        let m = cx.m;
        let (r, off, t) = self.memory(at);
        let ty = match *m.tys.kind(t) {
            TyKind::Array(elem, _) => elem,
            _ => Parts { tys: &m.tys, types: &m.types }.field(t, i).unwrap(),
        };
        Mem(r, off + cx.memory.offset(m, t, i), ty)
    }
}

impl Body<'_> {
    pub(super) fn tag(&mut self, e: &Expr) -> Result {
        let tag = self.location(e)?.tag(self.cx.m, e.span);
        self.load(tag);
        Ok(())
    }

    pub(super) fn switch(
        &mut self,
        e: &Expr,
        arms: &[(u32, onsa_core::Block)],
        default: Option<&onsa_core::Block>,
        dst: Option<Loc>,
    ) -> Result {
        let n = arms.len() + usize::from(default.is_some());
        if n <= 2 {
            self.tag(e)?;
            if n == 2 {
                self.put([I32Const(arms[0].0 as i32), I32Eq]);
                self.open(If(Empty), Label::Other);
                self.block(&arms[0].1, dst)?;
                self.put([Else]);
                self.block(default.unwrap_or_else(|| &arms[1].1), dst)?;
                self.end();
            } else {
                self.put([Drop]);
                if let Some(b) = default.or_else(|| arms.first().map(|a| &a.1)) {
                    self.block(b, dst)?;
                }
            }
            return Ok(());
        }
        // Branch out of i+1 nested blocks to start arm i. Gaps go to the last arm.
        self.open(Block(Empty), Label::Switch);
        let fallback = n as u32 - 1;
        let mut table = vec![];
        for (i, &(tag, _)) in arms.iter().enumerate() {
            let k = tag as usize;
            if k >= table.len() {
                table.resize(k + 1, fallback);
            }
            table[k] = i as u32;
        }
        for _ in 0..n {
            self.open(Block(Empty), Label::Other);
        }
        self.tag(e)?;
        self.put([BrTable(table.into(), fallback)]);
        for b in arms.iter().map(|a| &a.1).chain(default) {
            self.end();
            self.block(b, dst)?;
            self.put([Br(self.depth(Label::Switch, 0))]);
        }
        self.end();
        Ok(())
    }

    pub(super) fn address(&mut self, l: Loc, at: Span) {
        let (r, off, _) = l.memory(at);
        self.put([r.load()]);
        if off != 0 {
            self.put([I32Const(off as i32), I32Add]);
        }
    }

    pub(super) fn load(&mut self, l: Loc) {
        match l {
            Local(r) => self.put([r.load()]),
            Mem(_, _, Types::UNIT) => {}
            Mem(r, off, t) => self.put([r.load(), access(self.cx.m, t, off).0]),
        }
    }

    pub(super) fn write<const N: usize>(&mut self, dst: Loc, ops: [Ins<'_>; N], at: Span) {
        let (r, off, t) = dst.memory(at);
        self.put([r.load()]);
        self.put(ops);
        self.put([store(self.cx.m, t, off)]);
    }

    pub(super) fn store(&mut self, dst: Option<Loc>, e: &Expr) -> Result {
        if let Some(Mem(r, ..)) = dst
            && e.ty != Types::UNIT
        {
            self.put([r.load()]);
        }
        self.expr(e)?;
        if e.ty != Types::UNIT {
            self.put([match dst {
                Some(Local(r)) => r.store(),
                Some(Mem(_, off, t)) => store(self.cx.m, t, off),
                None => Drop,
            }]);
        }
        Ok(())
    }

    fn copy(&mut self, dst: Loc, src: Loc, size: u32, at: Span) {
        self.address(dst, at);
        self.address(src, at);
        self.put([I32Const(size as i32), MemoryCopy { src_mem: 0, dst_mem: 0 }]);
    }

    fn index(&mut self, base: Loc, i: &Expr, bounds: Bounds, at: Span) -> Result<Loc> {
        let (r, off, t) = base.memory(at);
        let TyKind::Array(elem, len) = *self.cx.m.tys.kind(t) else { return Err((at, "Index".into())) };
        self.expr(i)?;
        let p = Reg::allocate(&mut self.types, I32);
        if bounds == Bounds::Checked {
            self.put([LocalTee(p.0), I32Const(len as i32), I32GeU]);
            self.check(Check::Index, at);
            self.put([p.load()]);
        }
        self.put([I32Const(size_align(self.cx.m, elem).0 as i32), I32Mul, r.load(), I32Add, p.store()]);
        Ok(Mem(p, off, elem))
    }

    pub(super) fn place(&mut self, p: &Place, at: Span) -> Result<Option<Loc>> {
        match p {
            Place::Local(l) => Ok(self.local(*l)),
            Place::Field(b, i) => Ok(Some(self.place(b, at)?.unwrap().field(self.cx, *i, at))),
            Place::Index(b, i, span, bounds) => {
                let base = self.place(b, at)?.unwrap();
                self.index(base, i, *bounds, *span).map(Some)
            }
            Place::Payload(b, tag, i) => Ok(Some(self.place(b, at)?.unwrap().payload(self.cx.m, *tag, *i, at))),
            Place::Pick { .. } => Err((at, "Pick".into())),
        }
    }

    pub(super) fn temp(&self, e: &Expr) -> Loc {
        Mem(self.fp, self.frame.temps[&std::ptr::from_ref(e)], e.ty)
    }

    pub(super) fn location(&mut self, e: &Expr) -> Result<Loc> {
        let m = self.cx.m;
        Ok(match &e.kind {
            ExprKind::Local(l) => self.local(*l).unwrap(),
            ExprKind::Move(p) => self.place(p, e.span)?.unwrap(),
            ExprKind::Field { base, index } => self.location(base)?.field(self.cx, *index, e.span),
            ExprKind::Index { base, index, bounds } => {
                let b = self.location(base)?;
                self.index(b, index, *bounds, e.span)?
            }
            ExprKind::Payload { base, tag, index } => self.location(base)?.payload(m, *tag, *index, e.span),
            ExprKind::EventRead(base, part) => {
                let (r, off, ty) = self.location(base)?.memory(e.span);
                let offset = match part {
                    EventPart::Pos => 0,
                    EventPart::Input => size_align(m, Types::U32).0,
                    EventPart::Value(_) => m.layouts().payload_offset(m, ty),
                };
                Mem(r, off + offset, e.ty)
            }
            ExprKind::Const(c) => {
                let r = Reg::allocate(&mut self.types, I32);
                let addr = self.cx.memory.constants[&m.const_value(*c).unwrap()];
                self.put([I32Const(addr as i32), r.store()]);
                Mem(r, 0, e.ty)
            }
            _ => {
                let t = self.temp(e);
                self.build(Some(t), e)?;
                t
            }
        })
    }

    pub(super) fn aggregate(&mut self, dst: Option<Loc>, e: &Expr) -> Result {
        use ExprKind as E;
        let m = self.cx.m;
        let cx = self.cx;
        let field = |i| dst.map(|l| l.field(cx, i, e.span));
        match &e.kind {
            E::Call { callee: Callee::Fn(id), args } => self.call(*id, args, dst, e)?,
            E::Prim { prim, args } => self.parts(prim, args, dst, e.span)?,
            E::Variant { tag, fields, .. } => {
                if let Some(l) = dst {
                    self.write(l.tag(m, e.span), [I32Const(*tag as i32)], e.span);
                }
                for (i, v) in fields.iter().enumerate() {
                    self.build(dst.map(|l| l.payload(m, *tag, i as u32, e.span)), v)?;
                }
            }
            E::Struct { fields, .. } => {
                for (i, v) in fields {
                    self.build(field(*i), v)?;
                }
            }
            E::Tuple(xs) | E::Array(xs) => {
                for (i, v) in xs.iter().enumerate() {
                    self.build(field(i as u32), v)?;
                }
            }
            E::Repeat { elem, n } => {
                self.build(if *n == 0 { None } else { field(0) }, elem)?;
                if let Some(d) = dst {
                    // Double the initialized prefix. Each copy reads only complete elements.
                    let mut count = 1;
                    while count < *n {
                        let take = count.min(*n - count);
                        self.copy(field(count).unwrap(), d, take * size_align(m, elem.ty).0, e.span);
                        count += take;
                    }
                }
            }
            E::Local(_)
            | E::Field { .. }
            | E::Index { .. }
            | E::Move(_)
            | E::Const(_)
            | E::Payload { .. }
            | E::EventRead(..) => {
                let src = self.location(e)?;
                if let Some(d) = dst
                    && d != src
                {
                    self.copy(d, src, size_align(m, e.ty).0, e.span);
                }
            }
            E::Panic { msg, .. } => self.panic(msg.0 as i32 + 1, e.span),
            _ => return Err(unsupported(e)),
        }
        Ok(())
    }
}
