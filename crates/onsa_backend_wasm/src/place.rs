//! WASM locals, typed locations in linear memory, and tuples split across locations.
use super::*;
use Ins::*;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Loc {
    Local(Reg),
    Pair(Reg, Reg, CTy),
    Mem(Reg, u32, CTy),
    Split(LocalId),
    Regs(Reg, CTy),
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
    pub(super) fn allocate(types: &mut Vec<w::ValType>, t: CTy, values: &[w::ValType]) -> Option<Self> {
        match values {
            [] => None,
            &[v] => Some(Local(Reg::allocate(types, v))),
            &[I32, I32] => Some(Pair(Reg::allocate(types, I32), Reg::allocate(types, I32), t)),
            _ => unreachable!(),
        }
    }

    pub(super) fn words(self) -> [Loc; 2] {
        match self {
            Pair(a, b, _) => [Local(a), Local(b)],
            Mem(r, off, _) => [Mem(r, off, Types::U32), Mem(r, off + 4, Types::U32)],
            _ => unreachable!(),
        }
    }

    fn memory(self, at: Span) -> (Reg, u32, CTy) {
        let Mem(r, off, t) = self else { onsa_diag::internal::bug(Some(at), "address of WASM local") };
        (r, off, t)
    }

    fn event(self, m: &Module, part: EventPart, ty: CTy, at: Span) -> Self {
        let (r, off, t) = self.memory(at);
        match part {
            EventPart::Pos => self.words()[0],
            EventPart::Input => self.words()[1],
            EventPart::Value(_) => Mem(r, off + m.layouts().payload_offset(m, t), ty),
        }
    }

    pub(super) fn tag(self, m: &Module, at: Span) -> Self {
        if let Regs(r, _) = self {
            return Local(r);
        }
        let (r, off, t) = self.memory(at);
        Mem(r, off, memory::tag_type(m, t))
    }

    pub(super) fn payload(self, m: &Module, tag: u32, i: u32, at: Span) -> Self {
        if let Regs(r, t) = self {
            let ts = &memory::variants(m, t)[tag as usize].1;
            return regs::project(m, Reg(r.0 + 1), ts[..i as usize].iter().copied(), ts[i as usize]);
        }
        let (r, off, t) = self.memory(at);
        let (delta, ty) = memory::payload(m, t, tag, i);
        Mem(r, off + delta, ty)
    }

    pub(super) fn field(self, cx: &Context, i: u32, at: Span) -> Self {
        let m = cx.m;
        let field = |t, k| match *m.tys.kind(t) {
            TyKind::Array(elem, _) => elem,
            _ => Parts { tys: &m.tys, types: &m.types }.field(t, k).unwrap(),
        };
        if let Regs(r, t) = self {
            return regs::project(m, r, (0..i).map(|k| field(t, k)), field(t, i));
        }
        let (r, off, t) = self.memory(at);
        Mem(r, off + cx.memory.offset(m, t, i), field(t, i))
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
            Split(_) => unreachable!(),
            Regs(_, Types::UNIT) => {}
            Regs(..) => unreachable!(),
            Local(r) => self.put([r.load()]),
            Mem(_, _, Types::UNIT) => {}
            Pair(a, b, _) => self.put([a.load(), b.load()]),
            Mem(_, _, t) if paired(self.cx.m.tys.kind(t)) => {
                for word in l.words() {
                    self.load(word);
                }
            }
            Mem(r, off, t) => self.put([r.load(), access(self.cx.m, t, off).0]),
        }
    }

    pub(super) fn write<const N: usize>(&mut self, dst: Loc, ops: [Ins<'_>; N], at: Span) {
        if let Local(r) = dst {
            self.put(ops);
            self.put([r.store()]);
            return;
        }
        let (r, off, t) = dst.memory(at);
        self.put([r.load()]);
        self.put(ops);
        self.put([store(self.cx.m, t, off)]);
    }

    pub(super) fn store(&mut self, dst: Option<Loc>, e: &Expr) -> Result {
        if paired(self.cx.m.tys.kind(e.ty)) {
            self.expr(e)?;
            match dst {
                Some(Pair(a, b, _)) => self.put([b.store(), a.store()]),
                Some(d @ Mem(..)) => {
                    let [a, b, _] = self.small;
                    self.put([b.store(), a.store()]);
                    for (word, r) in d.words().into_iter().zip([a, b]) {
                        self.write(word, [r.load()], e.span);
                    }
                }
                None => self.put([Drop, Drop]),
                _ => unreachable!(),
            }
            return Ok(());
        }
        self.store_scalar(dst, e, |code| code.expr(e))
    }

    pub(super) fn store_scalar(
        &mut self,
        dst: Option<Loc>,
        e: &Expr,
        value: impl FnOnce(&mut Self) -> Result,
    ) -> Result {
        if let Some(Mem(r, ..)) = dst
            && e.ty != Types::UNIT
        {
            self.put([r.load()]);
        }
        value(self)?;
        if e.ty != Types::UNIT {
            self.put([match dst {
                Some(Local(r)) => r.store(),
                Some(Pair(..) | Split(_) | Regs(..)) => unreachable!(),
                Some(Mem(_, off, t)) => store(self.cx.m, t, off),
                None => Drop,
            }]);
        }
        Ok(())
    }

    pub(super) fn copy(&mut self, dst: Loc, src: Loc, size: u32, at: Span) {
        if !matches!((dst, src), (Mem(..), Mem(..))) {
            return self.copy_parts(dst, src, at);
        }
        self.address(dst, at);
        self.address(src, at);
        self.put([I32Const(size as i32), MemoryCopy { src_mem: 0, dst_mem: 0 }]);
    }

    // The index is on the stack. Keep a constant field offset in the location.
    pub(super) fn element(&mut self, data: Loc, off: u32, elem: CTy, p: Reg) -> Loc {
        self.put([I32Const(size_align(self.cx.m, elem).0 as i32), I32Mul]);
        self.load(data);
        self.put([I32Add, p.store()]);
        Mem(p, off, elem)
    }

    pub(super) fn index(&mut self, base: Loc, i: &Expr, bounds: Bounds, at: Span) -> Result<Loc> {
        let t = match base {
            Regs(_, t) => {
                let n = memory::constant_index(self.cx.m, i)
                    .unwrap_or_else(|| onsa_diag::internal::bug(Some(at), "dynamic index of registers"));
                let TyKind::Array(elem, len) = *self.cx.m.tys.kind(t) else { unreachable!() };
                if n >= len {
                    self.put([I32Const(1)]);
                    self.check(Check::Index, at);
                    // Unreachable, even for an empty array with no first register.
                    return Ok(Mem(Reg::allocate(&mut self.types, I32), 0, elem));
                }
                return Ok(base.field(self.cx, n, at));
            }
            Mem(_, _, t) | Pair(_, _, t) => t,
            Local(_) | Split(_) => unreachable!(),
        };
        self.expr(i)?;
        let p = Reg::allocate(&mut self.types, I32);
        let checked = bounds == Bounds::Checked;
        if checked {
            self.put([LocalTee(p.0)]);
        }
        let (data, off, elem) = match *self.cx.m.tys.kind(t) {
            TyKind::Array(elem, len) => {
                let (r, off, _) = base.memory(at);
                if checked {
                    self.put([I32Const(len as i32)]);
                }
                (Local(r), off, elem)
            }
            TyKind::Span(elem) => {
                let [data, len] = base.words();
                if checked {
                    self.load(len);
                }
                (data, 0, elem)
            }
            _ => return Err((at, "Index".into())),
        };
        if checked {
            self.put([I32GeU]);
            self.check(Check::Index, at);
            self.put([p.load()]);
        }
        Ok(self.element(data, off, elem, p))
    }

    fn pick(&mut self, choice: &Expr, alts: &[Place], at: Span) -> Result<Option<Loc>> {
        let r = Reg::allocate(&mut self.types, I32);
        let mut result = None;
        self.open(Block(Empty), Label::Pick);
        for (i, alt) in alts.iter().enumerate() {
            let last = i + 1 == alts.len();
            if !last {
                self.expr(choice)?;
                self.put([I32Const(i as i32), I32Eq]);
                self.open(If(Empty), Label::Other);
            }
            let l = self.place(alt, at)?.unwrap();
            self.address(l, at);
            self.put([r.store()]);
            result = Some(Mem(r, 0, l.memory(at).2));
            if !last {
                self.put([Br(self.depth(Label::Pick, 0))]);
                self.end();
            }
        }
        self.end();
        Ok(result)
    }

    fn project(&mut self, mut base: Loc, i: u32, at: Span) -> Loc {
        if let Split(l) = base {
            return self.split[&(l, i)];
        }
        if let Mem(_, _, ty) = base
            && matches!(self.cx.m.tys.kind(ty), TyKind::Ref(_))
        {
            let p = Reg::allocate(&mut self.types, I32);
            self.load(base);
            self.put([p.store()]);
            base = Mem(p, 0, ty);
        }
        base.field(self.cx, i, at)
    }

    pub(super) fn place(&mut self, p: &Place, at: Span) -> Result<Option<Loc>> {
        match p {
            Place::Local(l) => Ok(self.local(*l)),
            Place::Field(b, i) => {
                let l = self.place(b, at)?.unwrap();
                Ok(Some(self.project(l, *i, at)))
            }
            Place::Index(b, i, span, bounds) => {
                let base = self.place(b, at)?.unwrap();
                self.index(base, i, *bounds, *span).map(Some)
            }
            Place::Payload(b, tag, i) => Ok(Some(self.place(b, at)?.unwrap().payload(self.cx.m, *tag, *i, at))),
            Place::Pick { choice, alts } => {
                // All alternatives have one root (V-35). For a scalar like
                // `v | v` that root itself is the only possible place.
                let root = self.local(p.root());
                if matches!(root, Some(Local(_) | Pair(..))) && !p.indexed() {
                    Ok(root)
                } else {
                    self.pick(choice, alts, at)
                }
            }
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
            ExprKind::Field { base, index } => {
                let l = self.location(base)?;
                self.project(l, *index, e.span)
            }
            ExprKind::Index { base, index, bounds } => {
                let b = self.location(base)?;
                self.index(b, index, *bounds, e.span)?
            }
            ExprKind::Payload { base, tag, index } => self.location(base)?.payload(m, *tag, *index, e.span),
            ExprKind::EventRead(base, part) => self.location(base)?.event(m, *part, e.ty, e.span),
            ExprKind::Const(c) => {
                let r = Reg::allocate(&mut self.types, I32);
                if m.const_(*c).skipped() {
                    self.put([Unreachable]);
                } else {
                    let addr = self.cx.memory.constants[&m.const_value(*c).unwrap()];
                    self.put([I32Const(addr as i32), r.store()]);
                }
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
            E::Call { callee, args } => self.call(callee, args, dst, e)?,
            E::Prim { prim, args } => self.parts(prim, args, dst, e.span)?,
            E::Event { input, fields } => {
                let part = |p, ty| dst.map(|l| l.event(m, p, ty, e.span));
                self.build(part(EventPart::Pos, Types::U32), &fields[0])?;
                if let Some(l) = part(EventPart::Input, Types::U32) {
                    self.write(l, [I32Const(*input as i32)], e.span);
                }
                self.build(part(EventPart::Value(*input), fields[1].ty), &fields[1])?;
            }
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
                    let part = dst.map(|l| self.project(l, *i, e.span));
                    self.build(part, v)?;
                }
            }
            E::Tuple(xs) | E::Array(xs) => {
                for (i, v) in xs.iter().enumerate() {
                    let part = dst.map(|l| self.project(l, i as u32, e.span));
                    self.build(part, v)?;
                }
            }
            E::Build { var, n, body, .. } => {
                let Some(Local(i)) = self.local(*var) else { unreachable!() };
                // Build once in memory even for registers. Unrolling multiplies nested bodies.
                let buffer = dst.map(|d| if matches!(d, Regs(..)) { self.temp(e) } else { d });
                self.elements(i, I32Const(*n as i32), |code| {
                    let target = buffer.map(|d| {
                        let (r, off, elem) = d.field(cx, 0, e.span).memory(e.span);
                        let p = Reg::allocate(&mut code.types, I32);
                        code.put([i.load()]);
                        code.element(Local(r), off, elem, p)
                    });
                    code.block(body, target)
                })?;
                if let Some(d @ Regs(..)) = dst {
                    self.copy_parts(d, self.temp(e), e.span);
                }
            }
            E::Repeat { elem, n } => {
                self.build(if *n == 0 { None } else { field(0) }, elem)?;
                if let Some(d @ Regs(..)) = dst {
                    for k in 1..*n {
                        self.copy_parts(d.field(cx, k, e.span), d.field(cx, 0, e.span), e.span);
                    }
                } else if let Some(d) = dst {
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
                // The caller may give the `reuse` argument as the result's storage.
                let reused = dst.is_some() && dst == self.ret && homes::uses_home(m, e.ty) && {
                    let f = m.fn_(self.def.unwrap());
                    f.result_local().is_some_and(|r| f.reused_copy(&Place::Local(r), e))
                };
                if let Some(d) = dst
                    && (reused || d != src)
                {
                    if reused {
                        self.address(d, e.span);
                        self.address(src, e.span);
                        self.put([I32Ne]);
                        self.open(If(Empty), Label::Other);
                    }
                    self.copy(d, src, size_align(m, e.ty).0, e.span);
                    if reused {
                        self.end();
                    }
                }
            }
            E::Panic { msg, .. } => self.panic(&self.cx.m.messages[msg.0 as usize], e.span),
            _ => return Err(unsupported(e)),
        }
        Ok(())
    }
}
