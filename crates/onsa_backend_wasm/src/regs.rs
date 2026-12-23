//! Small values occupy consecutive locals, in field order.
use super::*;
use Loc::*;

fn collect(m: &Module, t: CTy, out: &mut Vec<w::ValType>, left: &mut u32) -> Option<()> {
    // Count even empty subtrees: a small number of leaves need not mean a small walk.
    *left = left.checked_sub(1)?;
    match m.tys.kind(t) {
        TyKind::Tuple(ts) => {
            for &ty in ts {
                collect(m, ty, out, left)?;
            }
        }
        TyKind::Struct(id) => {
            let TypeDefKind::Struct { fields } = &m.ty(*id).kind else { return None };
            for &(_, ty) in fields {
                collect(m, ty, out, left)?;
            }
        }
        TyKind::Enum(_) => {
            // Only one payload may occupy the bytes following the tag.
            *left = left.checked_sub(1)?;
            out.push(I32);
            let mut payloads = memory::variants(m, t).iter().filter(|(_, ts)| !ts.is_empty());
            if let Some((_, ts)) = payloads.next() {
                if payloads.next().is_some() {
                    return None;
                }
                for &ty in ts {
                    collect(m, ty, out, left)?;
                }
            }
        }
        TyKind::Array(elem, n) if *n <= 4 => {
            if *n != 0 {
                let (start, before) = (out.len(), *left);
                collect(m, *elem, out, left)?;
                *left = left.checked_sub((before - *left) * (n - 1))?;
                let end = out.len();
                for _ in 1..*n {
                    out.extend_from_within(start..end);
                }
            }
        }
        TyKind::Ref(_) | TyKind::Buf(_) => return None,
        _ => {
            let types = scalar_types(m, t)?;
            *left = left.checked_sub(types.len().saturating_sub(1) as u32)?;
            out.extend(types);
        }
    }
    (out.len() <= 8).then_some(())
}

pub(super) fn leaves(m: &Module, t: CTy) -> Option<Vec<w::ValType>> {
    let mut v = vec![];
    collect(m, t, &mut v, &mut 64)?;
    Some(v)
}

pub(super) fn allocate(types: &mut Vec<w::ValType>, m: &Module, t: CTy) -> Loc {
    let first = Reg(types.len() as u32);
    types.extend(leaves(m, t).unwrap());
    wrap(m, first, t)
}

fn wrap(m: &Module, r: Reg, t: CTy) -> Loc {
    match m.tys.kind(t) {
        k if paired(k) => Pair(r, Reg(r.0 + 1), t),
        _ if m.tys.is_aggregate(t) || t == Types::UNIT => Regs(r, t),
        _ => Local(r),
    }
}

pub(super) fn project(m: &Module, mut r: Reg, before: impl Iterator<Item = CTy>, ty: CTy) -> Loc {
    for t in before {
        r.0 += leaves(m, t).unwrap().len() as u32;
    }
    wrap(m, r, ty)
}

// Expand only the memory side of a copy. Registers are already consecutive.
fn scalars(cx: &Context, l: Loc, at: Span, out: &mut Vec<Loc>) {
    let m = cx.m;
    let Mem(_, _, t) = l else { unreachable!() };
    let n = match m.tys.kind(t) {
        TyKind::Unit => return,
        k if paired(k) => return out.extend(l.words()),
        TyKind::Tuple(ts) => ts.len(),
        TyKind::Array(_, n) => *n as usize,
        TyKind::Struct(id) => {
            let TypeDefKind::Struct { fields } = &m.ty(*id).kind else { unreachable!() };
            fields.len()
        }
        TyKind::Enum(_) => {
            out.push(l.tag(m, at));
            for (tag, (_, ts)) in memory::variants(m, t).iter().enumerate() {
                for i in 0..ts.len() {
                    scalars(cx, l.payload(m, tag as u32, i as u32, at), at, out);
                }
            }
            return;
        }
        _ => return out.push(l),
    };
    for i in 0..n {
        scalars(cx, l.field(cx, i as u32, at), at, out);
    }
}

impl Body<'_> {
    fn parts_of(&self, l: Loc, at: Span) -> Vec<Loc> {
        let mut out = vec![];
        match l {
            Mem(..) => scalars(self.cx, l, at, &mut out),
            Local(_) => out.push(l),
            Pair(..) => out.extend(l.words()),
            Regs(r, t) => out.extend((0..leaves(self.cx.m, t).unwrap().len() as u32).map(|i| Local(Reg(r.0 + i)))),
            Split(_) => unreachable!(),
        }
        out
    }

    pub(super) fn push_parts(&mut self, src: Loc, at: Span) {
        for s in self.parts_of(src, at) {
            self.load(s);
        }
    }

    pub(super) fn pop_parts(&mut self, dst: Loc, at: Span) {
        for d in self.parts_of(dst, at).into_iter().rev() {
            let Local(r) = d else { unreachable!() };
            self.put([r.store()]);
        }
    }

    pub(super) fn copy_parts(&mut self, dst: Loc, src: Loc, at: Span) {
        if matches!(dst, Mem(..)) {
            let src = self.parts_of(src, at);
            let dsts = self.parts_of(dst, at);
            for (d, s) in dsts.into_iter().zip(src) {
                let Local(r) = s else { unreachable!() };
                self.write(d, [r.load()], at);
            }
        } else {
            // Read every leaf before overwriting any of the source registers.
            self.push_parts(src, at);
            self.pop_parts(dst, at);
        }
    }
}
