//! Bind Core's storage choices at each Let (V-38–40).
use super::*;
use Ins::*;

impl Body<'_> {
    pub(super) fn let_(&mut self, l: LocalId, e: &Expr, at: Span) -> Result {
        let f = self.def.unwrap();
        if Some(l) == f.result_local()
            && let Some(b) = f.reuse
        {
            // The caller may still need b and pass a separate result buffer.
            let dst = self.local(l).unwrap();
            let src = self.local(b).unwrap();
            self.address(dst, at);
            self.address(src, at);
            self.put([I32Ne]);
            self.open(If(Empty), Label::Other);
            self.copy(dst, src, size_align(self.cx.m, e.ty).0, at);
            self.end();
            return Ok(());
        }
        let homes = f.homes_of(l);
        if let Some(y) = homes.first().and_then(|h| h.save) {
            self.save(y)?;
        }
        if self.saved.contains_key(&l) {
            return self.check_saved(e);
        }
        for h in homes {
            let loc = self.place(&h.at, at)?.unwrap();
            match h.part {
                None => self.locals[l.0 as usize] = Some(loc),
                Some(k) => {
                    self.split.insert((l, k), loc);
                }
            }
        }
        if f.skips_fill(l) {
            return Ok(());
        }
        self.put_value(&Place::Local(l), e, at)
    }

    pub(super) fn put_value(&mut self, p: &Place, e: &Expr, at: Span) -> Result {
        if self.def.unwrap().same_storage(p, e) {
            return Ok(());
        }
        let dst = self.place(p, at)?;
        self.build(dst, e)
    }

    // Read into y before the call overwrites its array. An out-of-range
    // address must not even be loaded; only the original Let may panic.
    fn save(&mut self, y: LocalId) -> Result {
        let e = self.saved[&y];
        let ExprKind::Index { base, index, bounds } = &e.kind else { unreachable!() };
        if *bounds == Bounds::Known {
            return self.store(self.local(y), e);
        }
        let TyKind::Array(_, n) = *self.cx.m.tys.kind(base.ty) else { unreachable!() };
        let ty = value_types(self.cx.m, e.ty, e.span)?[0];
        self.store_scalar(self.local(y), e, |code| {
            code.expr(index)?;
            code.put([I32Const(n as i32), I32LtU]);
            code.open(If(w::BlockType::Result(ty)), Label::Other);
            let array = code.location(base)?;
            let element = code.index(array, index, Bounds::Known, e.span)?;
            code.load(element);
            code.put([
                Else,
                match ty {
                    I32 => I32Const(0),
                    I64 => I64Const(0),
                    F32 => F32Const(0.0.into()),
                    F64 => F64Const(0.0.into()),
                    _ => unreachable!(),
                },
            ]);
            code.end();
            Ok(())
        })
    }

    fn check_saved(&mut self, e: &Expr) -> Result {
        if let ExprKind::Index { base, index, bounds: Bounds::Checked } = &e.kind {
            let TyKind::Array(_, n) = *self.cx.m.tys.kind(base.ty) else { unreachable!() };
            self.expr(index)?;
            self.put([I32Const(n as i32), I32GeU]);
            self.check(Check::Index, e.span);
        }
        Ok(())
    }
}
