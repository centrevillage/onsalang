//! Bind Core's storage choices at each Let (V-38–40).
use super::*;

// Only large aggregates use Core's storage equivalences. A small value
// keeps its own storage even when its address is taken.
pub(super) fn uses_home(m: &Module, t: CTy) -> bool {
    m.tys.is_aggregate(t) && regs::leaves(m, t).is_none()
}

pub(super) fn binds(m: &Module, f: &FnDef, h: &Home) -> bool {
    let t = f.locals[h.local.0 as usize].ty;
    let ty = h.part.map_or(t, |k| Parts { tys: &m.tys, types: &m.types }.field(t, k).unwrap());
    uses_home(m, ty)
}

impl Body<'_> {
    pub(super) fn let_(&mut self, l: LocalId, e: &Expr, at: Span) -> Result {
        let f = self.cx.m.fn_(self.def.unwrap());
        let homes = f.homes_of(l);
        for h in homes.iter().filter(|h| binds(self.cx.m, f, h)) {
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
        let same = if uses_home(self.cx.m, e.ty) {
            self.cx.m.fn_(self.def.unwrap()).same_storage(p, e)
        } else {
            e.read_place().is_some_and(|q| p.same_path(&q))
        };
        if same {
            return Ok(());
        }
        let dst = self.place(p, at)?;
        self.build(dst, e)
    }
}
