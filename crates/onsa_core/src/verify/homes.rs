//! V-38. A local with a home and the root of its place are names of V-21
//! (`aliased.rs`): a write through a home loses the root there, until a
//! write through the root or a copy of the same storage there; the roots
//! kept are lost nowhere at an exit. The shape, the overlaps of a call
//! and of a construction, and `save` are checked here.
use super::{R, Rule, V};
use crate::{
    ir::*,
    paths::{self, Path, Step},
    walk::{self, Child, Eval, Role},
};
use std::collections::{HashMap, HashSet};
type Key = (LocalId, Option<u32>);

// V-40, the shape. The parameter is a name of V-38 at the result
// (`Homes::resolve`): the V-21 walk rejects a use of it after a write there.
pub(super) fn check_reuse(m: &Module, form: super::Form, f: &FnDef, b: LocalId) -> R<()> {
    if form == super::Form::Normal
        && f.sret
        && m.facts(f.ret).copy
        && !m.facts(f.ret).views
        && f.params
            .iter()
            .any(|p| p.local == b && p.mode == Mode::Borrow && p.ty == f.ret && p.mode.by_address(&m.tys, p.ty))
        && matches!(f.ret_local, Some(ResultLocal { by: ResultBy::Let | ResultBy::Unnamed, .. }))
        && f.body.is_some()
    {
        return Ok(());
    }

    Err(super::VerifyError {
        rule: Rule::V40,
        fn_name: f.name.clone(),
        span: Some(f.span),
        message: "invalid reuse parameter or result initializer".into(),
    })
}

struct Pending<'a> {
    old: LocalId,
    base: &'a Expr,
    index: Option<LocalId>,
    block: &'a Block,
}

#[derive(Default)]
pub(super) struct Homes<'a> {
    reads: HashMap<LocalId, &'a Expr>,
    pending: HashMap<LocalId, Pending<'a>>,
    pub(super) stale: HashSet<LocalId>,
    pub(super) saved_base: Option<&'a Expr>,
    slots: HashMap<Key, Path>,
    split: HashSet<LocalId>,
    dest: HashMap<*const Expr, Place>,
    // Homes no write goes through.
    readonly: HashSet<Key>,
    // The blocks around, of `save`.
    pub(super) blocks: Vec<&'a Block>,
}

impl Homes<'_> {
    pub(super) fn on(&self) -> bool {
        !self.slots.is_empty()
    }
    fn resolved(&self, mut p: Option<Path>) -> Option<Path> {
        if let Some(q) = &mut p {
            self.resolve(q);
        }
        p
    }
    fn key(&self, p: &Path) -> Key {
        let part = match p.steps.first() {
            Some(Step::Field(i)) if self.split.contains(&p.root) => Some(*i),
            _ => None,
        };
        (p.root, part)
    }
    pub(super) fn resolve(&self, p: &mut Path) -> Option<Key> {
        let key = self.key(p);
        let at = self.slots.get(&key)?;
        p.root = at.root;
        p.steps.splice(..usize::from(key.1.is_some()), at.steps.iter().copied());
        // A home at the `reuse` parameter is at the result (M11-02 K3).
        if let Some(at) = self.slots.get(&(p.root, None)) {
            p.root = at.root;
            p.steps.splice(..0, at.steps.iter().copied());
        }
        Some(key)
    }
    pub(super) fn named(&self, f: &FnDef, l: LocalId) -> Vec<Path> {
        f.homes_of(l).iter().map(|x| self.slots[&(l, x.part)].clone()).collect()
    }
    fn to(&mut self, p: Place, v: &Expr) {
        crate::owns::tails(v, &mut |e| {
            self.dest.insert(e, p.clone());
        });
    }
}

impl<'a> V<'a> {
    fn home_error(&self, msg: &str) -> super::VerifyError {
        self.err(Rule::V38, msg)
    }
    pub(super) fn home_start(&mut self, f: &'a FnDef, body: &Block) -> R<()> {
        if f.homes.is_empty() && f.reuse.is_none() {
            return Ok(());
        }
        let key = |h: &Home| (h.local, h.part);
        if !self.normal.on || !f.homes.windows(2).all(|w| key(&w[0]) < key(&w[1])) {
            return Err(self.home_error("homes out of order or before normalization"));
        }
        let params: HashSet<_> = f.params.iter().map(|p| p.local).collect();
        let mut h = Homes { reads: f.saved_reads(), ..Homes::default() };
        for x in &f.homes {
            let (l, r) = (x.local, x.at.root());
            let local = &f.locals[l.0 as usize];
            let mut t = local.ty;
            if let Some(k) = x.part {
                if !matches!(self.kind(t)?, TyKind::Tuple(_)) || f.homes_of(l)[0].part.is_none() {
                    return Err(self.home_error("not a split tuple"));
                }
                t = self.of(self.parts().field(t, k))?;
                h.split.insert(l);
            }
            if local.kind != LocalKind::Value
                || params.contains(&l)
                || f.hoisted.contains(&l)
                || Some(l) == f.result_local()
                || !self.m.tys.is_aggregate(t)
                || !self.m.facts(t).copy
                || self.m.facts(local.ty).views
            {
                return Err(self.home_error("invalid home local"));
            }
            if !f.homes_of(r).is_empty()
                || f.locals[r.0 as usize].kind != LocalKind::Value
                || self.m.facts(f.locals[r.0 as usize].ty).views
            {
                return Err(self.home_error("invalid home root"));
            }
            if self.of(self.parts().place(&f.locals, &x.at))? != t {
                return Err(self.home_error("home type mismatch"));
            }
            h.slots.insert(
                key(x),
                Path::one(Path::of_place(self.aliases, &x.at)).ok_or_else(|| self.home_error("invalid home step"))?,
            );
        }
        if let (Some(b), Some(r)) = (f.reuse, f.result_local()) {
            h.slots.insert((b, None), Path { root: r, steps: vec![] });
        }
        if f.homes.iter().filter_map(|x| x.save).count() != h.reads.len() {
            return Err(self.home_error("missing or duplicate saved read"));
        }
        if let (Some(l), Some(v)) = (f.result_local(), &body.value) {
            h.to(Place::Local(l), v);
        }
        self.homes = h;
        // The roots of no `let` are named at the entry.
        let by_let = matches!(f.ret_local, Some(ResultLocal { by: ResultBy::Let, .. }));
        for l in f.params.iter().map(|p| p.local).chain(f.result_local().filter(|_| !by_let)) {
            if self.aliased.root_name(l) || Some(l) == f.reuse {
                self.alias_named(l, &Place::Local(l));
            }
        }
        Ok(())
    }
    // Open the interval before evaluating even the call arguments.
    // Only the base of the exact later Let is exempt from the stale read check.
    fn saved_stmt(&mut self, f: &FnDef, s: &Stmt) -> R<()> {
        if let StmtKind::ForRange { local, .. } = s.kind
            && (self.homes.pending.contains_key(&local) || self.homes.pending.values().any(|v| v.index == Some(local)))
        {
            return Err(self.home_error("loop redefines saved local"));
        }
        if s.kind.way().is_some() && !self.homes.pending.is_empty() {
            return Err(self.home_error("jump before saved read"));
        }
        if let StmtKind::Let(l, e) = &s.kind {
            let current = *self.homes.blocks.last().unwrap();
            if let Some(saved) = self.homes.pending.remove(l) {
                if !std::ptr::eq(current, saved.block) || !std::ptr::eq(self.homes.reads[l], e) {
                    return Err(self.home_error("saved read outside call block"));
                }
                self.homes.saved_base = Some(saved.base);
            }
            for h in f.homes_of(*l) {
                let Some(y) = h.save else { continue };
                let x = self.homes.reads[&y];
                let ExprKind::Index { base, index, bounds } = &x.kind else {
                    return Err(self.home_error("invalid saved read"));
                };
                let i = match index.kind {
                    ExprKind::Lit(Lit::Int(_)) => None,
                    ExprKind::Const(c) if self.const_(c)?.value().is_some() => None,
                    ExprKind::Local(i)
                        if self.visible.get(i.0 as usize) == Some(&true)
                            && f.locals[i.0 as usize].kind == LocalKind::Value =>
                    {
                        Some(i)
                    }
                    _ => return Err(self.home_error("invalid saved index")),
                };
                // A later guard may establish Known only at the original Let.
                if *bounds == Bounds::Known && !self.env.proved(index, base.ty, crate::bounds::Base::Expr(base)) {
                    return Err(self.home_error("saved index not known at call"));
                }
                if h.part.is_none()
                    && !self.visible[y.0 as usize]
                    && self.lets[y.0 as usize].is_none()
                    && self.kind(x.ty)?.is_numeric()
                    && let ExprKind::Local(old) = base.kind
                    && !f.homes_of(old).is_empty()
                    && let ExprKind::Call { callee: Callee::Fn(g), args } = &e.kind
                    && let Some(a) = self.callee(*g)?.reuse_index().and_then(|k| args.get(k))
                    && matches!(a.expr.kind, ExprKind::Local(v) if v == old)
                    && f.same_storage(&Place::Local(*l), base)
                    && let std::collections::hash_map::Entry::Vacant(entry) = self.homes.pending.entry(y)
                {
                    entry.insert(Pending { old, base, index: i, block: current });
                } else {
                    return Err(self.home_error("invalid saved element for reuse"));
                }
            }
        }
        Ok(())
    }
    pub(super) fn home_stmt(&mut self, s: &Stmt) -> R<()> {
        let Some(f) = self.f.filter(|_| self.homes.on()) else { return Ok(()) };
        if !self.homes.reads.is_empty() {
            self.saved_stmt(f, s)?;
        }
        // The `Let` of a name writes at its tails ([`V::home_tail`]).
        match (&s.kind, f.result_local()) {
            (StmtKind::Let(l, v), result) if !f.homes_of(*l).is_empty() => {
                for x in f.homes_of(*l) {
                    let r = x.at.root();
                    if !self.visible[r.0 as usize] && result != Some(r) {
                        return Err(self.home_error("home not visible"));
                    }
                    if self.read_only(&x.at)? {
                        self.homes.readonly.insert((x.local, x.part));
                    }
                }
                self.homes.to(Place::Local(*l), v);
            }
            (StmtKind::Let(l, v), _) if self.aliased.root_name(*l) => self.homes.to(Place::Local(*l), v),
            (StmtKind::Assign(p, v), _) => self.homes.to(p.clone(), v),
            (StmtKind::Return(Some(v)), Some(l)) => self.homes.to(Place::Local(l), v),
            _ => {}
        }
        Ok(())
    }
    pub(super) fn home_exit(&mut self) -> R<()> {
        if !self.homes.pending.is_empty() {
            return Err(self.home_error("missing saved element"));
        }
        if self.f.is_some_and(|f| f.homes.iter().any(|h| self.lets[h.local.0 as usize].is_none())) {
            return Err(self.home_error("home without let"));
        }
        self.alias_exit(false)
    }
    /// Whether the place of a home is read only: of a root not written, under
    /// a payload, or at the variable of a `for` (V-28).
    fn read_only(&self, at: &Place) -> R<bool> {
        let mut readonly = self.writable(at.root()).is_err();
        let mut p = at;
        loop {
            p = match p {
                Place::Local(_) => return Ok(readonly),
                Place::Field(b, _) => b,
                Place::Payload(b, ..) => {
                    readonly = true;
                    b
                }
                Place::Index(b, j, _, Bounds::Known) if j.ty == Types::U32 => {
                    match j.kind {
                        ExprKind::Local(k) if self.local_ty(k)? == Types::U32 && self.env.looped(k) => readonly = true,
                        ExprKind::Lit(Lit::Int(_)) => {}
                        _ => return Err(self.home_error("invalid home index")),
                    }
                    self.place_here(p, walk::PlaceRole::Alias)?;
                    b
                }
                _ => return Err(self.home_error("invalid home step")),
            };
        }
    }
    // Keep the logical root until we know which name the use goes through:
    // whether it is through a home.
    pub(super) fn home_use(&self, p: &mut Path, write: bool) -> R<bool> {
        let h = &self.homes;
        if !h.on() {
            return Ok(false);
        }
        if write && h.pending.values().any(|v| v.index == Some(p.root)) {
            return Err(self.home_error("write to saved index"));
        }
        if let Some(key) = h.resolve(p) {
            if write && h.readonly.contains(&key) {
                return Err(self.home_error("home not writable"));
            }
            return Ok(true);
        } else if h.split.contains(&p.root) && p.steps.is_empty() {
            return Err(self.home_error("whole tuple use"));
        }
        Ok(false)
    }
    pub(super) fn home_let(&mut self, l: LocalId) -> R<()> {
        let Some(f) = self.f.filter(|_| self.homes.on()) else { return Ok(()) };
        let local = Place::Local(l);
        if f.homes_of(l).is_empty() && !self.aliased.root_name(l) {
            self.alias_assigned(&local)?;
        } else if !f.homes_of(l).is_empty() && self.lets[l.0 as usize].is_some() {
            return Err(self.home_error("second home let"));
        }
        for y in f.homes_of(l).iter().filter_map(|x| x.save) {
            self.homes.stale.insert(self.homes.pending[&y].old);
        }
        self.alias_named(l, &local);
        Ok(())
    }

    pub(super) fn home_call(&self, e: &Expr) -> R<()> {
        if !self.homes.on() {
            return Ok(());
        }
        let args = match &e.kind {
            ExprKind::Call { args, .. } | ExprKind::Prim { args, .. } => args,
            _ => return Ok(()),
        };
        if !args.iter().any(|a| a.mode == Mode::Inout) {
            return Ok(());
        }
        let mut roots = HashMap::<_, Vec<_>>::new();
        let mut writes = vec![];
        paths::addressed(self.aliases, e, args, &self.m.tys, &|t| self.m.facts(t).views, &mut |x, mode, p| {
            let (x, p) = (std::ptr::from_ref(x), self.homes.resolved(p));
            if mode == Mode::Inout {
                writes.push((x, p.clone()));
            }
            roots.entry(p.as_ref().map(|q| q.root)).or_default().push((x, p));
        });
        for (x, p) in writes {
            if self
                .homes
                .pending
                .values()
                .any(|v| v.index.is_some() && p.as_ref().is_none_or(|p| Some(p.root) == v.index))
            {
                return Err(self.home_error("inout of saved index"));
            }
            let meets = |(y, q): &(_, Option<Path>)| x != *y && paths::meets(p.as_ref(), q.as_ref());
            let hit = match &p {
                Some(p) => [Some(p.root), None].iter().filter_map(|r| roots.get(r)).flatten().any(meets),
                None => roots.values().flatten().any(meets),
            };
            if hit {
                return Err(self.home_error("overlapping call arguments"));
            }
        }
        Ok(())
    }
    pub(super) fn home_tail(&mut self, e: &Expr) -> R<()> {
        let Some(f) = self.f.filter(|_| self.homes.on()) else { return Ok(()) };
        let Some(target) = self.homes.dest.remove(&std::ptr::from_ref(e)) else { return Ok(()) };
        let p = crate::alias::resolve(self.aliases, &target);
        let mut to = Path::of_place(self.aliases, &target);
        let h = &self.homes;
        if matches!(p, Place::Local(l) if h.split.contains(&l)) {
            if !matches!(e.kind, ExprKind::Tuple(_)) {
                return Err(self.home_error("whole tuple initializer"));
            }
            to = h.named(f, p.root());
        } else {
            for d in &mut to {
                h.resolve(d);
            }
        }
        let views = |t| self.m.facts(t).views;
        let mut hit = false;
        let mut check = |r| {
            let r = h.resolved(r);
            hit |= to.iter().any(|d| paths::meets(Some(d), r.as_ref()));
        };
        let fields = e.literal_fields();
        if let Some((a, args)) = reused(self, f, &p, e) {
            // Skip only this argument, even when another has identical text.
            paths::addressed(self.aliases, e, args, &self.m.tys, &views, &mut |x, _, path| {
                if !std::ptr::eq(x, a) {
                    check(path);
                }
            });
        } else if fields.is_none() {
            paths::built_reads(self.aliases, e, &self.m.tys, &views, &mut check);
        }
        let mut copies = vec![];
        let mut writes = vec![];
        let mut has_fields = false;
        for (i, x) in fields.into_iter().flatten() {
            has_fields = true;
            let d = Place::Field(Box::new(p.clone()), i);
            if f.same_storage(&d, x) {
                copies.push(d)
            } else {
                writes.push(Place::Field(Box::new(target.clone()), i));
                let mut read = |c| paths::reads(self.aliases, c, &self.m.tys, &views, &mut check);
                match reused(self, f, &d, x) {
                    // As of a tail: all but this argument, of the storage of this field (M11-02 K2c).
                    Some((a, _)) => walk::expr_children(x, &mut |c| {
                        if !matches!(c, Child::Expr(y, ..) if std::ptr::eq(y, a)) {
                            read(c)
                        }
                    }),
                    None => read(Child::Expr(x, Eval::Always, Role::Dest)),
                }
            }
        }
        if hit {
            return Err(self.home_error("overlap during construction"));
        }
        if f.same_storage(&p, e) {
            copies.push(p.clone());
        } else if !has_fields {
            writes.push(target);
        }
        copies.iter().for_each(|d| self.alias_copied(d));
        for d in writes {
            self.alias_assigned(&d)?;
        }
        Ok(())
    }
}

/// Of `e`, a direct call, its `reuse` argument of the storage of `d` by another name, and its arguments:
/// the same storage of `same_storage`, or a whole one of both resolved (`o` of `o at b`, M11-02 K3).
fn reused<'e>(v: &V, f: &FnDef, d: &Place, e: &'e Expr) -> Option<(&'e Expr, &'e [Arg])> {
    let ExprKind::Call { callee: Callee::Fn(g), args } = &e.kind else { return None };
    let a = &args.get(v.m.fn_(*g).reuse_index()?)?.expr;
    let at = |p: &Place| {
        Path::one(Path::of_place(v.aliases, p)).map(|mut q| {
            v.homes.resolve(&mut q);
            q
        })
    };
    let whole = at(d).filter(|q| q.steps.is_empty()).is_some_and(|q| a.read_place().and_then(|p| at(&p)) == Some(q));
    ((f.same_storage(d, a) || whole) && !a.read_place().is_some_and(|q| d.same_path(&q))).then_some((a, &args[..]))
}
