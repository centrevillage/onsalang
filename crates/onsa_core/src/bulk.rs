//! §12.4. Lowering emits children before parents, and replicas before their
//! container. Keep each state's id and give its second region a new id.
use crate::ir::*;
use crate::lower::flow::StateField;
use crate::target::fields;
use crate::walk::*;
use crate::{FixedField, FlowMeta};
use onsa_diag::Span;
use onsa_sema::flow::FieldInit;

#[derive(Debug, Clone)]
pub(crate) struct Split {
    pub(crate) id: TypeId,
    pub(crate) ty: CTy,
    // Original order, including the declaration of each field removed.
    pub(crate) slots: Vec<Slot>,
    // The corresponding bulk index of each fast child or replica array.
    pub(crate) peer: Vec<Option<u32>>,
    pub(crate) init: Option<FnId>,
    pub(crate) render: Option<FnId>,
}

#[derive(Debug, Clone)]
pub(crate) enum Slot {
    Fast(u32),
    Moved(u32, String, CTy),
}

impl Module {
    pub(crate) fn bulk_of(&self, t: CTy) -> Option<&Split> {
        let TyKind::Struct(id) = self.tys.kind(t) else { return None };
        self.facts.bulk.get(id)
    }
}

pub(crate) fn child(m: &Module, t: CTy) -> Option<(&Split, Option<u32>)> {
    let (t, n) = match *m.tys.kind(t) {
        TyKind::Array(e, n) => (e, Some(n)),
        _ => (t, None),
    };
    Some((m.bulk_of(t)?, n))
}

fn types(m: &mut Module, fl: &mut FlowMeta) {
    let root = fl.fns.state;
    let mut records = Vec::new();
    for (s, known) in &mut fl.states {
        let old = fields(m, *s).unwrap();
        if !old.iter().zip(&*known).any(|(f, x)| x.bulk || child(m, f.1).is_some()) {
            continue;
        }
        let id = TypeId(m.types.len() as u32);
        let original = old.to_vec();
        let ty = m.tys.intern(TyKind::Struct(id));
        let init = (*s == root).then_some(fl.fns.init);
        let mut split = Split { id, ty, slots: vec![], peer: vec![], init, render: fl.fns.render };
        let (mut fast, mut bulk, mut info) = (vec![], vec![], vec![]);
        let set = StateField { bulk: false, below: None, inferred: None, init: FieldInit::Set };
        let base = m.ty(*s).name.rsplit_once('.').unwrap().0;
        let name = crate::lower::flow::generated_name(base, "Bulk");
        let marks = std::mem::take(known);
        if *s == root {
            fast.push((FixedField::Bulk.name().into(), m.tys.intern(TyKind::Ref(id))));
            known.push(set);
            split.peer.push(None);
        }
        for ((name, t), x) in original.into_iter().zip(marks) {
            let k = bulk.len() as u32;
            if x.bulk {
                split.slots.push(Slot::Moved(k, name.clone(), t));
                bulk.push((name, t));
                info.push(x);
                continue;
            }
            let other = child(m, t).map(|(b, n)| (b.ty, n));
            if let Some((b, n)) = other {
                let ct = n.map_or(b, |n| m.tys.intern(TyKind::Array(b, n)));
                bulk.push((name.clone(), ct));
                // A child initializes its own part. Descend into replicas.
                info.push(if n.is_some() { set } else { StateField { init: FieldInit::Later, ..set } });
            }
            split.peer.push(other.map(|_| k));
            split.slots.push(Slot::Fast(fast.len() as u32));
            fast.push((name, t));
            known.push(x);
        }
        m.types[s.0 as usize].kind = TypeDefKind::Struct { fields: fast };
        m.types.push(TypeDef { name, kind: TypeDefKind::Struct { fields: bulk } });
        m.facts.declare(id, true);
        m.type_decls.insert(id, m.type_decls[&root]);
        m.facts.bulk.insert(*s, split);
        records.push((id, info));
    }
    fl.states.extend(records);
}

struct Body<'a> {
    m: &'a Module,
    parts: Parts<'a>,
    locals: &'a [Local],
    local: LocalId,
}

impl Body<'_> {
    fn field(&self, base: Expr, index: u32) -> Expr {
        let ty = self.parts.field(base.ty, index).unwrap();
        Expr::new(ty, base.span, ExprKind::Field { base: Box::new(base), index })
    }

    // Mirror a fast path in the bulk tree. Only a flow has a handle.
    fn mirror(&self, p: &Place, span: Span) -> Expr {
        match p {
            Place::Local(l) => self.field(Expr::new(self.locals[l.0 as usize].ty, span, ExprKind::Local(*l)), 0),
            Place::Index(b, i, at, bounds) => {
                let base = self.mirror(b, span);
                let ty = self.parts.elem(base.ty).unwrap();
                Expr::new(ty, *at, ExprKind::Index { base: Box::new(base), index: i.clone(), bounds: *bounds })
            }
            Place::Field(b, k) => {
                let ty = self.parts.place(self.locals, b).unwrap();
                let peer = self.m.bulk_of(ty).unwrap().peer[*k as usize].unwrap();
                self.field(self.mirror(b, span), peer)
            }
            _ => unreachable!(),
        }
    }

    fn rewrite(&self, c: ChildMut<'_>, span: Span) {
        let each = &mut |c| self.rewrite(c, span);
        match c {
            ChildMut::Block(b, ..) => {
                for s in &mut b.stmts {
                    let at = s.span;
                    stmt_children_mut(s, &mut |c| self.rewrite(c, at));
                    let (dst, e) = match &mut s.kind {
                        StmtKind::Assign(p, e) => (Some(p), e),
                        StmtKind::Let(_, e) => (None, e),
                        _ => continue,
                    };
                    if let ExprKind::Call { args, .. } = &mut e.kind
                        && let Some(b) = self.m.bulk_of(e.ty)
                    {
                        let expr = match dst {
                            Some(p) => self.mirror(p, s.span),
                            None => Expr::new(b.ty, s.span, ExprKind::Local(self.local)),
                        };
                        args.push(Arg { mode: Mode::Inout, expr });
                    }
                }
                if let Some(e) = &mut b.value {
                    each(ChildMut::Expr(e, Eval::Always, Role::Dest));
                }
            }
            ChildMut::Expr(e, ..) => {
                expr_children_mut(e, each);
                if let ExprKind::Field { base, index } = &mut e.kind
                    && let Some(s) = self.m.bulk_of(base.ty)
                {
                    match s.slots[*index as usize] {
                        Slot::Fast(i) => *index = i,
                        Slot::Moved(k, ..) => *e = self.field(self.mirror(&base.as_place().unwrap(), e.span), k),
                    }
                }
            }
            ChildMut::Place(p, r) => {
                place_children_mut(p, r, each);
                if let Place::Field(b, i) = p
                    && let Some(s) = self.m.bulk_of(self.parts.place(self.locals, b).unwrap())
                {
                    match s.slots[*i as usize] {
                        Slot::Fast(k) => *i = k,
                        Slot::Moved(k, ..) => *p = self.field(self.mirror(b, span), k).as_place().unwrap(),
                    }
                }
            }
        }
    }
}

fn function(m: &Module, fl: &FlowMeta, id: FnId, f: &mut FnDef) {
    let Some(b) = m.facts.bulk.get(&fl.fns.state) else { return };
    let local = LocalId(f.locals.len() as u32);
    let span = f.span;
    let parts = Parts { tys: &m.tys, types: &m.types };
    let cx = Body { m, parts, locals: &f.locals, local };
    let body = f.body.as_mut().unwrap();
    cx.rewrite(ChildMut::Block(body, Scope::Inline, Eval::Always), span);
    let kind = if id == fl.fns.init {
        let p = Place::Field(Box::new(Place::Local(f.ret_local.unwrap().local)), 0);
        let ptr = parts.field(f.ret, 0).unwrap();
        f.params.push(Param { local, ty: b.ty, mode: Mode::Inout });
        StmtKind::Assign(p, Expr::new(ptr, span, ExprKind::RefOf(Place::Local(local))))
    } else if Some(id) == fl.fns.render {
        StmtKind::Let(local, Expr::new(b.ty, span, ExprKind::Unset))
    } else {
        return;
    };
    f.locals.push(Local::value("bulk", b.ty));
    body.stmts.insert(0, Stmt { span, kind });
}

pub(crate) fn split(m: &mut Module, defs: &[onsa_sema::Def], pkg: &onsa_sema::Package) {
    let own: std::collections::HashSet<_> = pkg.modules.iter().map(|m| m.file).collect();
    let mut roots: Vec<_> = m.flows.iter().flat_map(|fl| fl.fns.generated()).chain(m.soft.values().copied()).collect();
    for (i, f) in m.fns.iter().enumerate() {
        if f.decl.map(|d| &defs[d.0 as usize]).is_some_and(|d| d.export.is_some() && own.contains(&d.name_span.file)) {
            roots.push(FnId(i as u32));
        }
    }
    let live = crate::reach(m, &roots);
    for (i, f) in m.fns.iter_mut().enumerate() {
        if !live.fns.contains(&FnId(i as u32)) {
            f.body = None;
            f.ret_local = None;
        }
    }
    let (mut flows, mut fns) = (std::mem::take(&mut m.flows), std::mem::take(&mut m.fns));
    for fl in &mut flows {
        types(m, fl);
        for id in fl.fns.generated() {
            function(m, fl, id, &mut fns[id.0 as usize]);
        }
    }
    m.flows = flows;
    m.fns = fns;
    m.rebuild_facts();
    m.writes = crate::writes::module(m);
    crate::lower::storage_and_moves(m, &m.init_fns());
}
