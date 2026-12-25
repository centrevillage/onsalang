//! R-636. Make a copy the last use of a borrowed parameter where only
//! scalar fields are read afterwards. V-05 keeps that parameter immutable,
//! and a field chain alone cannot fail, even on a path that skips the read.
//! Whether the copy can actually share storage is still up to homes::reuse.

use crate::{
    alias,
    ir::*,
    walk::{self, ChildMut, PartMut, Role},
};

const MAX_LEAVES: usize = 8;

// The copy that initializes the result. At the end of normalization
// result::place has not recorded the NRVO local yet.
pub(super) fn reuse_copy(m: &Module, f: &FnDef) -> Option<(LocalId, LocalId, usize)> {
    let r = match f.ret_local {
        Some(ResultLocal { local, by: ResultBy::Let }) => local,
        Some(_) => return None,
        None => super::result::nrvo(f)?,
    };
    let body = f.body.as_ref()?;
    let (k, b) = body.stmts.iter().enumerate().find_map(|(k, s)| match &s.kind {
        StmtKind::Let(l, Expr { kind: ExprKind::Local(b), .. }) if *l == r => Some((k, *b)),
        _ => None,
    })?;
    let p = f.params.iter().find(|p| p.local == b)?;
    reusable(m, f, p).then_some((r, b, k))
}

/// Whether the result of `f` may be built where `p` is (V-40): of a Copy type of no view, `p`
/// borrowed of that type, by address.
pub(super) fn reusable(m: &Module, f: &FnDef, p: &Param) -> bool {
    let facts = m.facts(f.ret);
    f.sret && facts.copy && !facts.views && p.mode == Mode::Borrow && p.ty == f.ret && p.mode.by_address(&m.tys, p.ty)
}

pub(super) fn module(m: &mut Module) {
    for i in 0..m.fns.len() {
        let f = &m.fns[i];
        let Some((_, param, before)) = reuse_copy(m, f) else { continue };
        let aliases = alias::with_views(f, &m.tys, &|t| m.facts(t).views);
        let f = &mut m.fns[i];
        let body = f.body.as_mut().unwrap();
        let mut scan = Scan { tys: &m.tys, aliases, param, leaves: vec![], skip: false };
        for s in &mut body.stmts[before + 1..] {
            walk::stmt_children_mut(s, &mut |c| scan.child(c));
        }
        if let Some(v) = &mut body.value {
            scan.expr(v, Role::Dest);
        }
        if scan.skip {
            continue;
        }
        // Commit only after seeing the entire suffix.
        let mut lets = vec![];
        for leaf in scan.leaves {
            let id = LocalId(f.locals.len() as u32);
            let value = leaf.reads[0].clone();
            f.locals.push(Local::value("__t", value.ty));
            for read in leaf.reads {
                read.kind = ExprKind::Local(id);
            }
            lets.push(Stmt { span: value.span, kind: StmtKind::Let(id, value) });
        }
        body.stmts.splice(before..before, lets);
    }
}

pub(super) fn scalar(tys: &Types, e: &Expr, role: Role) -> bool {
    matches!(role, Role::Read | Role::Dest) && tys.is_scalar(e.ty)
}

pub(super) fn fields(mut e: &Expr, mut field: impl FnMut(u32)) -> &Expr {
    while let ExprKind::Field { base, index } = &e.kind {
        field(*index);
        e = base;
    }
    e
}

struct Leaf<'a> {
    fields: Vec<u32>,
    reads: Vec<&'a mut Expr>,
}

struct Scan<'m, 'a> {
    tys: &'m Types,
    aliases: alias::Table,
    param: LocalId,
    leaves: Vec<Leaf<'a>>,
    skip: bool,
}

impl<'a> Scan<'_, 'a> {
    fn child(&mut self, c: ChildMut<'a>) {
        if self.skip {
            return;
        }
        match c {
            ChildMut::Expr(e, _, role) => self.expr(e, role),
            ChildMut::Place(Place::Local(l), _) => self.other(*l),
            ChildMut::Place(p, role) => walk::place_children_mut(p, role, &mut |c| self.child(c)),
            ChildMut::Block(b, ..) => walk::block_children_mut(b, Role::Read, &mut |p| match p {
                PartMut::Stmt(s) => walk::stmt_children_mut(s, &mut |c| self.child(c)),
                PartMut::Value(e, role) => self.expr(e, role),
            }),
        }
    }

    // An unhandled use (including the base of an index), possibly through
    // an alias or view made before the copy, rules out the entire rewrite.
    fn other(&mut self, l: LocalId) {
        alias::resolve(&self.aliases, &Place::Local(l)).alts(&mut |p| {
            self.skip |= p.root() == self.param
                || self
                    .aliases
                    .views(p.root())
                    .is_some_and(|ps| ps.iter().any(|q| q.as_ref().is_none_or(|q| q.root == self.param)));
        });
    }

    fn expr(&mut self, e: &'a mut Expr, role: Role) {
        if let ExprKind::Local(l) = e.kind {
            self.other(l);
            return;
        }
        if scalar(self.tys, e, role) {
            let mut fields = vec![];
            let base = self::fields(e, |i| fields.push(i));
            if matches!(base.kind, ExprKind::Local(r) if r == self.param) {
                if let Some(leaf) = self.leaves.iter_mut().find(|x| x.fields == fields) {
                    leaf.reads.push(e);
                } else if self.leaves.len() == MAX_LEAVES {
                    self.skip = true;
                } else {
                    self.leaves.push(Leaf { fields, reads: vec![e] });
                }
                return;
            }
        }
        walk::expr_children_mut(e, &mut |c| self.child(c));
    }
}
