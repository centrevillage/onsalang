//! Read the old value before a reusable call (R-656, R-667). Keep a
//! failing read at its original site, including the call itself (§18.1).
use super::{build::*, homes};
use crate::bounds::{self, Base, Env};
use crate::ir::*;
use crate::walk::{self, ChildMut, Eval, Met, Of, PartMut, Role, Scope};
use onsa_diag::Span;

/// Decide each function once over the passes of the storage, when its windows no
/// longer wait for evaluation: a constant on the path may be a panic that closes
/// them (`constants::resolve`), and a leaf may wait for its constant index: then
/// whether one waits, to evaluate the module again (`Module::pending_save`).
pub(super) fn module(m: &mut Module, tables: &mut Option<bounds::Tables>) -> bool {
    let mut pending = false;
    for i in 0..m.fns.len() {
        let Some(body) = &m.fns[i].body.as_ref().filter(|_| !m.old_reads.contains(&FnId(i as u32))) else { continue };
        let mut any = false;
        writers(m, body, &mut |_, _| any = true);
        if !any {
            continue;
        }
        let mut waits = false;
        walk::walk_block(body, &mut |e| waits |= matches!(e.kind, ExprKind::ConstOnPath(_)));
        let was = windows(m, m.fns[i].clone());
        if waits {
            continue;
        }
        m.old_reads.insert(FnId(i as u32));
        let (mut skip, mut first) = (vec![false; was.locals.len()], vec![]);
        // Keep a writer only if it saves a copy; drop the others and try the next writer of
        // each old value, a few rounds; at last drop every writer of the old values whose
        // first writer saved nothing.
        for round in 0..4 {
            let (f, done, waits) = rewrite(m, i, &was, &skip, tables, None);
            if waits {
                m.old_reads.remove(&FnId(i as u32));
                pending = true;
                break;
            }
            let f = windows(m, f);
            let mut kept = true;
            for (new, old, saves, split) in done {
                // A split copies once itself.
                if saves.iter().filter(|(p, v)| f.same_storage(p, v)).count() <= usize::from(split) {
                    skip[new.0 as usize] = true;
                    kept = false;
                    first.extend((round == 0).then_some(old));
                }
            }
            if kept {
                m.fns[i] = f;
                break;
            }
            if round == 2 {
                skip.fill(false);
                writers(m, was.body.as_ref().unwrap(), &mut |new, old| skip[new.0 as usize] = first.contains(&old));
            }
        }
    }
    pending
}

/// A trial: the callee's copy `let r = b` of its reusable parameter as a writer, if each use after it
/// is a leaf of no check; kept where `homes::reuse` then holds (V-40). No call: no leaf's function.
pub(super) fn callee(m: &Module, i: usize, tables: &mut Option<bounds::Tables>) -> Option<FnDef> {
    let f = &m.fns[i];
    let Some(ResultLocal { local: r, by: ResultBy::Let }) = f.ret_local else { return None };
    let b = f.body.as_ref()?.stmts.iter().find_map(|s| match &s.kind {
        StmtKind::Let(l, Expr { kind: ExprKind::Local(b), .. }) if *l == r => Some(*b),
        _ => None,
    })?;
    f.params.iter().find(|p| p.local == b && homes::reusable(m, f, p))?;
    let (f, done, _) = rewrite(m, i, f, &[], tables, Some((r, b)));
    (!done.is_empty()).then_some(f)
}

/// Of each `Let` in `b` of a writer of an old local, the local and the old one.
fn writers(m: &Module, b: &Block, f: &mut dyn FnMut(LocalId, LocalId)) {
    walk::walk_decls(b, &mut |d| {
        if let Met::Decl(Stmt { kind: StmtKind::Let(new, e), .. }, _) = d
            && let Some(old) = homes::old_local(m, e)
        {
            f(*new, old)
        }
    });
}

fn windows(m: &Module, mut f: FnDef) -> FnDef {
    f.hoisted = super::storage::hoisted(m, &f);
    f.homes = homes::collect(m, &f).0;
    f
}

/// A writer rewritten: its local, its old local, the copies it may save (a place and the
/// value put there) and whether it splits.
type Done = (LocalId, LocalId, Vec<(Place, Expr)>, bool);

/// `was` with its writers rewritten, but those in `skip` (by local) and those already in
/// place; for each writer rewritten, its `Done`; and whether an index waits for its constant.
fn rewrite(
    m: &Module,
    i: usize,
    was: &FnDef,
    skip: &[bool],
    tables: &mut Option<bounds::Tables>,
    callee: Option<(LocalId, LocalId)>,
) -> (FnDef, Vec<Done>, bool) {
    let mut f = was.clone();
    let parts = Parts { tys: &m.tys, types: &m.types };
    let t = tables.get_or_insert_with(|| bounds::tables(m));
    let env = Env::new(parts, t, Some((FnId(i as u32), was)), None);
    let fixed = bounds::fixed(was.body.as_ref().unwrap(), &f.locals).0;
    let n = fixed.len();
    let mut ready = vec![None; n];
    for p in &f.params {
        if p.mode == Mode::Borrow && fixed[p.local.0 as usize] {
            ready[p.local.0 as usize] = Some((0, f.span, 0));
        }
    }
    let value = f.locals.iter().map(|l| l.kind == LocalKind::Value).collect();
    let (result, body) = (f.result_local(), f.body.as_mut().unwrap());
    let writers = (0..n).map(|_| None).collect();
    let (inits, waits) = (vec![None; n], Default::default());
    let mut scan = Scan { m, env, ready, writers, waits, fixed, value, inits, skip, result, callee, at: [0; 3] };
    scan.block(body, Role::Dest);
    let (mut done, mut lets) = (vec![], vec![vec![]; n]);
    let waits = scan.waits.get();
    let mut inits = std::mem::take(&mut scan.inits);
    for (id, w) in (0..).zip(scan.writers) {
        let Some(w) = w else { continue };
        // The copies the rewrite may save: of the call, and of the old value's own `let`.
        let own = inits[id as usize].take().map(|v| (Place::Local(LocalId(id)), v));
        let saves: Vec<_> = [(Place::Local(w.new), w.value.clone())]
            .into_iter()
            .chain(own)
            .filter(|(p, v)| !was.same_storage(p, v))
            .collect();
        if saves.is_empty() || callee.is_some() && (!w.other.is_empty() || w.leaves.is_empty()) {
            continue;
        }
        done.push((w.new, LocalId(id), saves, !w.other.is_empty()));
        let before = &mut lets[w.new.0 as usize];
        w.commit(m, LocalId(id), &mut |value| {
            let id = LocalId(f.locals.len() as u32);
            f.locals.push(Local::value("__t", value.ty));
            before.push(stmt(value.span, StmtKind::Let(id, value)));
            id
        });
    }
    insert(ChildMut::Block(body, Scope::Opens, Eval::Always), &mut lets);
    (f, done, waits)
}

/// Each statement of `lets` before the `Let` of its writer's local, in one walk.
fn insert(c: ChildMut<'_>, lets: &mut [Vec<Stmt>]) {
    match c {
        ChildMut::Block(b, ..) => {
            for s in std::mem::take(&mut b.stmts) {
                if let StmtKind::Let(l, _) = s.kind {
                    b.stmts.append(&mut lets[l.0 as usize]);
                }
                b.stmts.push(s);
            }
            walk::block_children_mut(b, Role::Read, &mut |p| match p {
                PartMut::Stmt(s) => walk::stmt_children_mut(s, &mut |c| insert(c, lets)),
                PartMut::Value(v, r) => insert(ChildMut::Expr(v, Eval::Always, r), lets),
            });
        }
        ChildMut::Expr(e, ..) => walk::expr_children_mut(e, &mut |c| insert(c, lets)),
        ChildMut::Place(p, r) => walk::place_children_mut(p, r, &mut |c| insert(c, lets)),
    }
}

struct Scan<'m, 'a> {
    m: &'m Module,
    env: Env<'m>,
    /// By local: the number of the first statement that may read it, its span and its block.
    ready: Vec<Option<(usize, Span, usize)>>,
    writers: Vec<Option<Writer<'a>>>,
    waits: std::cell::Cell<bool>,
    fixed: Vec<bool>,
    value: Vec<bool>,
    inits: Vec<Option<Expr>>,
    skip: &'m [bool],
    result: Option<LocalId>,
    /// The result's local and the parameter it copies, the only writer then (`callee`).
    callee: Option<(LocalId, LocalId)>,
    /// The number of the statement walked, of its block, and of the blocks so far.
    at: [usize; 3],
}

struct Writer<'a> {
    at: usize,
    new: LocalId,
    value: Expr,
    /// Each tail is a call: it reaches the depth of a leaf's function before it (§12.5).
    calls: bool,
    leaves: Vec<(&'a mut Expr, Option<Expr>, Expr, Vec<Step>)>,
    other: Vec<&'a mut LocalId>,
}

impl<'a> Scan<'_, 'a> {
    fn block(&mut self, b: &'a mut Block, role: Role) {
        let outer = self.at[1];
        self.at[1] = self.at[2];
        self.at[2] += 1;
        walk::block_children_mut(b, role, &mut |p| match p {
            PartMut::Stmt(s) => self.stmt(s),
            PartMut::Value(v, r) => self.expr(v, r, true),
        });
        self.at[1] = outer;
    }

    /// A writer of an old value is a `Let` in the block of the `Let` of the old value, so
    /// that its reads after it are in that block, run after it in the same run of the block.
    fn stmt(&mut self, s: &'a mut Stmt) {
        self.env.define(s);
        let [at, block, _] = self.at;
        self.at[0] += 1;
        let mut writer = None;
        match &s.kind {
            StmtKind::Let(new, e) => {
                let i = new.0 as usize;
                let old = match self.callee {
                    Some((r, b)) => (r == *new && matches!(e.kind, ExprKind::Local(l) if l == b)).then_some(b),
                    None => homes::old_local(self.m, e)
                        .filter(|&old| !self.skip[i] && self.result != Some(old) && self.fixed[i]),
                };
                if let Some(old) = old
                    && let Some((_, span, b)) = self.ready[old.0 as usize]
                    && b == block
                {
                    let value = Expr::new(e.ty, span, ExprKind::Local(old));
                    let mut calls = true;
                    crate::owns::tails(e, &mut |t| calls &= matches!(t.kind, ExprKind::Call { .. }));
                    writer = Some((old, Writer { at, new: *new, value, calls, leaves: vec![], other: vec![] }));
                }
                if self.fixed[i] && self.value[i] {
                    self.ready[i] = Some((at + 1, e.span, block));
                    if self.m.tys.is_aggregate(e.ty) && e.read_place().is_some() {
                        self.inits[i] = Some(e.clone());
                    }
                }
            }
            // Of one run of the body, its variable does not change.
            StmtKind::ForRange { local, .. } => self.ready[local.0 as usize] = Some((at + 1, s.span, block)),
            _ => {}
        }
        let entered = self.env.variable(Of::Stmt(s)).and_then(|v| self.env.enter(v));
        if let Stmt { kind: StmtKind::Let(_, e), .. } = s {
            self.expr(e, Role::Dest, true);
        } else {
            walk::stmt_children_mut(s, &mut |c| self.child(c));
        }
        self.env.leave(entered);
        if let Some((old, w)) = writer {
            self.writers[old.0 as usize].get_or_insert(w);
        }
    }

    fn child(&mut self, c: ChildMut<'a>) {
        match c {
            ChildMut::Expr(e, _, role) => self.expr(e, role, false),
            ChildMut::Place(Place::Local(l), _) => self.other(l),
            ChildMut::Place(p, r) => walk::place_children_mut(p, r, &mut |c| self.child(c)),
            ChildMut::Block(b, ..) => self.block(b, Role::Read),
        }
    }

    fn other(&mut self, l: &'a mut LocalId) {
        if let Some(w) = &mut self.writers[l.0 as usize] {
            w.other.push(l);
        }
    }

    fn expr(&mut self, e: &'a mut Expr, role: Role, statement: bool) {
        if matches!(role, Role::Read | Role::Dest)
            && self.m.tys.is_scalar(e.ty)
            && let Some((old, guard, read, key)) = self.leaf(e)
            && (statement || guard.is_none())
        {
            self.writers[old.0 as usize].as_mut().unwrap().leaves.push((e, guard, read, key));
        } else if let Expr { kind: ExprKind::Local(l), .. } = e {
            self.other(l);
        } else {
            walk::expr_children_mut(e, &mut |c| self.child(c));
        }
    }

    /// Of a leaf: its old local, the checks of its indices at its site, the read, a place of the
    /// caller (§12.5), each index `Known` where proved at a site that runs (of one that does not,
    /// anything is: not before the writer), else under its check where a local, as a
    /// later pass of the bounds would mark it (a constant one not proved before evaluation waits for
    /// it), its steps. Of one `Known` at its site only under a condition, the check guards the read.
    fn leaf(&self, e: &Expr) -> Option<(LocalId, Option<Expr>, Expr, Vec<Step>)> {
        let (mut read, call) = match &e.kind {
            ExprKind::Call { callee: Callee::Fn(g), args } => {
                let f = self.m.fn_(*g);
                let b = f.body.as_ref().filter(|b| b.stmts.is_empty())?;
                (b.value.as_deref()?.clone(), Some((f, args)))
            }
            _ => (e.clone(), None),
        };
        let root = read.place_root()?;
        let actual = |l| call.and_then(|(f, args)| Some(&args[f.params.iter().position(|p| p.local == l)?].expr));
        let mut old = root;
        if call.is_some() {
            let ExprKind::Local(l) = actual(root)?.kind else { return None };
            old = l;
        }
        let w = self.writers[old.0 as usize].as_ref().filter(|w| call.is_none() || w.calls)?;
        let ready = |e: &Expr| match e.kind {
            ExprKind::Lit(_) | ExprKind::Const(_) => true,
            ExprKind::Local(i) => self.ready[i.0 as usize].is_some_and(|(k, ..)| k <= w.at),
            _ => false,
        };
        if let Some((f, args)) = call {
            for (p, a) in f.params.iter().zip(args) {
                if a.mode != Mode::Borrow || p.local != root && !(self.m.tys.is_scalar(a.expr.ty) && ready(&a.expr)) {
                    return None;
                }
            }
            put(&mut read, &actual, e.span);
        }
        let (mut checks, mut steps, mut site) = (vec![], vec![], false);
        let mut next = Some(&mut read);
        while let Some(x) = next.take() {
            next = match &mut x.kind {
                ExprKind::Field { base, index } => {
                    steps.push((0, (*index).into(), false));
                    Some(base)
                }
                ExprKind::Index { base: array, index, bounds } => {
                    let TyKind::Array(_, n) = *self.m.tys.kind(array.ty) else { return None };
                    if !ready(index) {
                        return None;
                    }
                    let unchecked = checks.len();
                    if self.env.runs() && self.env.proved(index, array.ty, Base::Expr(array)) {
                        *bounds = Bounds::Known;
                    } else if matches!(index.kind, ExprKind::Const(c) if self.m.const_value(c).is_none()) {
                        self.waits.set(true);
                        return None;
                    } else {
                        site |= call.is_some() || *bounds != Bounds::Known;
                        checks.push(cmp(CmpOp::Lt, (**index).clone(), u32_lit(index.span, n)));
                        let local = matches!(index.kind, ExprKind::Local(_));
                        *bounds = if local { Bounds::Known } else { Bounds::Checked };
                    }
                    steps.push(step(index, checks.len() > unchecked)?);
                    Some(array)
                }
                _ => None,
            };
        }
        let guard = balanced(LogicOp::And, checks, e.span);
        if guard.is_some() && (e.ty == Types::CHAR || self.callee.is_some()) {
            return None; // A failed check reads 0, of no `Char`; a callee's leaf has no check.
        }
        Some(match guard {
            Some(cond) if !site => (old, None, guarded(&self.m.tys, cond, read), steps),
            guard => (old, guard, read, steps),
        })
    }
}

/// A step of a leaf below its old local: a field (0), or an index by its kind and number and
/// whether under its check. Reads of the same steps share one temporary.
type Step = (u8, i128, bool);

fn step(index: &Expr, checked: bool) -> Option<Step> {
    match index.kind {
        ExprKind::Lit(Lit::Int(v)) => Some((1, v, checked)),
        ExprKind::Const(c) => Some((2, c.0.into(), checked)),
        ExprKind::Local(l) => Some((3, l.0.into(), checked)),
        _ => None,
    }
}

impl Writer<'_> {
    fn commit(self, m: &Module, old: LocalId, bind: &mut dyn FnMut(Expr) -> LocalId) {
        let copy = (!self.other.is_empty()).then(|| bind(self.value));
        if let Some(copy) = copy {
            self.other.into_iter().for_each(|l| *l = copy);
        }
        // One temporary for the reads of a leaf, so that a check of one holds at the others.
        let mut shared = std::collections::HashMap::new();
        let mut share = |key, value| *shared.entry(key).or_insert_with(|| bind(value));
        for (e, guard, mut before, key) in self.leaves {
            // A split reads a leaf under its check in the copy, the others before the write.
            if let (Some(copy), Some(_)) = (copy, &guard) {
                rename(e, old, copy);
                continue;
            }
            if let Some(cond) = &guard {
                before = guarded(&m.tys, cond.clone(), before);
            }
            let saved = Expr::new(e.ty, e.span, ExprKind::Local(share(key, before)));
            *e = if let Some(cond) = guard {
                // Only a failing check reaches the original site, independent of the contents.
                rename(e, old, self.new);
                choose(cond, saved, e.clone())
            } else {
                saved
            };
        }
    }
}

/// The place `e` of a reading function, of the arguments of its call (`arg`), at `span`.
fn put<'e>(e: &mut Expr, arg: &dyn Fn(LocalId) -> Option<&'e Expr>, span: Span) {
    e.span = span;
    if let ExprKind::Local(l) = e.kind
        && let Some(a) = arg(l)
    {
        *e = a.clone();
    }
    match &mut e.kind {
        ExprKind::Field { base, .. } => put(base, arg, span),
        ExprKind::Index { base, index, .. } => {
            put(base, arg, span);
            put(index, arg, span);
        }
        _ => {}
    }
}

fn rename(e: &mut Expr, old: LocalId, new: LocalId) {
    match &mut e.kind {
        ExprKind::Local(l) if *l == old => *l = new,
        ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => rename(base, old, new),
        ExprKind::Call { args, .. } => args.iter_mut().for_each(|a| rename(&mut a.expr, old, new)),
        _ => {}
    }
}

/// `read` where `cond` holds, else 0.
fn guarded(tys: &Types, cond: Expr, read: Expr) -> Expr {
    let zero = if read.ty == Types::BOOL {
        bool_lit(read.span, false)
    } else {
        float_lit(read.ty, 0.0, read.span, tys).unwrap_or_else(|_| unreachable!())
    };
    choose(cond, read, zero)
}

fn choose(cond: Expr, yes: Expr, no: Expr) -> Expr {
    let value = |x| Block { stmts: vec![], value: Some(Box::new(x)) };
    Expr::new(yes.ty, yes.span, ExprKind::IfExpr { cond: Box::new(cond), then: value(yes), else_: value(no) })
}
