//! Read the old value before a reusable call (R-656, R-667). Keep a
//! failing read at its original site, including the call itself (§18.1).
use super::{build::*, homes, save_fields};
use crate::bounds::{self, Base, Env};
use crate::ir::*;
use crate::walk::{self, ChildMut, PartMut, Role};
use onsa_diag::Span;

/// Decide each function once over the passes of the storage, when its windows no
/// longer wait for evaluation: a constant on the path may be a panic that closes
/// them (`constants::resolve`), and a saved read may wait for its constant index.
pub(super) fn module(m: &mut Module, tables: &mut Option<bounds::Tables>) {
    for i in 0..m.fns.len() {
        let Some(body) = &m.fns[i].body.as_ref().filter(|_| !m.old_reads.contains(&FnId(i as u32))) else { continue };
        if !body.stmts.iter().any(|s| matches!(&s.kind, StmtKind::Let(_, e) if homes::old_local(m, e).is_some())) {
            continue;
        }
        // The windows as they are: a call that already reuses its argument (`Home.save`) stays.
        let mut waits = false;
        walk::walk_block(body, &mut |e| waits |= matches!(e.kind, ExprKind::ConstOnPath(_)));
        let was = windows(m, m.fns[i].clone(), &mut waits);
        if waits {
            continue;
        }
        m.old_reads.insert(FnId(i as u32));
        let stmts = &was.body.as_ref().unwrap().stmts;
        let (mut skip, mut first) = (vec![false; stmts.len()], vec![]);
        // Keep a writer only if it saves a copy; drop the others and try the next writer of
        // each old value, a few rounds; at last drop every writer of the old values whose
        // first writer saved nothing.
        for round in 0..4 {
            let (f, done, waits) = rewrite(m, i, &was, &skip, tables);
            if waits {
                m.old_reads.remove(&FnId(i as u32));
                break;
            }
            let f = windows(m, f, &mut false);
            let mut kept = true;
            for (at, old, saves, split) in done {
                // A split copies once itself.
                if saves.iter().filter(|(p, v)| f.same_storage(p, v)).count() <= usize::from(split) {
                    skip[at] = true;
                    kept = false;
                    first.extend((round == 0).then_some(old));
                }
            }
            if kept {
                m.fns[i] = f;
                break;
            }
            if round == 2 {
                let of_first = |s: &Stmt| match &s.kind {
                    StmtKind::Let(_, e) => homes::old_local(m, e).is_some_and(|a| first.contains(&a)),
                    _ => false,
                };
                skip = stmts.iter().map(of_first).collect();
            }
        }
    }
}

fn windows(m: &Module, mut f: FnDef, pending: &mut bool) -> FnDef {
    f.hoisted = super::storage::hoisted(m, &f);
    f.homes = homes::collect(m, &f, pending);
    f
}

/// A writer rewritten: its statement, its old local, the copies it may save (a place and the
/// value put there) and whether it splits.
type Done = (usize, LocalId, Vec<(Place, Expr)>, bool);

/// `was` with its writers rewritten, but those in `skip` (by statement) and those already in
/// place; for each writer rewritten, its `Done`; and whether an index waits for its constant.
fn rewrite(
    m: &Module,
    i: usize,
    was: &FnDef,
    skip: &[bool],
    tables: &mut Option<bounds::Tables>,
) -> (FnDef, Vec<Done>, bool) {
    let mut f = was.clone();
    let parts = Parts { tys: &m.tys, types: &m.types };
    let t = tables.get_or_insert_with(|| bounds::tables(m));
    let env = Env::new(parts, t, Some((FnId(i as u32), was)), None);
    let fixed = bounds::fixed(was.body.as_ref().unwrap(), &f.locals).0;
    let mut ready = vec![None; fixed.len()];
    for p in &f.params {
        if p.mode == Mode::Borrow && fixed[p.local.0 as usize] {
            ready[p.local.0 as usize] = Some((0, f.span));
        }
    }
    let result = f.result_local();
    let body = f.body.as_mut().unwrap();
    let mut lets = vec![vec![]; body.stmts.len()];
    let writers = (0..fixed.len()).map(|_| None).collect();
    let mut inits = vec![None; fixed.len()];
    let mut scan = Scan { m, env, ready, writers, waits: Default::default() };
    for (k, s) in body.stmts.iter_mut().enumerate() {
        scan.env.define(s);
        let mut writer = None;
        if let StmtKind::Let(new, e) = &s.kind {
            if let Some(old) = homes::old_local(m, e).filter(|_| !skip[k])
                && let Some((_, span)) = scan.ready[old.0 as usize]
                && result != Some(old)
                && fixed[new.0 as usize]
            {
                let value = Expr::new(e.ty, span, ExprKind::Local(old));
                let mut calls = true;
                crate::owns::tails(e, &mut |t| calls &= matches!(t.kind, ExprKind::Call { .. }));
                writer = Some((old, Writer { at: k, new: *new, value, calls, leaves: vec![], other: vec![] }));
            }
            if fixed[new.0 as usize] && f.locals[new.0 as usize].kind == LocalKind::Value {
                scan.ready[new.0 as usize] = Some((k + 1, e.span));
                if m.tys.is_aggregate(e.ty) && e.read_place().is_some() {
                    inits[new.0 as usize] = Some(e.clone());
                }
            }
        }
        scan.stmt(s);
        if let Some((old, w)) = writer {
            scan.writers[old.0 as usize].get_or_insert(w);
        }
    }
    if let Some(v) = &mut body.value {
        scan.expr(v, Role::Dest, true);
    }
    let mut done = vec![];
    let waits = scan.waits.get();
    for (id, w) in (0..).zip(scan.writers) {
        let Some(w) = w else { continue };
        // The copies the rewrite may save: of the call, and of the old value's own `let`.
        let own = inits[id as usize].take().map(|v| (Place::Local(LocalId(id)), v));
        let saves: Vec<_> = [(Place::Local(w.new), w.value.clone())]
            .into_iter()
            .chain(own)
            .filter(|(p, v)| !was.same_storage(p, v))
            .collect();
        if saves.is_empty() {
            continue;
        }
        done.push((w.at, LocalId(id), saves, !w.other.is_empty()));
        let before = &mut lets[w.at];
        w.commit(m, LocalId(id), &mut |value| {
            let id = LocalId(f.locals.len() as u32);
            f.locals.push(Local::value("__t", value.ty));
            before.push(stmt(value.span, StmtKind::Let(id, value)));
            id
        });
    }
    for (mut before, s) in lets.into_iter().zip(std::mem::take(&mut body.stmts)) {
        body.stmts.append(&mut before);
        body.stmts.push(s);
    }
    (f, done, waits)
}

struct Scan<'m, 'a> {
    m: &'m Module,
    env: Env<'m>,
    ready: Vec<Option<(usize, Span)>>,
    writers: Vec<Option<Writer<'a>>>,
    waits: std::cell::Cell<bool>,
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
    fn stmt(&mut self, s: &'a mut Stmt) {
        if let Stmt { kind: StmtKind::Let(_, e), .. } = s {
            self.expr(e, Role::Dest, true);
        } else {
            walk::stmt_children_mut(s, &mut |c| self.child(c));
        }
    }

    fn child(&mut self, c: ChildMut<'a>) {
        match c {
            ChildMut::Expr(e, _, role) => self.expr(e, role, false),
            ChildMut::Place(Place::Local(l), _) => self.other(l),
            ChildMut::Place(p, r) => walk::place_children_mut(p, r, &mut |c| self.child(c)),
            ChildMut::Block(b, ..) => walk::block_children_mut(b, Role::Read, &mut |p| match p {
                PartMut::Stmt(s) => self.stmt(s),
                PartMut::Value(v, r) => self.expr(v, r, true),
            }),
        }
    }

    fn other(&mut self, l: &'a mut LocalId) {
        if let Some(w) = &mut self.writers[l.0 as usize] {
            w.other.push(l);
        }
    }

    fn expr(&mut self, e: &'a mut Expr, role: Role, statement: bool) {
        if save_fields::scalar(&self.m.tys, e, role)
            && e.ty != Types::CHAR
            && let Some((old, checks, read, key)) = self.leaf(e)
            && (statement || checks.is_empty())
        {
            let guard = balanced(LogicOp::And, checks, e.span);
            self.writers[old.0 as usize].as_mut().unwrap().leaves.push((e, guard, read, key));
        } else if let Expr { kind: ExprKind::Local(l), .. } = e {
            self.other(l);
        } else {
            walk::expr_children_mut(e, &mut |c| self.child(c));
        }
    }

    /// Of a leaf: its old local, the checks of its indices, the read, a place of the caller (§12.5),
    /// each index `Known` where proved, else under its check where a local, as a later pass of the
    /// bounds would mark it (a constant one not proved before evaluation waits for it), its steps.
    fn leaf(&self, e: &Expr) -> Option<(LocalId, Vec<Expr>, Expr, Vec<Step>)> {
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
            ExprKind::Local(i) => self.ready[i.0 as usize].is_some_and(|(k, _)| k <= w.at),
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
        let (mut checks, mut steps) = (vec![], vec![]);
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
                    if self.env.proved(index, array.ty, Base::Expr(array)) {
                        *bounds = Bounds::Known;
                    } else if matches!(index.kind, ExprKind::Const(c) if self.m.const_value(c).is_none()) {
                        self.waits.set(true);
                        return None;
                    } else if call.is_none() && *bounds == Bounds::Known {
                        // Known only under a later condition.
                        return None;
                    } else {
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
        Some((old, checks, read, steps))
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
                let zero = if e.ty == Types::BOOL {
                    bool_lit(e.span, false)
                } else {
                    float_lit(e.ty, 0.0, e.span, &m.tys).unwrap_or_else(|_| unreachable!())
                };
                before = choose(cond.clone(), before, zero);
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

fn choose(cond: Expr, yes: Expr, no: Expr) -> Expr {
    let value = |x| Block { stmts: vec![], value: Some(Box::new(x)) };
    Expr::new(yes.ty, yes.span, ExprKind::IfExpr { cond: Box::new(cond), then: value(yes), else_: value(no) })
}
