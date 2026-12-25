//! What a call writes through its `inout` arguments (R-538): by function and
//! parameter, the places its body may write through an `inout` parameter,
//! as steps from it ([`Places`]), made once before the normalization
//! ([`module`]) and kept in the module. The normalization and V-21 read the
//! one table by [`Writes::call`] (D-15); the verifier checks that each body
//! keeps to it (V-29, [`check`]). What a part of a body writes that is seen
//! out of it ([`Seen`], [`Known`]) is the one record of the verifier of the
//! normal form and of the normalization (W8-03).

use crate::alias::{self, Table};
use crate::ir::{CTy, Callee, Expr, ExprKind, FnDef, FnId, LocalId, Mode, Module};
use crate::paths::{Path, Step};
use crate::walk::{
    Child, Eval, Part, Role, block_children, expr_children, expr_written, place_children, stmt_children, stmt_written,
    walk_block,
};

/// The places a parameter may be written at, each the steps from it with
/// all below it: `[[]]` the whole, none when it is not written.
pub type Places = Vec<Vec<Step>>;

/// By function, by parameter, what [`module`] found. A parameter of none
/// (of a function not yet done, or of a Core made without the table) is
/// written whole.
#[derive(Debug, Clone, Default)]
pub struct Writes(pub(crate) Vec<Vec<Places>>);

/// More places of a parameter than this are counted its whole.
const MOST: usize = 8;

static WHOLE: [Vec<Step>; 1] = [Vec::new()];

impl Writes {
    /// What parameter `i` of `g` may be written at.
    pub fn of(&self, g: FnId, i: usize) -> &[Vec<Step>] {
        self.0.get(g.0 as usize).and_then(|ps| ps.get(i)).map_or(&WHOLE, |p| p)
    }

    /// The places each `inout` argument of call `e` writes, given to `f`
    /// with the place written through, by the aliases (and views) of `t`: of
    /// an argument that is itself a place, of a function, those its table
    /// gives below that place; else each place it writes, whole (a
    /// primitive, a span, a slice, a literal of places). Whether each was of
    /// the forms that write places and given: else the table takes all.
    pub fn call<'a>(&self, e: &'a Expr, t: &'a Table, f: &mut dyn FnMut(&'a Expr, Path)) -> bool {
        let (g, args) = match &e.kind {
            ExprKind::Call { callee, args } => (callee.fn_id(), args),
            ExprKind::Prim { args, .. } => (None, args),
            _ => return true,
        };
        let mut all = true;
        for (i, a) in args.iter().enumerate().filter(|(_, a)| a.mode == Mode::Inout) {
            let writes = alias::written(t, &a.expr, &mut |p| {
                let Some(paths) = Path::of_expr(t, p) else { return all = false };
                let below = g.filter(|_| std::ptr::eq(p, &a.expr)).map_or(&WHOLE[..], |g| self.of(g, i));
                for (path, s) in paths.iter().flat_map(|path| below.iter().map(move |s| (path, s))) {
                    let mut at = path.clone();
                    at.steps.extend(s);
                    f(p, at);
                }
            });
            all &= writes;
        }
        all
    }
}

/// The table of `m`: each function after those it calls with an `inout`
/// argument, so that a callee not yet done is one being done (a call back,
/// of a cycle) and is read whole; no fixed point is sought. A function of no
/// body, a parameter written through a local of no known place, or written
/// at more than [`MOST`] places, is written whole. A function of no `inout`
/// parameter is not walked.
pub fn module(m: &Module) -> Writes {
    let mut w = Writes(vec![Vec::new(); m.fns.len()]);
    let views = |t| m.facts(t).views;
    for g in order(m) {
        let f = &m.fns[g];
        let (mut ps, mut by) = (vec![WHOLE.to_vec(); f.params.len()], vec![Places::new(); f.params.len()]);
        if inout(f) && found(&w, f, &alias::table(f, &m.tys), &views, &mut |k, s| put(&mut by[k], s)) {
            let kept = |(k, _): &(usize, Places)| f.params[*k].mode == Mode::Inout;
            by.into_iter().enumerate().filter(kept).for_each(|(k, p)| ps[k] = p);
        }
        w.0[g] = ps;
    }
    w
}

/// V-29: of function `g` of `m` with a table, each place its body writes
/// through an `inout` parameter ([`found`], by the tables of its callees and
/// the aliases and views of `t`) is below one of the table of that
/// parameter, each compared as it is found (not folded, as [`put`] does: the
/// order of the writes may change); a body that writes through a local of no
/// known place has its every `inout` parameter whole.
pub(crate) fn check(m: &Module, g: FnId, t: &Table) -> Result<(), String> {
    let f = m.fn_(g);
    if m.writes.0.get(g.0 as usize).is_none_or(|ps| ps.is_empty()) || !inout(f) {
        return Ok(());
    }
    let mut out = None;
    let known = found(&m.writes, f, t, &|t| m.facts(t).views, &mut |k, s| {
        if out.is_none() && !covers(m.writes.of(g, k), &s) {
            out = Some((k, s));
        }
    });
    if !known {
        let msg = "not whole, of a body that writes through a local of no known place";
        let inout = |k: &usize| f.params[*k].mode == Mode::Inout;
        let part = (0..f.params.len()).filter(inout).find(|&k| !covers(m.writes.of(g, k), &[]));
        return part.map_or(Ok(()), |k| Err(format!("the parameter {k} {msg}")));
    }
    let Some((k, s)) = out else { return Ok(()) };
    Err(format!("the parameter {k} written at {s:?}, out of its table {:?}", m.writes.of(g, k)))
}

/// The places the body of `f` writes through its `inout` parameters, each
/// given to `to` with the parameter, by the table `w` of its callees and the
/// aliases of `t`; false when it has no body or writes through a local of
/// `views` (a type that holds a view) or an alias `t` does not name, of no
/// known place, or has an `inout` argument whose places are not all known
/// ([`Writes::call`]).
fn found(w: &Writes, f: &FnDef, t: &Table, views: &dyn Fn(CTy) -> bool, to: &mut dyn FnMut(usize, Vec<Step>)) -> bool {
    let Some(body) = f.body.as_ref() else { return false };
    let mut lost = false;
    let mut add = |p: Option<Path>| {
        let Some(p) = p.filter(|p| !unknown(f, p.root, views)) else { return lost = true };
        if let Some(k) = f.params.iter().position(|q| q.local == p.root && q.mode == Mode::Inout) {
            to(k, p.steps)
        }
    };
    each(w, t, Child::Block(body, crate::walk::Scope::Opens, Eval::Always), &mut add);
    !lost
}

/// Whether a path whose root is `root` is of no known place in `f`: the
/// root is no `inout` parameter, and is an alias the table does not name
/// or a local of `views` (a type that holds a view), whose places only its
/// value knows (V-29, V-30).
pub(crate) fn unknown(f: &FnDef, root: LocalId, views: &dyn Fn(CTy) -> bool) -> bool {
    let inout = f.params.iter().any(|q| q.local == root && q.mode == Mode::Inout);
    !inout && !value(f, root, views)
}

/// Whether `root` is a local of `f` of a value (`LocalKind::holds_value`) of a
/// type that holds no view: its places are its own.
fn value(f: &FnDef, root: LocalId, views: &dyn Fn(CTy) -> bool) -> bool {
    f.locals.get(root.0 as usize).is_some_and(|l| l.kind.holds_value() && !views(l.ty))
}

/// Of each local of a function, whether a path whose root it is is of a
/// known place ([`Known::path`]), made once by function (the walk of the
/// normalization and the verifier read it, D-15); of none, of a constant,
/// all are.
#[derive(Debug, Default)]
pub(crate) struct Known(Option<Vec<bool>>);

impl Known {
    /// Of `f` of `m`: a local of a value of no view ([`unknown`]) and a
    /// parameter, of which what one views no other parameter does. The local
    /// of a parameter is in the table: the lowering makes it so, and the
    /// verifier checks it first (V-20, `verify::ids`).
    pub(crate) fn of(f: Option<&FnDef>, m: &Module) -> Known {
        Known(f.map(|f| {
            let views = |t| m.facts(t).views;
            let mut known: Vec<_> = (0..f.locals.len()).map(|l| value(f, LocalId(l as u32), &views)).collect();
            f.params.iter().for_each(|q| known[q.local.0 as usize] = true);
            known
        }))
    }

    /// `p`, or `None` when it is of no known place.
    pub(crate) fn path(&self, p: Path) -> Option<Path> {
        self.0.as_ref().is_none_or(|k| k.get(p.root.0 as usize) == Some(&true)).then_some(p)
    }
}

/// The places written in the parts of a body walked (W8-03, `Form::Normal`):
/// while one is ([`Seen::begin`] to [`Seen::end`]), each place written
/// (`None` of one not known, [`Known`]) and each local a `Let` or an `Alias`
/// declares first, of each the place in `decls` after its last, or 0.
#[derive(Debug, Default)]
pub struct Seen {
    log: Vec<Option<Path>>,
    decls: Vec<LocalId>,
    at: Vec<u32>,
    users: u32,
}

/// Where a part began in a [`Seen`]: the places written and the locals declared before it.
#[derive(Debug, Clone, Copy, Default)]
pub struct SeenMark {
    pub writes: usize,
    decls: usize,
}

impl Seen {
    /// Of a function of `locals` locals.
    pub fn new(locals: usize) -> Seen {
        Seen { at: vec![0; locals], ..Seen::default() }
    }

    /// A part begins: what is written and declared is kept until the last ends.
    pub fn begin(&mut self) -> SeenMark {
        self.users += 1;
        self.mark()
    }

    /// Where the walk is: what is written and declared after it is since it.
    pub fn mark(&self) -> SeenMark {
        SeenMark { writes: self.log.len(), decls: self.decls.len() }
    }

    pub fn end(&mut self) {
        self.users -= 1;
        if self.users == 0 {
            self.log.clear();
            self.decls.drain(..).for_each(|l| self.at[l.0 as usize] = 0);
        }
    }

    /// Whether a part is walked, so that what is written and declared is kept.
    pub fn kept(&self) -> bool {
        self.users > 0
    }

    pub fn write(&mut self, p: Option<Path>) {
        self.log.push(p);
    }

    /// `l` is declared, the first time.
    pub fn declare(&mut self, l: LocalId) {
        self.decls.push(l);
        self.at[l.0 as usize] = self.decls.len() as u32;
    }

    /// The end of the places written so far, for [`Seen::writes`].
    pub fn written(&self) -> usize {
        self.log.len()
    }

    /// The places written since `m`, before `end`.
    pub fn writes(&self, m: SeenMark, end: usize) -> &[Option<Path>] {
        &self.log[m.writes..end]
    }

    /// Whether a place written since `m`, before `end`, is seen out of the
    /// part: one not known, or not of a local it declares.
    pub fn outside(&self, m: SeenMark, end: usize) -> bool {
        self.seen_out(m, end).next().is_some()
    }

    /// The places written since `m`, before `end`, seen out of the part ([`Seen::outside`]).
    pub fn seen_out(&self, m: SeenMark, end: usize) -> impl Iterator<Item = &Option<Path>> {
        self.writes(m, end).iter().filter(move |w| w.as_ref().is_none_or(|w| !self.since(m, w.root)))
    }

    /// Whether `l` is declared since `m`.
    pub fn since(&self, m: SeenMark, l: LocalId) -> bool {
        self.at.get(l.0 as usize).is_some_and(|&at| at as usize > m.decls)
    }
}

/// The places child `c` writes, each once to `f`: of a statement
/// ([`stmt_written`]) and of an expression ([`expr_written`]), and the
/// `inout` arguments of a call ([`Writes::call`]), `None` for those not all
/// known.
pub(crate) fn each(w: &Writes, t: &Table, c: Child<'_>, f: &mut dyn FnMut(Option<Path>)) {
    match c {
        Child::Expr(x, ..) => {
            if let Some(p) = expr_written(x) {
                Path::of_place(t, p).into_iter().for_each(|p| f(Some(p)));
            }
            if !w.call(x, t, &mut |_, p| f(Some(p))) {
                f(None);
            }
            expr_children(x, &mut |c| each(w, t, c, f));
        }
        Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => {
                if let Some(p) = stmt_written(s) {
                    Path::of_place(t, p).into_iter().for_each(|p| f(Some(p)));
                }
                stmt_children(s, &mut |c| each(w, t, c, f));
            }
            Part::Value(v, _) => each(w, t, Child::Expr(v, Eval::Always, Role::Read), f),
        }),
        Child::Place(p, role) => place_children(p, role, &mut |c| each(w, t, c, f)),
    }
}

/// The functions of `m`, each after those it calls with an `inout` argument
/// but those it is called back by (of one with an `inout` parameter, which
/// alone has a table): a depth first walk of that graph, on its own stack.
fn order(m: &Module) -> Vec<usize> {
    let callees = |f: &FnDef| {
        let mut out = Vec::new();
        if let Some(b) = f.body.as_ref().filter(|_| inout(f)) {
            walk_block(b, &mut |e| {
                // A value called has no table: the order is not of it.
                if let ExprKind::Call { callee: Callee::Fn(g), args } = &e.kind
                    && args.iter().any(|a| a.mode == Mode::Inout)
                {
                    out.push(g.0 as usize);
                }
            });
        }
        out
    };
    order_by(m, callees)
}

/// The functions of `m`, each after those `callees` gives but those it is
/// called back by: a depth first walk of that graph, on its own stack.
pub(crate) fn order_by(m: &Module, callees: impl Fn(&FnDef) -> Vec<usize>) -> Vec<usize> {
    let (mut seen, mut out) = (vec![false; m.fns.len()], Vec::with_capacity(m.fns.len()));
    for r in 0..m.fns.len() {
        if std::mem::replace(&mut seen[r], true) {
            continue;
        }
        let mut stack = vec![(r, callees(&m.fns[r]))];
        while let Some((f, next)) = stack.last_mut().map(|(f, gs)| (*f, gs.pop())) {
            match next {
                Some(g) if g < seen.len() && !std::mem::replace(&mut seen[g], true) => {
                    stack.push((g, callees(&m.fns[g])));
                }
                Some(_) => {}
                None => {
                    out.push(f);
                    stack.pop();
                }
            }
        }
    }
    out
}

/// Whether `f` has an `inout` parameter: else it has no table to make or check.
fn inout(f: &FnDef) -> bool {
    f.params.iter().any(|q| q.mode == Mode::Inout)
}

/// Whether a place of `places` holds that of `steps`.
fn covers(places: &[Vec<Step>], steps: &[Step]) -> bool {
    places.iter().any(|p| steps.starts_with(p))
}

/// `steps` among `places`, those it holds dropped; more than [`MOST`] are
/// the whole, at once, so that each is put in a time bound by it.
fn put(places: &mut Places, steps: Vec<Step>) {
    if !covers(places, &steps) {
        places.retain(|p| !p.starts_with(&steps));
        places.push(steps);
        if places.len() > MOST {
            *places = WHOLE.to_vec();
        }
    }
}
