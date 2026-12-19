//! Storage beyond §12.7. Index the accesses once, keeping each sibling
//! statement (including its nested blocks) contiguous. A writing home must
//! close in that block. A read lasts through the sibling of its last use.
use crate::{
    alias::{self, Wrote},
    ir::*,
    paths::{self, Path},
    walk::{self, Child, Eval, Of, Part, Role},
};
use std::collections::HashMap;

type BlockId = *const Block;

#[derive(Clone, Copy)]
struct Point {
    block: BlockId,
    start: usize,
    end: usize,
}

enum Access {
    Use(Option<Path>, bool),
    Jump,
    End(BlockId, Option<Path>),
}

#[derive(Default)]
struct LocalInfo {
    def: Option<Point>,
    last: usize,
    previous: Option<usize>,
    fixed: bool,
    written: bool,
    home: Option<Home>,
    // The writer's closing statement, inherited through read-only copies.
    close: Option<Point>,
}

struct Scan<'a> {
    m: &'a Module,
    f: &'a FnDef,
    aliases: alias::Table,
    locals: Vec<LocalInfo>,
    log: Vec<Access>,
    panicked: Option<usize>,
    unknown: Option<usize>,
    panic: HashMap<BlockId, usize>,
    targets: HashMap<*const Expr, Place>,
    backs: Vec<(LocalId, Place, Point, bool)>,
    reads: Vec<(LocalId, Place)>,
    budget: usize,
}

pub(super) fn collect(m: &Module, f: &FnDef) -> Vec<Home> {
    let Some(body) = &f.body else { return vec![] };
    if !f.locals.iter().any(|l| m.tys.is_aggregate(l.ty) && m.facts(l.ty).copy) {
        return vec![];
    }
    let mut s = Scan {
        m,
        f,
        aliases: alias::with_views(f, &m.tys, &|t| m.facts(t).views),
        locals: f.locals.iter().map(|_| LocalInfo::default()).collect(),
        log: vec![],
        panicked: None,
        unknown: None,
        panic: HashMap::new(),
        targets: HashMap::new(),
        backs: vec![],
        reads: vec![],
        budget: 0,
    };
    for l in f.hoisted.iter().copied().chain(f.result_local()) {
        s.locals[l.0 as usize].fixed = true;
    }
    if let (Some(l), Some(v)) = (f.result_local(), &body.value) {
        s.target(Place::Local(l), v);
    }
    s.block(body);
    // Bound the total work even for a long row of overlapping windows.
    // Once spent, leave the remaining copies in place.
    s.budget = 32 * s.log.len();
    for (l, p, back, chain) in std::mem::take(&mut s.backs).into_iter().rev() {
        // An ordinary copy Let can pass on a later window. The copied
        // name must stay read-only until then.
        if chain {
            let next = &s.locals[p.root().0 as usize];
            if next.written {
                continue;
            }
            if let Some(h) = &next.home {
                s.try_home(l, h.at.clone(), Some(back));
            }
        } else {
            s.try_home(l, p, Some(back));
        }
    }
    for (l, p) in std::mem::take(&mut s.reads) {
        s.try_home(l, p, None);
    }
    s.locals.into_iter().filter_map(|x| x.home).collect()
}

fn fields_only(p: &Place) -> bool {
    match p {
        Place::Local(_) => true,
        Place::Field(b, _) => fields_only(b),
        _ => false,
    }
}

impl Scan<'_> {
    fn resolve(&self, p: &mut Place) -> bool {
        FnDef::resolve_home(p, &|l, part| {
            let h = self.locals[l.0 as usize].home.as_ref()?;
            (part == h.part).then_some(&h.at)
        })
    }

    fn try_home(&mut self, l: LocalId, mut at: Place, back: Option<Point>) {
        let i = l.0 as usize;
        let x = &self.locals[i];
        let Some(def) = x.def else { return };
        let local = &self.f.locals[i];
        if x.fixed
            || x.home.is_some()
            || local.kind != LocalKind::Value
            || !fields_only(&at)
            || !self.m.tys.is_aggregate(local.ty)
            || !self.m.facts(local.ty).copy
            || self.m.facts(local.ty).views
            || self.panic.get(&def.block).is_some_and(|&k| k >= def.start)
        {
            return;
        }
        let close = back.or(self.locals[at.root().0 as usize].close);
        let through = self.resolve(&mut at);
        let root = at.root();
        let r = root.0 as usize;
        let base = &self.f.locals[r];
        // A local visible at the copy is visible at this Let if defined
        // earlier (the Let and copy are siblings). Exclude parameters.
        if root == l
            || base.kind != LocalKind::Value
            || self.m.facts(base.ty).views
            || match self.locals[r].def {
                // A result Let can close this window or the chain it feeds.
                Some(p) => {
                    p.end > def.start
                        && !(Some(root) == self.f.result_local()
                            && p.block == def.block
                            && back.is_some_and(|b| b.end <= p.end))
                }
                None => Some(root) != self.f.result_local(),
            }
        {
            return;
        }
        let Some(dest) = Path::one(Path::of_place(&self.aliases, &at)) else { return };
        let (start, end) = if let Some(p) = back {
            if through || p.block != def.block || p.start < def.end || x.last >= p.end || self.unknown.is_some_and(|k| k >= p.end)
                // Another element of the closing literal reads this local.
                || x.previous.is_some_and(|k| k >= p.start)
            {
                return;
            }
            (def.start, p.start)
        } else {
            if x.written || self.unknown.is_some_and(|k| k >= def.start) {
                return;
            }
            (def.end, self.log.len())
        };
        for k in start..end {
            if self.budget == 0 {
                return;
            }
            self.budget -= 1;
            match &self.log[k] {
                Access::End(_, Some(q)) if !paths::disjoint(&dest, q) => return,
                Access::End(b, _) if back.is_none() && *b == def.block && k >= x.last => break,
                // A read through the writer (even of a subfield) would read
                // the destination in another element of the closing literal.
                Access::Use(Some(p), false)
                    if back.is_none() && p.root == l && close.is_some_and(|c| c.start <= k && k < c.end) =>
                {
                    return;
                }
                Access::Jump if back.is_some() => return,
                Access::Use(p, write) if back.is_some() || *write => {
                    let Some(p) = p else { return };
                    if p.root == l {
                        continue;
                    }
                    let mut q = Place::Local(p.root);
                    if self.resolve(&mut q) {
                        let Some(mut path) = Path::one(Path::of_place(&self.aliases, &q)) else { return };
                        path.steps.extend(&p.steps);
                        if !paths::disjoint(&dest, &path) {
                            return;
                        }
                    } else if !paths::disjoint(&dest, p) {
                        return;
                    }
                }
                _ => {}
            }
        }
        self.locals[r].fixed = true;
        self.locals[i].close = close;
        self.locals[i].home = Some(Home { local: l, part: None, at });
        if back.is_some() {
            // Later decisions must see this write at the Let.
            self.log[def.end - 1] = Access::End(def.block, Some(dest));
        }
    }

    fn target(&mut self, p: Place, v: &Expr) {
        if fields_only(&p) {
            crate::owns::tails(v, &mut |e| {
                self.targets.insert(e, p.clone());
            });
        }
    }

    fn back(&mut self, e: &Expr, point: Point, p: Place, result_let: bool) {
        if let Some(l) = super::result::whole(e) {
            self.backs.push((l, p, point, false));
        } else if result_let
            || matches!(self.f.ret_local, Some(ResultLocal {local,by: ResultBy::Unnamed}) if local == p.root())
        {
            let mut field = |i, x: &Expr| {
                if let Some(l) = super::result::whole(x) {
                    self.backs.push((l, Place::Field(Box::new(p.clone()), i), point, false));
                }
            };
            match &e.kind {
                ExprKind::Struct { fields, .. } => fields.iter().for_each(|(i, x)| field(*i, x)),
                ExprKind::Tuple(xs) => (0..).zip(xs).for_each(|(i, x)| field(i, x)),
                _ => {}
            }
        }
    }

    fn block(&mut self, b: &Block) {
        let mut panic = None;
        walk::block_children(b, Role::Read, &mut |part| {
            let start = self.log.len();
            let v = match part {
                Part::Stmt(s) => {
                    let v = match &s.kind {
                        StmtKind::Assign(p, v) => {
                            self.target(p.clone(), v);
                            Some(v)
                        }
                        StmtKind::Return(Some(v)) => {
                            if let Some(l) = self.f.result_local() {
                                self.target(Place::Local(l), v);
                            }
                            Some(v)
                        }
                        StmtKind::Leave(Some(v)) => Some(v),
                        _ => None,
                    };
                    walk::stmt_children(s, &mut |c| self.child(c, false));
                    if s.kind.way().is_some() {
                        self.log.push(Access::Jump);
                    }
                    if let StmtKind::Let(l, e) = &s.kind {
                        let x = &mut self.locals[l.0 as usize];
                        x.fixed |= x.def.is_some();
                        let point = Point { block: b, start, end: self.log.len() + 1 };
                        x.def = Some(point);
                        if Some(*l) == self.f.result_local() {
                            // Only a direct name or literal, never just one arm.
                            self.back(e, point, Place::Local(*l), true);
                        } else if let Some(src) = e.as_place() {
                            if let Place::Local(from) = src {
                                self.backs.push((from, Place::Local(*l), point, true));
                            }
                            self.reads.push((*l, src));
                        }
                    }
                    v
                }
                Part::Value(v, _) => {
                    self.child(Child::Expr(v, Eval::Always, Role::Dest), false);
                    Some(v)
                }
            };
            self.log.push(Access::End(b, None));
            if let Some(v) = v
                && let Some(p) = self.targets.remove(&std::ptr::from_ref(v))
            {
                self.back(v, Point { block: b, start, end: self.log.len() }, p, false);
            }
            if self.panicked.is_some_and(|k| k >= start) {
                panic = Some(start);
            }
        });
        if let Some(k) = panic {
            self.panic.insert(b, k);
        }
    }

    fn access(&mut self, p: Option<Path>, write: bool) {
        if let Some(p) = &p {
            let x = &mut self.locals[p.root.0 as usize];
            x.previous = Some(x.last);
            x.last = self.log.len();
            x.written |= write;
        } else {
            // An unknown view may be a later use of any copied local.
            self.unknown = Some(self.log.len());
        }
        self.log.push(Access::Use(p, write));
    }

    fn child(&mut self, c: Child<'_>, base: bool) {
        let t = &self.aliases;
        match c {
            Child::Block(b, ..) => self.block(b),
            Child::Place(p, role) => {
                if !base {
                    for path in Path::of_place(t, p) {
                        self.access(Some(path), !matches!(role, walk::PlaceRole::Alias | walk::PlaceRole::Dup));
                    }
                }
                walk::place_children(p, role, &mut |c| self.child(c, matches!(c, Child::Place(..))));
            }
            Child::Expr(e, ..) => {
                let mut uses = vec![];
                let link = paths::outermost(t, e, base, &self.m.tys, &|ty| self.m.facts(ty).views, &mut |p| {
                    uses.push((p, false))
                });
                // Even a call with a narrow write cannot take two overlapping
                // arguments by address (V-38). Keep its inout place whole.
                if !self.m.writes.call(e, t, &mut |_, p| uses.push((Some(p), true))) {
                    uses.push((None, true));
                }
                walk::expr_children(e, &mut |c| {
                    alias::wrote(t, Of::Expr(e), Some(&c), &mut |w| match w {
                        Wrote::Arg(x) => match Path::of_expr(t, x) {
                            Some(ps) => uses.extend(ps.into_iter().map(|p| (Some(p), true))),
                            None => uses.push((None, true)),
                        },
                        Wrote::Opaque => uses.push((None, true)),
                        _ => {}
                    })
                });
                for (p, write) in uses {
                    self.access(p, write);
                }
                if matches!(e.kind, ExprKind::Panic { .. }) {
                    self.panicked = Some(self.log.len());
                }
                let mut k = 0;
                walk::expr_children(e, &mut |c| {
                    self.child(c, link && paths::is_base(k, &c));
                    k += 1;
                });
            }
        }
    }
}
