//! Storage beyond §12.7. Index the accesses once, keeping each sibling
//! statement (including its nested blocks) contiguous. A writing home must
//! close in that block. A read lasts through the sibling of its last use.
use crate::{
    alias::{self, Wrote},
    ir::*,
    paths::{self, Path},
    walk::{self, Child, Eval, Of, Part, Role},
};
use onsa_diag::Span;
use std::collections::{HashMap, HashSet};

type BlockId = *const Block;

#[derive(Clone, Copy)]
struct Point {
    block: BlockId,
    start: usize,
    end: usize,
    exits: usize,
    // Of an assignment: its place is written first (`walk::stmt_children`).
    assign: bool,
}

enum Access {
    Use(Option<Path>, bool),
    // Of a `Leave`, the `Exits` around it, the last the one it leaves.
    Jump(Option<usize>),
    End(BlockId, Vec<(Path, Option<LocalId>)>),
}

struct Construction {
    to: Path,
    // A direct field copy can disappear if the proposed home puts it there.
    copy: Option<(Place, Place)>,
}

impl Construction {
    fn same_field(&self, home: &Home) -> bool {
        let Some((source, field)) = &self.copy else { return false };
        let mut p = source.clone();
        FnDef::resolve_home(&mut p, &|l, k| (l == home.local && k == home.part).then_some(&home.at))
            && p.same_path(field)
    }
}

#[derive(Default)]
struct LocalInfo {
    def: Option<Point>,
    param: Option<Mode>,
    looped: bool,
    whole: bool,
    built: bool,
    split: bool,
    fixed: bool,
    // Where it is first written: its entry of `log`.
    written: Option<usize>,
    // Copied back whole by a writer of a statement's value (`Scan::closes`).
    closed: bool,
    // The place its `Let` copies.
    copy: Option<Place>,
    slot: Slot,
    parts: Vec<Slot>,
}

#[derive(Default)]
struct Slot {
    // Whole locals copied into this field at tuple tails.
    copies: Vec<LocalId>,
    // The place passed to the reusable parameter of a call at the tails (`writer`).
    reuse: Option<Place>,
    last: usize,
    previous: Option<usize>,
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
    // Of each entry of `log`: the expression read or written, the value of the statement ended.
    spans: Vec<Span>,
    at: Span,
    unknown: Option<usize>,
    targets: HashMap<*const Expr, Place>,
    constructing: HashMap<LocalId, Vec<Construction>>,
    // With the span of the value the home would hold (`Module::copy_why`).
    backs: Vec<(LocalId, Option<u32>, Place, Point, bool, Span)>,
    reads: Vec<(LocalId, Option<u32>, Place, Span)>,
    budget: usize,
    exits: usize,
    // Of the statements whose value is the result's, where the first starts.
    first: Option<usize>,
    // Of those statements, the end of the first to end: where the result is first written.
    wrote: Option<usize>,
    // The parameter `reuse` and the result's local, one root to compare (`Scan::root`).
    reused: Option<(LocalId, LocalId)>,
    // Of the value tried, the homes refused and why (`Scan::refuse`).
    value: Span,
    refused: Vec<(Span, LocalId, CopyWhy)>,
}

/// The homes of `f`, and of the homes refused, the span of the value, the local and why.
pub(super) fn collect(m: &Module, f: &FnDef) -> (Vec<Home>, Vec<(Span, LocalId, CopyWhy)>) {
    let Some(body) = &f.body else { return (vec![], vec![]) };
    if !f.locals.iter().any(|l| m.tys.is_aggregate(l.ty) && m.facts(l.ty).copy) {
        return (vec![], vec![]);
    }
    let mut s = scan(m, f, body);
    s.reused = f.reuse.zip(f.result_local());
    finish(&mut s);
    let refused = std::mem::take(&mut s.refused);
    (homes(s).collect(), refused)
}

fn homes(s: Scan<'_>) -> impl Iterator<Item = Home> {
    s.locals.into_iter().flat_map(|x| x.slot.home.into_iter().chain(x.parts.into_iter().filter_map(|y| y.home)))
}

// V-40. Decide all callees before opening any caller's window. `b` if each tail of the
// value of the result fits a writer of it (`fit`), one at least reads it whole or passes it on,
// itself or by a Let that does (`let t = push(b, x); push(t, y)`); the log reads it as the text
// does; its read homes end, and no view nor unknown use reaches it, before the first write of the
// result; and taking it loses none of the homes of `f` (`u03`). Of `b` refused for a read of it
// after the result's Let or a read home that lasts past where the result starts, `b` and why.
pub(super) fn reuse(m: &Module, f: &FnDef, why: &mut Option<(LocalId, CopyWhy)>) -> Option<LocalId> {
    let body = f.body.as_ref()?;
    let r = f.ret_local?;
    let (tails, defined) = match r.by {
        // Only the Let in the body, so `b` dies in it.
        ResultBy::Let => {
            let e = body.stmts.iter().find_map(|s| match &s.kind {
                StmtKind::Let(l, e) if *l == r.local => Some(e),
                _ => None,
            })?;
            let mut tails = vec![];
            crate::owns::tails(e, &mut |t| tails.push(t));
            (tails, defined(m, e))
        }
        ResultBy::Unnamed => (super::result::returned(body, None).tails, HashSet::new()),
        ResultBy::Fields => return None,
    };
    let (b, whole) = f.params.iter().filter(|p| reusable(m, f, p)).find_map(|p| {
        let fits = tails.iter().map(|t| fit(m, &Place::Local(p.local), &defined, t)).collect::<Option<Vec<_>>>()?;
        tails.iter().zip(&fits).any(|(t, &w)| w || reuse_call(m, t).is_some()).then_some((p.local, fits))
    })?;
    let mut s = scan(m, f, body);
    // Of the statements whose value is the result's: where the first starts, where the result is first written.
    let (first, wrote) = match r.by {
        ResultBy::Let => {
            let (d, last) = (s.locals[r.local.0 as usize].def?, s.locals[b.0 as usize].slot.last);
            if last >= d.end {
                // Only of a write before the read (S-1538 8).
                *why = s.locals[r.local.0 as usize].written.filter(|&w| w < last).map(|w| (b, s.why(w, Some(last))));
                return None;
            }
            (d.start, d.end - 1)
        }
        _ => (s.first?, s.wrote?),
    };
    let fed = |t: &Expr| {
        let Some((Place::Local(t), _)) = reuse_call(m, t) else { return false };
        matches!(&s.locals[t.0 as usize].slot.reuse, Some(Place::Local(a)) if *a == b)
    };
    let mut text = 0;
    walk::walk_block(body, &mut |e| text += usize::from(matches!(e.kind, ExprKind::Local(l) if l == b)));
    if !tails.iter().zip(whole).any(|(t, w)| w || fed(t))
        || s.unknown.is_some_and(|k| k >= first)
        || s.logged(0, b) != text
    {
        return None;
    }
    // Read homes are chosen in declaration order and may pass the
    // same storage on through more than one copy.
    let mut shared = vec![false; f.locals.len()];
    shared[b.0 as usize] = true;
    for (l, part, src, _) in &s.reads {
        let i = l.0 as usize;
        if shared[src.root().0 as usize] && m.tys.is_aggregate(f.locals[i].ty) {
            let last = s.locals[i].info(*part)?.last;
            if last >= first {
                *why = (wrote < last).then(|| (b, s.why(wrote, Some(last))));
                return None;
            }
            shared[i] = true;
        }
    }
    // A place naming a view (e.g. an Alias of a span) can retain
    // the view's root in the log, unlike the reads of expressions.
    for entry in &s.log[first..] {
        if let Access::Use(Some(p), _) = entry
            && let Some(ps) = s.aliases.views(p.root)
            && ps.iter().any(|q| q.as_ref().is_none_or(|q| shared[q.root.0 as usize]))
        {
            return None;
        }
    }
    finish(&mut s);
    let mut taken = scan(m, f, body);
    taken.reused = Some((b, r.local));
    finish(&mut taken);
    let taken: HashSet<_> = homes(taken).map(|h| (h.local, h.part)).collect();
    homes(s).all(|h| taken.contains(&(h.local, h.part))).then_some(b)
}

fn scan<'a>(m: &'a Module, f: &'a FnDef, body: &Block) -> Scan<'a> {
    let mut s = Scan {
        m,
        f,
        aliases: alias::with_views(f, &m.tys, &|t| m.facts(t).views),
        locals: f.locals.iter().map(|_| LocalInfo::default()).collect(),
        log: vec![],
        spans: vec![],
        at: f.span,
        unknown: None,
        targets: HashMap::new(),
        constructing: HashMap::new(),
        backs: vec![],
        reads: vec![],
        budget: 0,
        exits: 0,
        first: None,
        wrote: None,
        reused: None,
        value: f.span,
        refused: vec![],
    };
    for p in &f.params {
        s.locals[p.local.0 as usize].param = Some(p.mode);
    }
    for l in f.hoisted.iter().copied().chain(f.result_local()) {
        s.locals[l.0 as usize].fixed = true;
    }
    if let (Some(l), Some(v)) = (f.result_local(), &body.value) {
        s.target(Place::Local(l), v);
    }
    s.block(body);
    s
}

fn finish(s: &mut Scan<'_>) {
    // Bound the total work even for a long row of overlapping windows.
    // Once spent, leave the remaining copies in place.
    s.budget = 32 * s.log.len();
    for (l, part, p, back, chain, value) in std::mem::take(&mut s.backs).into_iter().rev() {
        s.value = value;
        // An ordinary copy Let can pass on a later window.
        if chain {
            let n = p.root();
            if let Some(h) = &s.locals[n.0 as usize].slot.home {
                s.try_home(l, part, h.at.clone(), Some(back));
            } else if s.spent(l, n, back) {
                // No copy back (k17): the writer takes the storage of its argument.
                s.try_home(n, None, Place::Local(l), None);
            }
        } else if !s.kept(l, &p, back) {
            s.try_home(l, part, p, Some(back));
        }
    }
    for (l, part, p, value) in std::mem::take(&mut s.reads) {
        s.value = value;
        s.try_home(l, part, p, None);
    }
}

/// Whether the result of `f` may be built where `p` is (V-40): Copy, no view, `p` borrowed by address.
pub(super) fn reusable(m: &Module, f: &FnDef, p: &Param) -> bool {
    let facts = m.facts(f.ret);
    f.sret && facts.copy && !facts.views && p.mode == Mode::Borrow && p.ty == f.ret && p.mode.by_address(&m.tys, p.ty)
}

/// The locals `e` defines that may name storage of another (`writer`).
fn defined(m: &Module, e: &Expr) -> HashSet<LocalId> {
    let mut defined = HashSet::new();
    walk::expr_decls(e, &mut |x| {
        if let walk::Met::Decl(s, l) = x
            && match &s.kind {
                // Of the read homes `Scan::block` proposes: of a place, of the parts of a tuple.
                StmtKind::Let(_, v) => {
                    m.tys.is_aggregate(v.ty) && (v.as_place().is_some() || matches!(m.tys.kind(v.ty), TyKind::Tuple(_)))
                }
                StmtKind::Alias(..) => true,
                _ => false,
            }
        {
            defined.insert(l);
        }
    });
    defined
}

/// The place `a` (a local or fields of one) whose storage the value `e` may take: of its tails
/// (`owns::tails`), one at least is a direct call that passes `a` to its
/// reusable parameter and reads the root of `a` nowhere else; each other reads `a` whole, or is
/// such a call, or reads its root nowhere. No tail reads a local `e` defines that may name storage
/// of another, but as that argument: its window, closed in its block, would miss the write
/// (`let o = a` in an arm).
pub(super) fn writer(m: &Module, e: &Expr) -> Option<Place> {
    let defined = defined(m, e);
    let mut tails = vec![];
    crate::owns::tails(e, &mut |t| tails.push(t));
    let a = tails.iter().find_map(|t| reuse_call(m, t).map(|x| x.0))?;
    tails.into_iter().all(|t| fit(m, &a, &defined, t).is_some()).then_some(a)
}

/// Of a tail `t` of a writer of `a` (`writer`): `Some(true)` if it reads `a` whole or is such a
/// call, `Some(false)` if it reads the root of `a` nowhere, else `None`.
fn fit(m: &Module, a: &Place, defined: &HashSet<LocalId>, t: &Expr) -> Option<bool> {
    let reads = |x: &Expr| {
        let mut n = (0, false);
        walk::walk_expr(x, &mut |v| match v.kind {
            ExprKind::Local(l) if l == a.root() => n.0 += 1,
            ExprKind::Local(l) => n.1 |= defined.contains(&l),
            _ => {}
        });
        n
    };
    match reuse_call(m, t) {
        Some((b, mut others)) if b.same_path(a) => (reads(t).0 == 1 && others.all(|x| !reads(x).1)).then_some(true),
        _ if t.as_place().is_some_and(|p| p.same_path(a)) => Some(true),
        _ => (reads(t) == (0, false)).then_some(false),
    }
}

/// Of a direct call, the place it passes to its reusable parameter and its other arguments.
fn reuse_call<'e>(m: &Module, t: &'e Expr) -> Option<(Place, impl Iterator<Item = &'e Expr>)> {
    let ExprKind::Call { callee: Callee::Fn(g), args } = &t.kind else { return None };
    let k = m.fn_(*g).reuse_index()?;
    let a = args[k].expr.as_place().filter(fields_only)?;
    Some((a, args.iter().enumerate().filter(move |&(j, _)| j != k).map(|x| &x.1.expr)))
}

/// The local whose storage the value `e` may take (`writer`), for the rewrite of its old reads.
pub(super) fn old_local(m: &Module, e: &Expr) -> Option<LocalId> {
    match writer(m, e)? {
        Place::Local(a) => Some(a),
        _ => None,
    }
}

/// The reads of `a` in `e`.
fn uses(e: &Expr, a: LocalId) -> usize {
    let mut n = 0;
    walk::walk_expr(e, &mut |v| n += usize::from(matches!(v.kind, ExprKind::Local(l) if l == a)));
    n
}

fn fields_only(p: &Place) -> bool {
    match p {
        Place::Local(_) => true,
        Place::Field(b, _) => fields_only(b),
        _ => false,
    }
}

impl LocalInfo {
    fn info(&self, part: Option<u32>) -> Option<&Slot> {
        match part {
            None => Some(&self.slot),
            Some(k) => self.parts.get(k as usize),
        }
    }
}

impl Scan<'_> {
    fn resolve(&self, p: &mut Place) -> bool {
        FnDef::resolve_home(p, &|l, part| Some(&self.locals[l.0 as usize].info(part)?.home.as_ref()?.at))
    }

    fn readable(&self, p: &Place) -> bool {
        match p {
            Place::Local(_) => true,
            Place::Field(b, _) => self.readable(b),
            Place::Index(b, j, _, Bounds::Known) if j.ty == Types::U32 => {
                matches!(j.kind, ExprKind::Local(k) if self.locals[k.0 as usize].looped) && self.readable(b)
            }
            _ => false,
        }
    }

    fn try_home(&mut self, l: LocalId, part: Option<u32>, mut at: Place, back: Option<Point>) {
        let i = l.0 as usize;
        let x = &self.locals[i];
        let Some(def) = x.def else { return };
        let local = &self.f.locals[i];
        let ty = match (part, self.m.tys.kind(local.ty)) {
            (Some(k), TyKind::Tuple(ts)) if !x.whole && x.written.is_none() => ts[k as usize],
            (None, _) => local.ty,
            _ => return,
        };
        if x.fixed
            || x.slot.home.is_some()
            || local.kind != LocalKind::Value
            || !self.readable(&at)
            || !self.m.tys.is_aggregate(ty)
            || !self.m.facts(ty).copy
            || self.m.facts(local.ty).views
        {
            return;
        }
        let source = at.root();
        let from = &self.locals[source.0 as usize];
        // Never use a par result element as storage (S5).
        if at.indexed() && from.built {
            return;
        }
        let close = back.or(from.slot.close);
        self.resolve(&mut at);
        let root = at.root();
        let r = root.0 as usize;
        let base = &self.f.locals[r];
        // A local visible at the copy is visible at this Let if defined
        // earlier (the Let and copy are siblings).
        if root == l
            || base.kind != LocalKind::Value
            || self.locals[r].split
            || self.m.facts(base.ty).views
            || match self.locals[r].def {
                // A result Let can close this window or the chain it feeds.
                Some(p) => {
                    p.end > def.start
                        && !(Some(root) == self.f.result_local()
                            && p.block == def.block
                            && back.is_some_and(|b| b.end <= p.end))
                }
                None => {
                    Some(root) != self.f.result_local()
                        && !matches!(self.locals[r].param, Some(Mode::Inout | Mode::Borrow))
                }
            }
        {
            return;
        }
        let home = Home { local: l, part, at };
        if !self.reserve_window(&home, def, source, back, close) {
            return;
        }
        self.locals[r].fixed = true;
        let x = &mut self.locals[i];
        let slot = match part {
            Some(k) => {
                x.split = true;
                &mut x.parts[k as usize]
            }
            None => &mut x.slot,
        };
        slot.close = close;
        slot.home = Some(home);
    }

    // The path of the reused argument, read in the initializer. In a flow this
    // authorizes a later read home (End.copy); in buf = put(buf, ...) it is
    // the destination itself. No other argument may see it.
    fn reuse_candidate(&self, slot: &Slot, dest: &Path, def: Point) -> Option<Path> {
        let place = slot.reuse.as_ref()?;
        let path = Path::one(Path::of_place(&self.aliases, place))?;
        let old = &self.locals[path.root.0 as usize].slot;
        let mut at = place.clone();
        self.resolve(&mut at);
        (Path::one(Path::of_place(&self.aliases, &at)).is_some_and(|p| self.same(&p, dest)) || old.last < def.end)
            .then_some(path)
    }

    fn reserve_window(
        &mut self,
        home: &Home,
        def: Point,
        source: LocalId,
        back: Option<Point>,
        close: Option<Point>,
    ) -> bool {
        let Home { local: l, part, ref at, .. } = *home;
        let x = &self.locals[l.0 as usize];
        let Some(slot) = x.info(part) else { return false };
        if slot.home.is_some() {
            return false;
        }
        let Some(dest) = Path::one(Path::of_place(&self.aliases, at)) else { return false };
        // Of the refusals: the last use of `l`, its Let.
        let (last, made) = (slot.last, def.end - 1);
        let (start, end) = if let Some(p) = back {
            if p.block != def.block || p.start < def.end || slot.last >= p.end {
                return false;
            }
            (def.start, p.end)
        } else {
            if let Some(write) = x.written {
                return self.refuse(home, write, None);
            }
            if self.unknown.is_some_and(|k| k >= def.start) {
                return false;
            }
            for build in self.constructing.get(&l).into_iter().flatten() {
                if self.budget == 0 {
                    return false;
                }
                self.budget -= 1;
                if !self.apart(&dest, &build.to) && !build.same_field(home) {
                    return false;
                }
            }
            (if part.is_some() { def.start } else { def.end }, self.log.len())
        };
        let arg = self.reuse_candidate(slot, &dest, def);
        // A Let copying the destination itself keeps it (the same bytes).
        let same = x.copy.as_ref().filter(|c| fields_only(c)).is_some_and(|c| {
            let mut c = c.clone();
            self.resolve(&mut c);
            Path::one(Path::of_place(&self.aliases, &c)).is_some_and(|c| c == dest)
        });
        let mut copies = slot.copies.len();
        for k in start..end {
            let cost = match &self.log[k] {
                Access::End(_, writes) => 1 + writes.len(),
                _ => 1,
            };
            if self.budget < cost {
                return false;
            }
            self.budget -= cost;
            // Of the closing statement: its own write of the destination, its own return.
            let own = back.filter(|p| k >= p.start && k + 2 >= p.end);
            match &self.log[k] {
                Access::End(b, writes)
                    if writes.iter().any(|(q, copy)| {
                        !self.disjoint(&dest, q)
                            && (*b != def.block || (*copy != Some(l) && own.is_none()) || !self.same(&dest, q))
                    }) =>
                {
                    return self.refuse(home, k, Some(last));
                }
                Access::Use(Some(_), true) if back.is_some_and(|p| p.assign && k == p.start) => {}
                Access::Jump(_) if own.is_some() => {}
                Access::End(b, _) if back.is_none() && *b == def.block && k >= slot.last => break,
                // A read through the writer (even of a subfield) would read
                // the destination in another element of the closing literal.
                Access::Use(Some(p), false)
                    if back.is_none() && p.root == l && close.is_some_and(|c| c.start <= k && k < c.end) =>
                {
                    return false;
                }
                // Out of the block of the window (V-38).
                Access::Jump(j) if back.is_some() && j.is_none_or(|d| d <= def.exits) => return false,
                // A field copied from the same local on every arm may
                // share it. Each tail accounts for one whole read, so
                // any extra read (even of a field) exhausts the count.
                Access::Use(Some(p), false) if back.is_none() && k < def.end && copies > 0 && p.root == source => {
                    copies -= 1
                }
                Access::Use(p, write) if back.is_some() || *write || k < def.end => {
                    let Some(p) = p else { return false };
                    if p.root == l {
                        continue;
                    }
                    if !*write
                        && k < def.end
                        && (same || arg.as_ref().is_some_and(|a| a.root == p.root && p.steps.starts_with(&a.steps)))
                    {
                        continue;
                    }
                    if !self.apart(&dest, p) {
                        let (write, read) = if *write { (k, last) } else { (made, k) };
                        return self.refuse(home, write, Some(read));
                    }
                }
                _ => {}
            }
        }
        // A writer with no copy back (`spent`) writes its argument, the destination, at its Let.
        if (back.is_some() || arg.is_some()) && !same {
            // The only read in the initializer may be the old value
            // itself, copied to this very field in one of the arms.
            // A later use would put at least this copy in previous.
            let copy = slot
                .copies
                .iter()
                .copied()
                .find(|v| self.locals[v.0 as usize].slot.previous.is_none_or(|k| k < def.start));
            let Access::End(_, writes) = &self.log[def.end - 1] else { unreachable!() };
            if self.budget < writes.len() || writes.iter().any(|(q, _)| !self.disjoint(q, &dest)) {
                return false;
            }
            self.budget -= writes.len();
            let Access::End(_, writes) = &mut self.log[def.end - 1] else { unreachable!() };
            writes.push((dest, copy.or(arg.filter(|a| a.steps.is_empty()).map(|a| a.root))));
        }
        true
    }

    // Refuse the home of the value tried, for `collect`: why, of a whole local only (S-1538 8).
    fn refuse(&mut self, home: &Home, write: usize, read: Option<usize>) -> bool {
        if home.part.is_none() {
            self.refused.push((self.value, home.local, self.why(write, read)));
        }
        false
    }

    // Of the entries of `log` written and read, why a copy is needed.
    fn why(&self, write: usize, read: Option<usize>) -> CopyWhy {
        CopyWhy::Written { write: self.spans[write], read: read.map(|r| self.spans[r]) }
    }

    fn apart(&self, dest: &Path, p: &Path) -> bool {
        let mut q = Place::Local(p.root);
        let mut steps = &p.steps[..];
        if let [paths::Step::Field(i), rest @ ..] = steps
            && self.locals[p.root.0 as usize].info(Some(*i)).is_some_and(|x| x.home.is_some())
        {
            q = Place::Field(Box::new(q), *i);
            steps = rest;
        }
        if !self.resolve(&mut q) {
            return self.disjoint(dest, p);
        }
        let Some(mut path) = Path::one(Path::of_place(&self.aliases, &q)) else { return false };
        path.steps.extend(steps);
        self.disjoint(dest, &path)
    }

    // The root `l` to compare: the result may be built where `reuse` is (V-40). Only to
    // compare: a read home on `reuse` stays there (`resolve`).
    fn root(&self, l: LocalId) -> LocalId {
        self.reused.filter(|&(b, _)| b == l).map_or(l, |(_, r)| r)
    }

    fn same(&self, a: &Path, c: &Path) -> bool {
        self.root(a.root) == self.root(c.root) && a.steps == c.steps
    }

    fn disjoint(&self, a: &Path, c: &Path) -> bool {
        if a.root != c.root && self.root(a.root) == self.root(c.root) {
            return paths::disjoint(a, &Path { root: a.root, steps: c.steps.clone() });
        }
        paths::disjoint(a, c)
    }

    // The assignment place is visited before the bindings inside its RHS.
    // A read home for such a binding must also be separate from the place
    // being built at the tail, except for a copy back to its own field (R-652).
    fn construction(&mut self, p: &Place, v: &Expr) {
        if !crate::owns::forks(v) || !self.m.tys.is_aggregate(v.ty) {
            return;
        }
        let to = Path::of_place(&self.aliases, p);
        let views = |t| self.m.facts(t).views;
        let mut record = |read: Option<Path>, copy: Option<(&Expr, u32)>| {
            if let Some(q) = read
                && self.locals[q.root.0 as usize].def.is_none()
                && self.m.tys.is_aggregate(self.f.locals[q.root.0 as usize].ty)
            {
                let copy = copy.and_then(|(x, i)| {
                    let src = x.as_place()?;
                    (src.root() == q.root && fields_only(&src)).then(|| (src, Place::Field(Box::new(p.clone()), i)))
                });
                let reads = self.constructing.entry(q.root).or_default();
                reads.extend(to.iter().map(|d| Construction { to: d.clone(), copy: copy.clone() }));
            }
        };
        crate::owns::tails(v, &mut |e| {
            if let Some(fields) = e.literal_fields() {
                for (i, x) in fields {
                    let copy = fields_only(p).then_some((x, i));
                    let c = Child::Expr(x, Eval::Always, Role::Dest);
                    paths::reads(&self.aliases, c, &self.m.tys, &views, &mut |q| record(q, copy));
                }
            } else {
                paths::built_reads(&self.aliases, e, &self.m.tys, &views, &mut |q| record(q, None));
            }
        });
    }

    // The writer of the value `e` of the statement at `start` (`writer`), no read of the root
    // of its place logged but those of the text, as through an alias.
    fn writer(&self, e: &Expr, start: usize) -> Option<Place> {
        writer(self.m, e).filter(|a| {
            let a = a.root();
            self.f.locals[a.0 as usize].kind == LocalKind::Value && self.logged(start, a) == uses(e, a)
        })
    }

    // The local the value `e` of the statement at `start` copies back whole: each tail reads
    // it whole or passes it to the reusable parameter of a direct call (`writer`).
    fn closes(&self, e: &Expr, start: usize) -> Option<LocalId> {
        let Place::Local(a) = self.writer(e, start)? else { return None };
        let mut all = true;
        crate::owns::tails(e, &mut |t| {
            all &= t.as_place().is_some_and(|p| p.same_path(&Place::Local(a)))
                || matches!(reuse_call(self.m, t), Some((Place::Local(b), _)) if b == a)
        });
        all.then_some(a)
    }

    // Of the tuple `e` of the statement at `start`, the place each field may take the storage of
    // (`writer`): at each tail, its element reads it whole or passes it to the reusable parameter
    // of a direct call, and no other element reads its root (a10); the test of an arm may (b07).
    // Each read is counted once for all the fields (a long tuple).
    fn fields(&self, e: &Expr, start: usize) -> Vec<Option<Place>> {
        let (mut tails, mut all) = (vec![], true);
        crate::owns::tails(e, &mut |t| match &t.kind {
            ExprKind::Tuple(xs) => tails.push(xs),
            _ => all = false,
        });
        let Some(first) = tails.first().filter(|_| all) else { return vec![] };
        let defined = defined(self.m, e);
        // The reads of each local: in the text, logged, by the elements.
        let (mut text, mut logged, mut elems) = (HashMap::new(), HashMap::new(), HashMap::new());
        let count = |x: &Expr, n: &mut HashMap<LocalId, usize>| {
            walk::walk_expr(x, &mut |v| {
                if let ExprKind::Local(l) = v.kind {
                    *n.entry(l).or_default() += 1;
                }
            });
        };
        count(e, &mut text);
        tails.iter().flat_map(|xs| xs.iter()).for_each(|x| count(x, &mut elems));
        for x in &self.log[start..] {
            if let Access::Use(Some(p), _) = x {
                *logged.entry(p.root).or_default() += 1;
            }
        }
        let reads = |l| elems.get(&l).copied().unwrap_or(0);
        let defs: usize = defined.iter().map(|&l| reads(l)).sum();
        (0..first.len())
            .map(|k| {
                let a = tails.iter().find_map(|xs| reuse_call(self.m, &xs[k]).map(|x| x.0))?;
                let root = a.root();
                let own = |x: &Expr| {
                    x.as_place().is_some_and(|p| p.same_path(&a))
                        || reuse_call(self.m, x).is_some_and(|(b, _)| b.same_path(&a))
                };
                // Each element `k` reads the root once, as `writer`, and no other element reads it or
                // a local of `defined` (nor another argument of the call).
                let ok = self.f.locals[root.0 as usize].kind == LocalKind::Value
                    && logged.get(&root) == text.get(&root)
                    && reads(root) == tails.len()
                    && defs == if defined.contains(&root) { tails.len() } else { 0 }
                    && tails.iter().all(|xs| own(&xs[k]));
                ok.then_some(a)
            })
            .collect()
    }

    // Of the reuse chain `let n = push(a, x)`, whether `a` is a local of a Let in the block of
    // the Let of `n` (not a parameter, the result or hoisted) that nothing reads after it.
    fn spent(&self, a: LocalId, n: LocalId, def: Point) -> bool {
        let x = &self.locals[a.0 as usize];
        self.locals[n.0 as usize].copy.is_none()
            && !x.fixed
            && x.def.is_some_and(|d| d.block == def.block)
            && x.slot.last < def.end
    }

    // Whether a read home of the destination `p` of the writer `l`, a copy of a place itself, is
    // live at the Let of `l` and ends before its closing statement: it keeps `p`, and `l` its own
    // read home (`let v1 = s; let v2 = t; s = push2(v2, push(v1, x))`). So does a copy of fields
    // closed by a writer that nothing writes: the writer copies only on the paths that read it
    // (`let cur = v.line; clear_if(cur, on)`).
    fn kept(&self, l: LocalId, p: &Place, back: Point) -> bool {
        let x = &self.locals[l.0 as usize];
        let (Some(d), Some(c)) = (x.def, &x.copy) else { return false };
        if x.closed && fields_only(c) && x.written.is_none() && self.locals[c.root().0 as usize].written.is_none() {
            return true;
        }
        let Some(dest) = Path::one(Path::of_place(&self.aliases, p)) else { return false };
        self.reads.iter().any(|(c, part, src, _)| {
            src.root() == p.root()
                && self.locals[c.0 as usize].info(*part).is_some_and(|y| d.start <= y.last && y.last < back.start)
                && Path::one(Path::of_place(&self.aliases, src)).is_some_and(|q| !paths::disjoint(&dest, &q))
        })
    }

    // The uses of `a` logged from `start`.
    fn logged(&self, start: usize, a: LocalId) -> usize {
        self.log[start..].iter().filter(|x| matches!(x, Access::Use(Some(p), _) if p.root == a)).count()
    }

    fn target(&mut self, p: Place, v: &Expr) {
        if fields_only(&p) {
            self.targets.insert(v, p.clone());
            crate::owns::tails(v, &mut |e| {
                self.targets.insert(e, p.clone());
            });
        }
    }

    fn back(&mut self, e: &Expr, point: Point, p: Place, result_let: bool) {
        if let Some(l) = super::result::whole(e) {
            self.backs.push((l, None, p, point, false, e.span));
        } else if let Some(Place::Field(b, k)) = e.as_place()
            && let Place::Local(l) = *b
        {
            self.backs.push((l, Some(k), p, point, false, e.span));
        } else if let Some(l) = self.closes(e, point.start) {
            self.locals[l.0 as usize].closed = true;
            self.backs.push((l, None, p, point, false, e.span));
        } else if result_let
            || matches!(self.f.ret_local, Some(ResultLocal {local,by: ResultBy::Unnamed}) if local == p.root())
        {
            let Some(fields) = e.literal_fields() else { return };
            for (i, x) in fields {
                // No other element of the closing literal reads this local.
                if let Some(l) = super::result::whole(x)
                    && self.logged(point.start, l) == 1
                {
                    self.backs.push((l, None, Place::Field(Box::new(p.clone()), i), point, false, x.span));
                }
            }
        }
    }

    fn block(&mut self, b: &Block) {
        let outer = self.at;
        walk::block_children(b, Role::Read, &mut |part| {
            let start = self.log.len();
            let mut value = None;
            let assign = matches!(&part, Part::Stmt(s) if matches!(s.kind, StmtKind::Assign(..)));
            let v = match part {
                Part::Stmt(s) => {
                    let v = match &s.kind {
                        StmtKind::Assign(p, v) => {
                            self.construction(p, v);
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
                        StmtKind::ForRange { local, .. } => {
                            let x = &mut self.locals[local.0 as usize];
                            x.fixed |= x.looped || x.def.is_some() || x.param.is_some();
                            x.looped = true;
                            None
                        }
                        _ => None,
                    };
                    self.at = s.span;
                    walk::stmt_children(s, &mut |c| self.child(c, false));
                    if s.kind.way().is_some() {
                        self.push(Access::Jump(matches!(s.kind, StmtKind::Leave(_)).then_some(self.exits)), s.span);
                    }
                    if let StmtKind::Let(l, e) = &s.kind {
                        value = Some(e.span);
                        let reuse = self.writer(e, start);
                        let fields = self.fields(e, start);
                        let x = &mut self.locals[l.0 as usize];
                        x.fixed |= x.def.is_some();
                        let point =
                            Point { block: b, start, end: self.log.len() + 1, exits: self.exits, assign: false };
                        x.def = Some(point);
                        x.slot.reuse = reuse;
                        x.copy = e.as_place();
                        x.built = matches!(e.kind, ExprKind::Build { call: false, .. });
                        if Some(*l) == self.f.result_local() {
                            // Only a direct name or literal, never just one arm.
                            self.back(e, point, Place::Local(*l), true);
                        } else if let Some(src) = e.as_place() {
                            if let Place::Local(from) = src {
                                self.backs.push((from, None, Place::Local(*l), point, true, e.span));
                            } else if let Place::Field(b, k) = &src
                                && let Place::Local(from) = **b
                            {
                                self.backs.push((from, Some(*k), Place::Local(*l), point, true, e.span));
                            }
                            self.reads.push((*l, None, src, e.span));
                        } else if matches!(self.m.tys.kind(e.ty), TyKind::Tuple(_)) {
                            let mut tails = 0;
                            crate::owns::tails(e, &mut |v| {
                                tails += 1;
                                if let ExprKind::Tuple(xs) = &v.kind {
                                    x.parts.resize_with(xs.len(), Slot::default);
                                    for (slot, elem) in x.parts.iter_mut().zip(xs) {
                                        if let ExprKind::Local(from) = elem.kind {
                                            slot.copies.push(from);
                                        }
                                    }
                                } else {
                                    x.whole = true;
                                }
                            });
                            for (slot, w) in x.parts.iter_mut().zip(fields) {
                                slot.reuse = w;
                            }
                            for (k, slot) in (0..).zip(&x.parts) {
                                if let Some(&from) = slot.copies.first()
                                    && slot.copies.len() == tails
                                    && slot.copies.iter().all(|&v| v == from)
                                {
                                    self.reads.push((*l, Some(k), Place::Local(from), e.span));
                                }
                            }
                        } else if let Some(t) = self.closes(e, start)
                            // Not of a read home: written, it would end a sibling's (`let c = l; let a = l`).
                            && self.locals[t.0 as usize].copy.is_none()
                        {
                            // The reuse chain: `let n2 = push(t, x)` passes on a later window.
                            self.backs.push((t, None, Place::Local(*l), point, true, e.span));
                        }
                    }
                    v
                }
                Part::Value(v, _) => {
                    self.child(Child::Expr(v, Eval::Always, Role::Dest), false);
                    Some(v)
                }
            };
            // Of a statement but a Let, `at` is back to its span.
            self.push(Access::End(b, vec![]), value.or(v.map(|v| v.span)).unwrap_or(self.at));
            if let Some(v) = v
                && let Some(p) = self.targets.remove(&std::ptr::from_ref(v))
            {
                if Some(p.root()) == self.f.result_local() {
                    self.first = Some(self.first.map_or(start, |k| k.min(start)));
                    self.wrote = self.wrote.or(Some(self.log.len() - 1));
                }
                self.back(v, Point { block: b, start, end: self.log.len(), exits: self.exits, assign }, p, false);
            }
        });
        self.at = outer;
    }

    fn push(&mut self, a: Access, at: Span) {
        self.log.push(a);
        self.spans.push(at);
    }

    fn access(&mut self, p: Option<Path>, write: bool) {
        if let Some(p) = &p {
            let x = &mut self.locals[p.root.0 as usize];
            x.slot.previous = Some(x.slot.last);
            x.slot.last = self.log.len();
            if write {
                x.written = x.written.or(Some(self.log.len()));
            }
            if let Some(paths::Step::Field(k)) = p.steps.first() {
                if let Some(y) = x.parts.get_mut(*k as usize) {
                    y.previous = Some(y.last);
                    y.last = x.slot.last;
                }
            } else {
                x.whole = true;
            }
        } else {
            // An unknown view may be a later use of any copied local.
            self.unknown = Some(self.log.len());
        }
        self.push(Access::Use(p, write), self.at);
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
                let outer = std::mem::replace(&mut self.at, e.span);
                if let ExprKind::Build { var, .. } = e.kind {
                    self.locals[var.0 as usize].looped = true;
                }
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
                let mut k = 0;
                let exits = usize::from(matches!(e.kind, ExprKind::Exits { .. }));
                self.exits += exits;
                walk::expr_children(e, &mut |c| {
                    self.child(c, link && paths::is_base(k, &c));
                    k += 1;
                });
                self.exits -= exits;
                self.at = outer;
            }
        }
    }
}
