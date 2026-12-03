//! V-11, its first part (W8-04 U3a1): the states an owned local may be in,
//! on the one walk of `scope.rs`, which says what it meets of the flow of
//! control ([`Event`]) and whether a path reaches the node (`Reach`).
//!
//! An owned local is of `LocalKind::Value`, of a type not Copy, and no
//! borrowed parameter (a `move` or an `inout` one is, live at the entry;
//! another is undefined there). Where a node is, each has the set of the
//! states it may be in: live, gone (moved or dropped), undefined (before its
//! `Let`, out of its scope), opaque (a path of it moved or dropped: U6-3
//! reads the parts; it holds no leaf to drop on the facts of its tags, or
//! past a condition of more than one atom it is not known which: decision
//! 3; it meets every requirement, which misses an error and rejects no
//! correct program; written, it is live again), each (its elements moved
//! or dropped by the turns of a `for`, decision 1: not live, whole).
//! Past the arms of a node, the set is
//! the union of those of the paths that reach; where no path reaches,
//! nothing is required or changed. With the states go the facts of the tags
//! ([`Fact`]): an arm of a `Switch`, of an `If` of a test of a tag, a
//! payload read, each says what tags a place may hold.
//! - R1, R2: a read of an owned local is of a live one, and so is the root
//!   of a place: of a path written, named by an `Alias`, of a `Move`, a
//!   `Dup` or a `Drop` (of a path, which leaves the root opaque, but the
//!   `Drop` of an overwrite, `walk::overwritten`, which leaves it as it is).
//! - R3, R4: a `Move` and a `Drop(_, Sure)` of the whole are of a live one,
//!   a `Drop(_, IfLive)` of any; it is gone past them. R5: an `IfLive` is
//!   of a local whole. R6: the root of a `Move`, a `Dup` or a `Drop` is an
//!   owned local, not a borrowed parameter, an `Unowned` or an alias read
//!   through (of a Copy one, V-12 says); of an alias written through, the
//!   place it names is (resolved, R5 too).
//! - R7, R8: a `Let` and an assignment of the whole of a local of a type
//!   that holds a leaf to drop ([`leaves`]) are of one not live (its value
//!   would be lost); past them, the local is live. One of a type of none
//!   (the state of a flow, an array of no `Buf`) is defined anew live, as
//!   nothing drops it.
//! - R9, R10: where a scope closes, and on a jump out of a loop or an
//!   `Exits`, the locals defined in it of a leaf to drop are not live (where
//!   a path reaches: decision 2), and undefined past it, but a `hoisted` one
//!   (dropped out of its scope, U4).
//! - R11: where the function returns, an `inout` parameter is live, and the
//!   other owned locals of a leaf to drop, `hoisted` ones too, are not.
//! - Of an element of the variable of a `for` around (`xs[known __i]`,
//!   `xs[known __i].1`), the root is live or each, which a `Move` and a
//!   `Drop` leave each; past the loop, on the paths that leave it by its
//!   condition (of no turn too), the roots they did are each (decision 1:
//!   which elements are left is the interpreter's count to see).
//! - R12: an `Unowned` is of a type not Copy (so no variable of a `for`)
//!   and no parameter, and the value of its `Let` is of places
//!   (`owns::reads_places`, the tails the lowering names).
//! - R13: where a path reaches, an owned local and an `Unowned` are read
//!   bare nowhere a value is taken (a `move` argument, a value stored, and
//!   the value of a block or an arm there; [`V::owned_taking`]): the
//!   lowering moves it. The value of a `Let` of an `Unowned` and its tails
//!   are not taken (the bits of places); that of another `Let` is.
//!
//! Left to later units: the parts of a root a path of which is moved or
//! dropped (now opaque, U6-3), the parts in a loop (U6-4).
//!
//! A loop (decision 1, 1, on one walk): in it, the state of a local is an
//! effect on its head, a pair: whether a path keeps the state of the head
//! (`THRU`), and the states the other paths left. A requirement of the
//! states those left is checked where it is; one of the head is sent to the
//! loop ([`Frame::sent`]), once by local and requirement. Past the body, the
//! head is known: its entry joined to what the paths left that end the body
//! or `continue` it, as a later turn adds none (each effect keeps the head or
//! sets a state). The requirements sent are checked on it, and those of a
//! head kept on to the loop around; past the loop, the states are those of
//! the paths that leave by its condition (not the literal `true`) or by a
//! `break` of it, the head put in, and so are those of a jump to a loop
//! around it. Opaque meets every requirement there too. That the locals
//! are not live where a jump or an exit leaves is sent as one plane of bits
//! by loop, joined by word ([`Frame::leave`]). U6-4, which reads the parts
//! there, requires of a path of a root that keeps the head a head live.
//!
//! The states are planes of bits, one plane by state and one bit by owned
//! local: a copy, a union or a head put in is O(⌈T/64⌉) of T owned locals,
//! at each arm, loop, jump and exit (a scope that closes, of the locals
//! it defined); a node is O(1), and a requirement sent is checked once by
//! loop it is sent past. A function with no owned local
//! keeps no state (the checks of the forms alone run: R5, R6, R12).

use std::collections::HashSet;
use std::rc::Rc;

use onsa_diag::Span;

use super::scope::{Event, Jump};
use super::{R, Rule, V};
use crate::ir::*;
use crate::layout::DropKind;
use crate::paths::{Path, Step};
use crate::walk::{Child, Of, PlaceRole, Role};

const LIVE: u8 = 1;
const GONE: u8 = 2;
const UNDEF: u8 = 4;
const OPAQUE: u8 = 8;
/// Its elements moved or dropped, each by a turn of a `for` ([`Frame::each`]).
const EACH: u8 = 16;
/// In a loop, a path keeps the state of its head: the last plane.
const THRU: u8 = 32;
const PLANES: usize = 6;
/// Not live (decision 2): of a scope that closes, a jump, an exit, a `Let`,
/// an assignment of the whole (opaque meets it too).
const DEAD: u8 = GONE | UNDEF | EACH;

/// The sets of states of the owned locals: plane `b` of the words holds the
/// bits of the state `1 << b`, a bit by local; and the facts of the tags of
/// their places ([`Fact`]), carried with them.
#[derive(Clone, Default)]
struct St {
    p: Vec<u64>,
    facts: Vec<Fact>,
}

/// A fact of the tags (W8-04 U6-1, decision 3): the place of the owned
/// local `n` of the steps `steps` (no `Index`) holds one of the tags `tags`
/// (sorted), of the `all` its enum has. A path that tests a tag or reads a
/// payload adds one; a write of the root and the head of a loop clear
/// those of it; a join keeps one of every path, of their tags.
#[derive(Clone)]
struct Fact {
    n: usize,
    steps: Vec<Step>,
    tags: Vec<u32>,
    all: usize,
}

impl St {
    fn get(&self, n: usize) -> u8 {
        let w = self.p.len() / PLANES;
        (0..PLANES).filter(|b| self.p[b * w + n / 64] >> (n % 64) & 1 == 1).fold(0, |s, b| s | 1 << b)
    }

    fn set(&mut self, n: usize, s: u8) {
        let (w, bit) = (self.p.len() / PLANES, 1u64 << (n % 64));
        for b in 0..PLANES {
            let word = &mut self.p[b * w + n / 64];
            *word = if s >> b & 1 == 1 { *word | bit } else { *word & !bit };
        }
    }

    fn or(&mut self, o: &St) {
        self.p.iter_mut().zip(&o.p).for_each(|(a, b)| *a |= b);
        self.facts.retain_mut(|f| match o.facts.iter().find(|g| g.n == f.n && g.steps == f.steps) {
            Some(g) => {
                f.tags.extend(&g.tags);
                f.tags.sort_unstable();
                f.tags.dedup();
                f.tags.len() < f.all
            }
            None => false,
        });
    }

    /// The head of a loop, of the size of `self`: each local keeps it, of no fact.
    fn head(&self) -> St {
        let mut s = St { p: vec![0; self.p.len()], facts: Vec::new() };
        let w = s.p.len() / PLANES;
        s.p[(PLANES - 1) * w..].fill(!0);
        s
    }

    /// Of `o`, the states its paths left (not `THRU`), joined.
    fn or_left(&mut self, o: &St) {
        let w = self.p.len() / PLANES;
        self.p[..(PLANES - 1) * w].iter_mut().zip(&o.p).for_each(|(a, b)| *a |= b);
    }

    /// The head `h` of the loop put in: a path that keeps it has its states
    /// (the facts, of the paths in the loop, kept).
    fn put(&mut self, h: &St) {
        let w = self.p.len() / PLANES;
        for j in 0..w {
            let thru = self.p[(PLANES - 1) * w + j];
            for b in 0..PLANES {
                let word = &mut self.p[b * w + j];
                *word = if b == PLANES - 1 { thru & h.p[b * w + j] } else { *word | thru & h.p[b * w + j] };
            }
        }
    }
}

/// Why the states `s` are not all in `allowed`; `None`: they are, or
/// opaque, or of the head of a loop (`THRU`, what it is required of).
fn why(s: u8, allowed: u8) -> Option<&'static str> {
    let bad = s & !allowed & !OPAQUE & !THRU;
    let all = s & !bad & !OPAQUE == 0;
    Some(match (bad & (GONE | EACH) != 0, bad & UNDEF != 0, all) {
        _ if bad == 0 => return None,
        (true, _, true) => "after a move or a drop",
        (true, _, false) => "where a path may have moved or dropped it",
        (false, true, true) => "before its definition",
        (false, true, false) => "where a path may leave it undefined",
        (false, false, true) => "while it is live",
        (false, false, false) => "where a path may leave it live",
    })
}

/// `more` joined to the union `sum` (`None`: of no path yet).
fn join(sum: &mut Option<St>, more: &St) {
    match sum {
        Some(s) => s.or(more),
        None => *sum = Some(more.clone()),
    }
}

/// An owned local: its id, whether its type holds a leaf to drop
/// ([`leaves`]), whether it is `hoisted`.
#[derive(Clone, Copy)]
struct Kept {
    local: LocalId,
    drops: bool,
    hoisted: bool,
}

/// By type, whether a value of it holds a leaf to drop (W8-04 U6-1,
/// decision 1): a part of a kind of drop but `Parts` (a `Buf`), of which
/// an array of no element holds none. Of each type once, its parts first,
/// on a stack (a deep type takes no stack of the thread, R-319).
pub(super) fn leaves(m: &Module) -> Rc<[bool]> {
    let (parts, mut memo) = (Parts { tys: &m.tys, types: &m.types }, vec![None; m.tys.kinds().len()]);
    for t in m.tys.ids() {
        let mut stack = vec![(t, false)];
        while let Some((t, done)) = stack.pop() {
            if memo[t.index()].is_some() {
                continue;
            }
            let held = match m.facts(t).drop {
                DropKind::None => false,
                DropKind::Parts if done => {
                    let mut any = false;
                    parts.each(t, &mut |_, p| any |= memo[p.index()] == Some(true));
                    any
                }
                DropKind::Parts => {
                    stack.push((t, true));
                    parts.each(t, &mut |_, p| stack.push((p, false)));
                    continue;
                }
                DropKind::Free | DropKind::RefCount | DropKind::User => true,
            };
            memo[t.index()] = Some(held);
        }
    }
    memo.into_iter().map(|h| h == Some(true)).collect()
}

/// A loop or an `Exits` around the node: the mark of `V::undo` before it,
/// and the union of the paths that leave it (of a loop, by its `break`s;
/// of an `Exits`, by its `Leave`s). Of a loop, in which the states are
/// effects on its head: the states of its entry, of the paths that leave
/// by its condition, that `continue` it, those of the jumps to a loop
/// around it (its number, a `break`, the union of their states), and the
/// requirements on its head: of a local each, of the locals not live as a
/// plane (`left`, a word of bits joined by a jump or an exit, the first
/// where it was). Of a `for`, its variable and the locals whose elements by
/// it are moved or dropped, `EACH` on the paths that leave by its condition
/// (decision 1: of no turn too; a `break` leaves past the rest dropped).
#[derive(Default)]
struct Frame {
    mark: usize,
    out: Option<St>,
    entry: St,
    cond: Option<St>,
    cont: Option<St>,
    outs: Vec<(usize, bool, St)>,
    sent: Vec<Sent>,
    seen: HashSet<(usize, u8)>,
    left: Vec<u64>,
    left_at: Option<(Option<Span>, &'static str)>,
    var: Option<LocalId>,
    each: Vec<usize>,
}

impl Frame {
    /// The requirement `s` sent to this loop, once by local and requirement.
    fn send(&mut self, s: Sent) {
        if self.seen.insert((s.n, s.allowed)) {
            self.sent.push(s);
        }
    }

    /// The locals of `mask` required not live of the head, `what` at `at`.
    fn leave(&mut self, mask: &[u64], at: (Option<Span>, &'static str)) {
        if mask.iter().any(|&m| m != 0) {
            self.left.resize(mask.len(), 0);
            self.left.iter_mut().zip(mask).for_each(|(a, b)| *a |= b);
            self.left_at.get_or_insert(at);
        }
    }
}

/// A requirement on the head of a loop: the owned local `n` `what` (read,
/// moved, …) at `at` is in a state of `allowed`, its other paths having left
/// it in `here`.
#[derive(Clone, Copy)]
struct Sent {
    n: usize,
    allowed: u8,
    what: &'static str,
    at: Option<Span>,
    here: u8,
}

/// The state `st` of a jump to the loop `t`, a `break` or else a
/// `continue`, to the innermost of `loops`: of it, or one to a loop around,
/// joined to those of the same loop and kind (one by loop around and kind).
fn route(loops: &mut [Frame], t: usize, brk: bool, st: St) {
    let last = loops.len().wrapping_sub(1);
    let Some(l) = loops.last_mut() else { return };
    match (t == last, brk) {
        (true, true) => join(&mut l.out, &st),
        (true, false) => join(&mut l.cont, &st),
        (false, _) => match l.outs.iter_mut().find(|o| (o.0, o.1) == (t, brk)) {
            Some(o) => o.2.or(&st),
            None => l.outs.push((t, brk, st)),
        },
    }
}

/// The state of the owned locals of a function.
#[derive(Default)]
pub(super) struct Owned {
    /// By `LocalId`: its number, if it is owned.
    slot: Vec<Option<usize>>,
    kept: Vec<Kept>,
    now: St,
    /// The arms around: the states before them, the union of the arms that
    /// end reached, whether the arms may be skipped.
    arms: Vec<(St, Option<St>, bool)>,
    loops: Vec<Frame>,
    exits: Vec<Frame>,
    /// By type, whether it holds a leaf to drop ([`leaves`]).
    leaves: Rc<[bool]>,
    /// The statement walked is the `Drop` of an overwrite (`walk::overwritten`).
    pair: bool,
    /// The locals required not live where the function returns, a bit by
    /// local: of a leaf to drop, but an `inout` parameter (decision 2).
    exit: Rc<[u64]>,
    /// The children of an element of the variable of a `for` around are
    /// walked, of this root ([`V::owned_elem`]).
    pub(super) elem: Option<LocalId>,
    /// R13: whether the value of the node walked is taken where it goes
    /// ([`V::owned_taking`]); of the value of the body, it is.
    pub(super) taking: bool,
}

impl Owned {
    /// The owned locals of `f`, in the states of its entry, of the table
    /// of the types that hold a leaf to drop ([`leaves`]).
    pub(super) fn of(f: &FnDef, m: &Module, leaves: &Rc<[bool]>) -> Owned {
        let mut mode = vec![None; f.locals.len()];
        for p in &f.params {
            mode[p.local.0 as usize] = Some(p.mode);
        }
        let mut o = Owned { taking: true, leaves: leaves.clone(), ..Owned::default() };
        for (i, l) in f.locals.iter().enumerate() {
            let facts = m.facts(l.ty);
            let owned = l.kind == LocalKind::Value && !facts.copy && mode[i] != Some(Mode::Borrow);
            o.slot.push(owned.then_some(o.kept.len()));
            if owned {
                let local = LocalId(i as u32);
                o.kept.push(Kept { local, drops: leaves[l.ty.index()], hoisted: f.hoisted.contains(&local) });
            }
        }
        o.now = St { p: vec![0; o.kept.len().div_ceil(64) * PLANES], facts: Vec::new() };
        let mut exit = vec![0; o.kept.len().div_ceil(64)];
        for (n, k) in o.kept.iter().enumerate() {
            o.now.set(n, if mode[k.local.0 as usize].is_some() { LIVE } else { UNDEF });
            if k.drops && mode[k.local.0 as usize] != Some(Mode::Inout) {
                exit[n / 64] |= 1 << (n % 64);
            }
        }
        o.exit = exit.into();
        o
    }
}

/// R9, R10: of `st`, the owned locals (`slot`, `kept`) of `defined`
/// undefined, but a `hoisted` one of a kind of drop.
fn close(slot: &[Option<usize>], kept: &[Kept], st: &mut St, defined: &[LocalId]) {
    for l in defined {
        if let Some(n) = slot[l.0 as usize].filter(|&n| !(kept[n].drops && kept[n].hoisted)) {
            st.set(n, UNDEF);
        }
    }
}

/// An atom of a tag, `tag(q) == k`: `q` and `k`.
fn tag_atom(e: &Expr) -> Option<(&Expr, u32)> {
    let ExprKind::Cmp { op: CmpOp::Eq, lhs, rhs } = &e.kind else { return None };
    match (&lhs.kind, &rhs.kind) {
        (ExprKind::Tag(q), ExprKind::Lit(Lit::Int(k))) | (ExprKind::Lit(Lit::Int(k)), ExprKind::Tag(q)) => {
            u32::try_from(*k).ok().map(|k| (&**q, k))
        }
        _ => None,
    }
}

impl V<'_> {
    /// The number of `l`, if it is owned and a path reaches the node.
    fn owned_here(&self, l: LocalId) -> Option<usize> {
        self.owned.slot.get(l.0 as usize).copied().flatten().filter(|_| !self.reach.dead)
    }

    /// The owned local of number `n`, `what` (read, moved, …), is in a state
    /// of `allowed`, or opaque: of the states the paths left, here; of the
    /// head of the loop, if a path keeps it, sent to the loop.
    fn require(&mut self, n: usize, allowed: u8, what: &'static str) -> R<()> {
        let s = self.owned.now.get(n);
        if let Some(why) = why(s, allowed) {
            return self.owned_err(n, what, why);
        }
        if s & THRU != 0
            && let Some(l) = self.owned.loops.last_mut()
        {
            l.send(Sent { n, allowed, what, at: self.at, here: s & !THRU });
        }
        Ok(())
    }

    fn owned_err(&self, n: usize, what: &str, why: &str) -> R<()> {
        let name = self.f.map_or("", |f| &f.locals[self.owned.kept[n].local.0 as usize].name);
        Err(self.err(Rule::V11, format!("the local `{name}` {what} {why}")))
    }

    /// R12 of the locals: an `Unowned` is of a type not Copy, and no parameter.
    pub(super) fn owned_start(&self) -> R<()> {
        let Some(f) = self.f else { return Ok(()) };
        for (i, l) in f.locals.iter().enumerate().filter(|(_, l)| l.kind == LocalKind::Unowned) {
            let why = match (f.params.iter().any(|p| p.local.0 as usize == i), self.m.facts(l.ty).copy) {
                (true, _) => "a parameter",
                (false, true) => "of a type Copy",
                (false, false) => continue,
            };
            return Err(self.err(Rule::V11, format!("the local `{}` that owns nothing is {why}", l.name)));
        }
        Ok(())
    }

    /// R1: a read of an owned local is of a live one. R13: where a path
    /// reaches and the value is taken ([`Owned::taking`]), no owned local
    /// nor `Unowned` is read bare: the lowering moves it.
    pub(super) fn owned_read(&mut self, l: LocalId) -> R<()> {
        let n = self.owned_here(l);
        let unowned = self.f.is_some_and(|f| f.locals[l.0 as usize].kind == LocalKind::Unowned) && !self.reach.dead;
        if self.owned.taking && (n.is_some() || unowned) {
            let name = self.f.map_or("", |f| &f.locals[l.0 as usize].name);
            return Err(self.err(Rule::V11, format!("the local `{name}` read bare where its value is taken")));
        }
        let live = if self.owned.elem == Some(l) { LIVE | EACH } else { LIVE };
        n.map_or(Ok(()), |n| self.require(n, live, "read"))
    }

    /// A field or an element `e` of an owned local, of a type not Copy, read
    /// where its value is taken (a `move` argument of a field of a
    /// temporary, `f(move __t.0)`): it is moved, and the root, read live,
    /// is opaque as of a path moved.
    pub(super) fn owned_taken(&mut self, e: &Expr) {
        if self.owned.taking
            && !self.m.facts(e.ty).copy
            && let Some(n) = e.place_root().and_then(|l| self.owned_here(l))
        {
            self.owned.now.set(n, OPAQUE);
        }
    }

    /// Before the children of `e`: of an element of the variable of a `for`
    /// around (`xs[__i]`), its root read may be `EACH` (decision 1); the one
    /// before given back.
    pub(super) fn owned_elem(&mut self, e: &Expr) -> Option<LocalId> {
        let elem = match &e.kind {
            ExprKind::Index { base, index, .. } => match (&base.kind, &index.kind) {
                (ExprKind::Local(xs), ExprKind::Local(v)) if self.owned.loops.iter().any(|l| l.var == Some(*v)) => {
                    Some(*xs)
                }
                _ => None,
            },
            _ => None,
        };
        std::mem::replace(&mut self.owned.elem, elem)
    }

    /// Of a place whose first step from its root is an index by the
    /// variable of a `for` around (`xs[known __i]`, `xs[known __i].1`), the
    /// number of that loop (decision 1).
    fn owned_each(&self, mut p: &Place) -> Option<usize> {
        let index = loop {
            match p {
                Place::Local(_) => return None,
                Place::Index(b, i, ..) if matches!(**b, Place::Local(_)) => break i,
                Place::Field(b, _) | Place::Index(b, ..) | Place::Payload(b, ..) => p = b,
            }
        };
        let ExprKind::Local(v) = index.kind else { return None };
        self.owned.loops.iter().rposition(|l| l.var == Some(v))
    }

    /// R13: before child `c` of `of`, whether its value is taken where it
    /// goes, set; the one before given back. A `move` argument and a value
    /// stored (`Role::Dest`) are taken, but the value of a `Let` of an
    /// `Unowned` (the bits of places); the value of a block of an expression
    /// (an arm, a block expression) goes where the expression's does.
    pub(super) fn owned_taking(&mut self, of: Of<'_>, c: &Child<'_>) -> bool {
        let unowned = |l: LocalId| self.f.is_some_and(|f| f.locals[l.0 as usize].kind == LocalKind::Unowned);
        let taking = match *c {
            Child::Expr(_, _, Role::Consume) => true,
            Child::Expr(_, _, Role::Dest) => match of {
                Of::Stmt(Stmt { kind: StmtKind::Let(l, _), .. }) => !unowned(*l),
                _ => true,
            },
            Child::Block(..) => self.owned.taking && matches!(of, Of::Expr(_)),
            Child::Expr(..) | Child::Place(..) => false,
        };
        std::mem::replace(&mut self.owned.taking, taking)
    }

    /// The outermost place `p`, used as `role` by `of`, walked: R5, R6, of
    /// the place an alias written through names (resolved) where it is
    /// taken; the root of a path is live (R2), which a `Move` or a `Drop` of
    /// it leaves opaque, but the `Drop` of an overwrite ([`Owned::pair`]),
    /// which leaves it as it is; of an element of the variable of a `for`
    /// around ([`V::owned_each`]), live or `EACH`, which a `Move` or a `Drop`
    /// leaves `EACH`; R3, R4 of the whole; R8, an assignment of the whole is
    /// of one not live, and makes it live. A write of the root,
    /// through an alias too, clears its facts ([`V::owned_wrote`]); a payload
    /// on the path is a fact of its tag ([`V::owned_implied`]).
    pub(super) fn owned_place(&mut self, of: Of<'_>, p: &Place, role: PlaceRole) -> R<()> {
        let takes = matches!(role, PlaceRole::Move | PlaceRole::Dup | PlaceRole::Drop);
        let resolved =
            (takes && self.alias_kind(p.root()) == Some(true)).then(|| crate::alias::resolve(&self.aliases, p));
        let p = resolved.as_ref().unwrap_or(p);
        let (root, whole) = (p.root(), matches!(p, Place::Local(_)));
        let if_live = matches!(of, Of::Stmt(Stmt { kind: StmtKind::Drop { when: DropWhen::IfLive, .. }, .. }));
        if if_live && !whole {
            return Err(self.err(Rule::V11, "a `drop if_live` of a path, not of a local whole"));
        }
        let what = match role {
            PlaceRole::Write => "the root of a write",
            PlaceRole::Alias => "named by an alias",
            PlaceRole::Move => "moved",
            PlaceRole::Dup => "copied",
            PlaceRole::Drop => "dropped",
        };
        let Some(f) = self.f else { return Ok(()) };
        let l = &f.locals[root.0 as usize];
        let copy = l.kind == LocalKind::Value && self.m.facts(l.ty).copy;
        if takes && !copy && self.owned.slot[root.0 as usize].is_none() {
            let msg =
                format!("the local `{}` {what} owns no value (a borrowed parameter, an `Unowned`, an alias)", l.name);
            return Err(self.err(Rule::V11, msg));
        }
        if whole && matches!(role, PlaceRole::Write) && l.kind == LocalKind::Unowned {
            return Err(self.err(Rule::V11, format!("the local `{}` that owns nothing is assigned whole", l.name)));
        }
        if role == PlaceRole::Write && self.alias_kind(root) == Some(true) {
            self.owned_written(root);
        }
        let Some(n) = self.owned_here(root) else { return Ok(()) };
        let each = self.owned_each(p);
        match (whole, role) {
            (true, PlaceRole::Write) if self.owned.kept[n].drops => self.require(n, DEAD, "assigned whole")?,
            (true, PlaceRole::Write) => {}
            (true, PlaceRole::Drop) if if_live => {}
            _ => self.require(n, if each.is_some() { LIVE | EACH } else { LIVE }, what)?,
        }
        let next = match (whole, role) {
            (true, PlaceRole::Write) => LIVE,
            (true, PlaceRole::Move | PlaceRole::Drop) => GONE,
            (false, PlaceRole::Drop) if self.owned.pair => return Ok(()),
            (false, PlaceRole::Move | PlaceRole::Drop) => match each {
                Some(t) => {
                    let marked = &mut self.owned.loops[t].each;
                    if !marked.contains(&n) {
                        marked.push(n);
                    }
                    EACH
                }
                None => OPAQUE,
            },
            _ => self.owned.now.get(n),
        };
        self.owned.now.set(n, next);
        match role {
            PlaceRole::Write => self.owned_wrote(n),
            _ => self.owned_implied(&Path::of_place(&self.aliases, p)),
        }
        Ok(())
    }

    /// The `Let` of `l` of the value `e`, walked: R12 of an `Unowned`; R7,
    /// of an owned local of a leaf to drop, one not live; past it, the
    /// local is live.
    pub(super) fn owned_let(&mut self, l: LocalId, e: &Expr) -> R<()> {
        let Some(f) = self.f else { return Ok(()) };
        let local = &f.locals[l.0 as usize];
        if local.kind == LocalKind::Unowned && !crate::owns::reads_places(e) {
            let msg = format!("the local `{}` that owns nothing is of a value not of places", local.name);
            return Err(self.err(Rule::V11, msg));
        }
        let Some(n) = self.owned_here(l) else { return Ok(()) };
        let k = self.owned.kept[n];
        if k.drops {
            self.require(n, DEAD, "defined by a `let`")?;
        }
        self.owned_wrote(n);
        self.owned.now.set(n, LIVE);
        Ok(())
    }

    /// Of the statement walked, whether it is the `Drop` of an overwrite
    /// ([`Owned::pair`]), set; the one before given back.
    pub(super) fn owned_pair(&mut self, pair: bool) -> bool {
        std::mem::replace(&mut self.owned.pair, pair)
    }

    /// The owned local `n` written (whole, on a path, `inout`, through an
    /// alias): its facts are cleared, and opaque, it is live again (a
    /// variant it holds may hold a leaf now).
    fn owned_wrote(&mut self, n: usize) {
        let now = &mut self.owned.now;
        now.facts.retain(|f| f.n != n);
        let s = now.get(n);
        if s & OPAQUE != 0 {
            now.set(n, s & !OPAQUE | LIVE);
        }
    }

    /// The local `l` (an alias resolved) written, where a path reaches.
    pub(super) fn owned_written(&mut self, l: LocalId) {
        let root = crate::alias::resolve(&self.aliases, &Place::Local(l)).root();
        if let Some(n) = self.owned_here(root) {
            self.owned_wrote(n);
        }
    }

    /// The places the `inout` argument `x` writes ([`crate::alias::written`]), written.
    pub(super) fn owned_inout(&mut self, x: &Expr) {
        let mut roots = Vec::new();
        crate::alias::written(&self.aliases, x, &mut |p| roots.extend(p.place_root()));
        roots.into_iter().for_each(|l| self.owned_written(l));
    }

    /// Of an arm of `of` (the `k`-th; [`Event::Arm`]), the facts: of a
    /// `Switch`, its tag, of its `default` those of no arm; of an `If` or
    /// an `IfExpr`, of its condition ([`V::owned_cond`]).
    pub(super) fn owned_arm(&mut self, of: Of<'_>, k: usize) {
        if self.owned.kept.is_empty() {
            return;
        }
        match of {
            Of::Stmt(Stmt { kind: StmtKind::If(c, ..), .. }) => self.owned_cond(c, k == 0),
            Of::Expr(Expr { kind: ExprKind::IfExpr { cond, .. }, .. }) => self.owned_cond(cond, k == 0),
            Of::Expr(Expr { kind: ExprKind::Switch { scrutinee: x, arms, .. }, .. }) => {
                let mut taken: Vec<u32> = arms.iter().map(|a| a.0).collect();
                taken.sort_unstable();
                let keep = |t: u32| match arms.get(k) {
                    Some(a) => a.0 == t,
                    None => taken.binary_search(&t).is_err(),
                };
                if let Some(path) = Path::of_expr(&self.aliases, x) {
                    self.owned_fact(&path, x.ty, &keep);
                }
            }
            _ => {}
        }
    }

    /// The facts of the condition `c` on its arm `then` or else: of each
    /// atom `tag(q) == k` under its `&&`s, then, `q` holds `k`; else, of a
    /// condition of one atom, `q` holds another tag, and of one of more,
    /// each root of an atom of a tag in it is opaque (not known; the
    /// negation of a chain is left to later, decision 3).
    fn owned_cond(&mut self, c: &Expr, then: bool) {
        let (mut stack, mut atoms) = (vec![c], Vec::new());
        while let Some(e) = stack.pop() {
            match &e.kind {
                ExprKind::Logic { op, lhs, rhs } if !then || *op == LogicOp::And => stack.extend([&**rhs, &**lhs]),
                _ => atoms.extend(tag_atom(e)),
            }
        }
        let one = tag_atom(c).is_some();
        for (q, k) in atoms {
            let Some(path) = Path::of_expr(&self.aliases, q) else { continue };
            match (then, one) {
                (true, _) => self.owned_fact(&path, q.ty, &|t| t == k),
                (false, true) => self.owned_fact(&path, q.ty, &|t| t != k),
                (false, false) => {
                    if let Some(n) = self.owned_here(path.root) {
                        self.owned_opaque(n);
                    }
                }
            }
        }
    }

    /// Of `path`, each payload on it a fact of its tag (`payload(q, k, _)`: `q` holds `k`).
    pub(super) fn owned_implied(&mut self, path: &Path) {
        let Some(n) = self.owned_here(path.root).filter(|_| path.steps.iter().any(|s| matches!(s, Step::Payload(..))))
        else {
            return;
        };
        let mut ty = self.f.map_or(Types::UNIT, |f| f.locals[self.owned.kept[n].local.0 as usize].ty);
        for (j, &step) in path.steps.iter().enumerate() {
            if let Step::Payload(k, _) = step {
                self.owned_fact(&Path { root: path.root, steps: path.steps[..j].to_vec() }, ty, &|t| t == k);
            }
            let Ok(next) = self.parts().step(ty, step) else { return };
            ty = next;
        }
    }

    /// The fact that the place `path` (of the enum `ty`) holds a tag of
    /// `keep`, joined to the one there; where it is of the root of an owned
    /// local and of no `Index`. Of no leaf to drop past it ([`V::held`]), the
    /// local is opaque.
    fn owned_fact(&mut self, path: &Path, ty: CTy, keep: &dyn Fn(u32) -> bool) {
        let Some(n) = self.owned_here(path.root).filter(|_| !path.steps.contains(&Step::Index)) else { return };
        let TyKind::Enum(id) = self.m.tys.kind(ty) else { return };
        let TypeDefKind::Enum { variants } = &self.m.ty(*id).kind else { return };
        let facts = &mut self.owned.now.facts;
        match facts.iter_mut().find(|f| f.n == n && f.steps == path.steps) {
            Some(f) => f.tags.retain(|&t| keep(t)),
            None => {
                let tags: Vec<u32> = (0..variants.len() as u32).filter(|&t| keep(t)).collect();
                if tags.len() == variants.len() {
                    return;
                }
                facts.push(Fact { n, steps: path.steps.clone(), tags, all: variants.len() });
            }
        }
        if !self.held(n) {
            self.owned_opaque(n);
        }
    }

    /// Whether the owned local `n` holds a leaf to drop on its facts: of
    /// its type, a part under a variant a fact leaves out holds none. On a
    /// stack, down the paths of its facts alone.
    fn held(&self, n: usize) -> bool {
        let Some(f) = self.f else { return true };
        let facts: Vec<&Fact> = self.owned.now.facts.iter().filter(|f| f.n == n).collect();
        let mut stack = vec![(f.locals[self.owned.kept[n].local.0 as usize].ty, Vec::new())];
        while let Some((t, path)) = stack.pop() {
            if !self.owned.leaves[t.index()] {
                continue;
            }
            if !facts.iter().any(|f| f.steps.starts_with(&path)) {
                return true;
            }
            let tags = facts.iter().find(|f| f.steps == path).map(|f| &f.tags);
            self.parts().each(t, &mut |step, p| {
                if !matches!((step, tags), (Step::Payload(k, _), Some(tags)) if tags.binary_search(&k).is_err()) {
                    stack.push((p, [&path[..], &[step]].concat()));
                }
            });
        }
        false
    }

    /// The owned local `n`, live (or of the head), is opaque: it holds no
    /// leaf to drop, or it is not known which.
    fn owned_opaque(&mut self, n: usize) {
        let s = self.owned.now.get(n);
        if s & (LIVE | THRU) != 0 {
            self.owned.now.set(n, s & !(LIVE | THRU) | OPAQUE);
        }
    }

    /// R9: where a scope closes, its locals defined since `mark` of
    /// `V::undo` are not live, where a path reaches ([`V::owned_left`]), and
    /// undefined past it.
    pub(super) fn owned_closed(&mut self, mark: usize) -> R<()> {
        if self.owned.kept.is_empty() {
            return Ok(());
        }
        if !self.reach.dead {
            self.owned_left(&self.owned_scoped(mark), "out of its scope")?;
        }
        let o = &mut self.owned;
        close(&o.slot, &o.kept, &mut o.now, &self.undo[mark..]);
        Ok(())
    }

    /// Of the locals defined since `mark` of `V::undo`, those of a leaf to
    /// drop but `hoisted` (R9, R10, decision 2), a bit by local (none: empty).
    fn owned_scoped(&self, mark: usize) -> Vec<u64> {
        let (o, mut mask) = (&self.owned, Vec::new());
        for l in &self.undo[mark..] {
            if let Some(n) = o.slot[l.0 as usize].filter(|&n| o.kept[n].drops && !o.kept[n].hoisted) {
                mask.resize(o.kept.len().div_ceil(64), 0);
                mask[n / 64] |= 1 << (n % 64);
            }
        }
        mask
    }

    /// Decision 2: the owned locals of `mask` (a bit by local, none: empty)
    /// `what` (out of its scope, …) are not live: of the states the
    /// paths left, here; of the head of the loop, if a path keeps it, joined
    /// to the plane of the loop ([`Frame::leave`]), once by word.
    fn owned_left(&mut self, mask: &[u64], what: &'static str) -> R<()> {
        let (now, w) = (&self.owned.now, self.owned.exit.len());
        if let Some((j, live)) = mask.iter().enumerate().map(|(j, &m)| (j, now.p[j] & m)).find(|x| x.1 != 0) {
            let n = j * 64 + live.trailing_zeros() as usize;
            return self.owned_err(n, what, why(now.get(n), DEAD).unwrap_or_default());
        }
        let thru: Vec<u64> = mask.iter().enumerate().map(|(j, &m)| now.p[(PLANES - 1) * w + j] & m).collect();
        if let Some(l) = self.owned.loops.last_mut() {
            l.leave(&thru, (self.at, what));
        }
        Ok(())
    }

    /// R11: where the function returns (past the value of a `Return`, at the
    /// end of its body), reached, each `inout` parameter is live, and the
    /// other owned locals of a leaf to drop are not (decision 2).
    pub(super) fn owned_exit(&mut self) -> R<()> {
        let Some(f) = self.f else { return Ok(()) };
        for p in f.params.iter().filter(|p| p.mode == Mode::Inout) {
            if let Some(n) = self.owned_here(p.local) {
                self.require(n, LIVE, "given back `inout`")?;
            }
        }
        let exit = self.owned.exit.clone();
        if self.reach.dead { Ok(()) } else { self.owned_left(&exit, "left where the function returns") }
    }

    /// What the walk meets of the flow of control ([`Event`]), the reach
    /// stepped (`Reach`): the arms begin with the state before them, and
    /// past them the state is the union of those that end reached (and the
    /// one before, of arms that may be skipped); the arms of an `Exits` are
    /// walked in order, and past them the state is that of the last one
    /// ended reached and of the `Leave`s. A loop: [`V::owned_loop`].
    pub(super) fn owned_event(&mut self, e: Event) -> R<()> {
        let (o, r) = (&mut self.owned, &self.reach);
        if o.kept.is_empty() {
            return Ok(());
        }
        match e {
            Event::Arms { skip } => o.arms.push((o.now.clone(), None, skip)),
            Event::Arm => {
                if let Some((before, ..)) = o.arms.last() {
                    o.now.clone_from(before);
                }
            }
            Event::Armed => {
                if let Some((_, all, _)) = o.arms.last_mut().filter(|_| !r.was) {
                    join(all, &o.now);
                }
            }
            Event::Joined => {
                if let Some((before, all, skip)) = o.arms.pop() {
                    o.now = all.unwrap_or_else(|| before.clone());
                    if skip {
                        o.now.or(&before);
                    }
                }
            }
            Event::Exits => o.exits.push(Frame { mark: self.undo.len(), ..Frame::default() }),
            Event::Exited => {
                if let Some(Frame { out: Some(out), .. }) = o.exits.pop() {
                    match r.was {
                        true => o.now = out,
                        false => o.now.or(&out),
                    }
                }
            }
            Event::Stop => {}
            Event::Loop { .. } | Event::Body | Event::Looped | Event::Jump(_) => return self.owned_loop(e),
        }
        Ok(())
    }

    /// A loop and a jump. Entered, a loop keeps its entry, and in it each
    /// local keeps the head; past its condition, the state of the paths that
    /// leave by it is kept. A jump, the locals defined in what it leaves
    /// undefined (R10), goes to the `Exits` it leaves or, of a loop, to the
    /// innermost ([`route`]). Past a loop: [`V::owned_looped`].
    fn owned_loop(&mut self, e: Event) -> R<()> {
        let (o, was) = (&mut self.owned, self.reach.was);
        let (t, brk) = match e {
            Event::Loop { var, .. } => {
                let head = o.now.head();
                let entry = std::mem::replace(&mut o.now, head);
                o.loops.push(Frame { mark: self.undo.len(), entry, var, ..Frame::default() });
                return Ok(());
            }
            Event::Body => {
                if let Some(l) = o.loops.last_mut().filter(|_| self.reach.leaves()) {
                    l.cond = Some(o.now.clone());
                }
                return Ok(());
            }
            Event::Looped => return self.owned_looped(),
            Event::Jump(Jump::Break(t)) if !was => (Some(t), true),
            Event::Jump(Jump::Continue(t)) if !was => (Some(t), false),
            Event::Jump(Jump::Leave) if !was => (None, true),
            _ => return Ok(()),
        };
        let frame = match t {
            Some(t) => o.loops.get(t),
            None => o.exits.last(),
        };
        let Some(mark) = frame.map(|f| f.mark) else {
            return Err(self.err(Rule::V11, "a jump out of no loop or `Exits` walked"));
        };
        self.owned_left(&self.owned_scoped(mark), "left by a jump")?;
        let Owned { slot, kept, now, loops, exits, .. } = &mut self.owned;
        let mut st = now.clone();
        close(slot, kept, &mut st, &self.undo[mark..]);
        match (t, exits.last_mut()) {
            (Some(t), _) => route(loops, t, brk, st),
            (None, Some(x)) => join(&mut x.out, &st),
            (None, None) => {}
        }
        Ok(())
    }

    /// Past a loop: its head is its entry joined to the states left by the
    /// paths that end its body or `continue` it; the requirements sent to it
    /// are checked on that, at where they were sent from, and those of a
    /// head kept sent on to the loop around. The states past it and those of
    /// the jumps to a loop around are the head put in.
    fn owned_looped(&mut self) -> R<()> {
        let (o, was) = (&mut self.owned, self.reach.was);
        let Some(f) = o.loops.pop() else { return Ok(()) };
        let mut head = f.entry;
        for back in [(!was).then_some(&o.now), f.cont.as_ref()].into_iter().flatten() {
            head.or_left(back);
        }
        let w = head.p.len() / PLANES;
        if let Some((j, live)) = f.left.iter().enumerate().map(|(j, &m)| (j, head.p[j] & m)).find(|x| x.1 != 0) {
            let (n, (at, what)) = (j * 64 + live.trailing_zeros() as usize, f.left_at.unwrap_or_default());
            self.at = at;
            return self.owned_err(n, what, why(head.get(n) & !THRU, DEAD).unwrap_or_default());
        }
        if let (Some(l), Some(at)) = (o.loops.last_mut(), f.left_at) {
            let thru: Vec<u64> = f.left.iter().enumerate().map(|(j, &m)| head.p[(PLANES - 1) * w + j] & m).collect();
            l.leave(&thru, at);
        }
        for s in &f.sent {
            let h = head.get(s.n);
            let here = s.here | h & !THRU;
            if let Some(why) = why(s.here | h, s.allowed) {
                self.at = s.at;
                return self.owned_err(s.n, s.what, why);
            }
            if h & THRU != 0
                && let Some(l) = o.loops.last_mut()
            {
                l.send(Sent { here, ..*s });
            }
        }
        let mut out = f.out.map(|mut out| {
            out.put(&head);
            out
        });
        if let Some(mut cond) = f.cond {
            cond.put(&head);
            f.each.iter().for_each(|&n| cond.set(n, EACH));
            join(&mut out, &cond);
        }
        if let Some(out) = out {
            o.now = out;
        }
        for (t, brk, mut st) in f.outs {
            st.put(&head);
            route(&mut o.loops, t, brk, st);
        }
        Ok(())
    }
}
