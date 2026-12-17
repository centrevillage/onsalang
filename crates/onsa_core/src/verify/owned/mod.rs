//! V-11, its first part (W8-04 U3a1): the states an owned local may be in,
//! on the one walk of `scope.rs`, which says what it meets of the flow of
//! control ([`Event`]) and whether a path reaches the node (`Reach`).
//!
//! An owned local is of `LocalKind::Value`, of a type not Copy, and no
//! borrowed parameter (a `move` or an `inout` one is, live at the entry;
//! another is undefined there). Where a node is, each has the set of the
//! states it may be in: live, gone (moved or dropped), undefined (before its
//! `Let`, out of its scope), opaque (it holds no leaf to drop on the facts
//! of its tags, or past a condition of more than one atom it is not known
//! which: decision 3; it meets every requirement, which misses an error and rejects no
//! correct program; written, it is live again), each (its elements moved
//! or dropped by the turns of a `for`, decision 1: not live, whole), of a
//! tree (a path of it moved or dropped, U6-3: its parts in a [`Tree`]).
//! Past the arms of a node, the set is
//! the union of those of the paths that reach; where no path reaches,
//! nothing is required or changed. With the states go the facts of the tags
//! ([`Fact`]): an arm of a `Switch`, of an `If` of a test of a tag, a
//! payload read, each says what tags a place may hold.
//! - R1, R2: a read of an owned local is of a live one, and so is the root
//!   of a place: of a path written, named by an `Alias`, of a `Move`, a
//!   `Dup` or a `Drop` (of a path, which leaves it of a tree, but the
//!   `Drop` of an overwrite, `walk::overwritten`, which leaves it as it is);
//!   of a path read or of such a place, a root of a tree is too where no
//!   part of the path, above or under it, is gone.
//! - R3, R4: a `Move` and a `Drop(_, Sure)` of the whole are of a live one,
//!   a `Drop(_, IfLive)` of any; it is gone past them, but of a tree. R5:
//!   an `IfLive` is of a local whole. R6: the root of a `Move`, a `Dup` or
//!   a `Drop` is an owned local, not a borrowed parameter, an `Unowned` or
//!   an alias read through (of a Copy one, V-12 says); of an alias written
//!   through, the place it names is (resolved, R5 too), and a `Move` or a
//!   `Drop` through it is of an overwrite.
//! - R7, R8: a `Let` and an assignment of the whole of a local of a type
//!   that holds a leaf to drop ([`leaves`]) are of one not live, nor of a
//!   tree of a leaf to drop live (its value would be lost); past them, the
//!   local is live. One of a type of none
//!   (the state of a flow, an array of no `Buf`) is defined anew live, as
//!   nothing drops it.
//! - R9, R10: where a scope closes, and on a jump out of a loop or an
//!   `Exits`, the locals defined in it of a leaf to drop are not live, nor
//!   of a tree of a leaf to drop live (where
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
//!   the value of a block, an arm or a `Leave` there; [`V::owned_taking`]): the
//!   lowering moves it. The value of a `Let` of an `Unowned` and its tails
//!   are not taken (the bits of places); that of another `Let` is.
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
//! by loop, joined by word ([`Frame::leave`]). A path of a root that keeps
//! the head is used on its base (decision 6, [`V::based`]): the entry of
//! the first loop around that keeps none. Of a base whole, the head is
//! required live; of one of a tree, the loops to it are to leave the root
//! as it was ([`Frame::fix`]); a `drop if_live` of it requires of the head
//! no tree of a leaf live. The head has the facts of its entry of the roots
//! written nowhere in the loop (decision 3, [`written`]).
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

mod facts;
mod tree;
mod written;

use facts::Fact;
use tree::Tree;
pub(super) use written::wrote;

use super::scope::{Event, Jump};
use super::{R, Rule, V};
use crate::ir::*;
use crate::layout::DropKind;
use crate::paths::Path;
use crate::walk::{Child, Of, PlaceRole, Role};

const LIVE: u8 = 1;
const GONE: u8 = 2;
const UNDEF: u8 = 4;
const OPAQUE: u8 = 8;
/// Its elements moved or dropped, each by a turn of a `for` ([`Frame::each`]).
const EACH: u8 = 16;
/// A path of it moved or dropped: its parts are in its tree ([`Tree`]).
const PART: u8 = 32;
/// In a loop, a path keeps the state of its head: the last plane.
const THRU: u8 = 64;
const PLANES: usize = 7;
/// Not live (decision 2): of a scope that closes, a jump, an exit, a `Let`,
/// an assignment of the whole (opaque meets it too, and a tree of no leaf
/// to drop live, [`V::require_dead`]).
const DEAD: u8 = GONE | UNDEF | EACH;

/// The sets of states of the owned locals: plane `b` of the words holds the
/// bits of the state `1 << b`, a bit by local; and, carried with them (a
/// copy is O(1), a join of the same ones too), the facts of the tags of
/// their places ([`Fact`]) and the trees of those `PART` ([`Tree`]), each by
/// local in order.
#[derive(Clone, Default)]
struct St {
    p: Vec<u64>,
    facts: Rc<Vec<Rc<Fact>>>,
    trees: Rc<Vec<Tree>>,
}

impl St {
    fn get(&self, n: usize) -> u8 {
        let w = self.p.len() / PLANES;
        (0..PLANES).filter(|b| self.p[b * w + n / 64] >> (n % 64) & 1 == 1).fold(0, |s, b| s | 1 << b)
    }

    /// The local `n` of the states `s`: not `PART`, of no tree; gone or
    /// undefined, of no fact (W8-04 U6-3).
    fn set(&mut self, n: usize, s: u8) {
        let (w, bit) = (self.p.len() / PLANES, 1u64 << (n % 64));
        for b in 0..PLANES {
            let word = &mut self.p[b * w + n / 64];
            *word = if s >> b & 1 == 1 { *word | bit } else { *word & !bit };
        }
        if s & PART == 0 && self.tree(n).is_some() {
            Rc::make_mut(&mut self.trees).retain(|t| t.n != n);
        }
        if s & !(GONE | UNDEF) == 0 {
            self.forget(n);
        }
    }

    /// The local `n` written (whole, on a path, `inout`, through an alias,
    /// decision 3): its facts are cleared, and opaque, it is live again (a
    /// variant it holds may hold a leaf now).
    fn wrote(&mut self, n: usize) {
        self.forget(n);
        let s = self.get(n);
        if s & OPAQUE != 0 {
            self.set(n, s & !OPAQUE | LIVE);
        }
    }

    /// The facts of the local `n` cleared.
    fn forget(&mut self, n: usize) {
        let from = self.facts.partition_point(|f| f.n < n);
        if self.facts.get(from).is_some_and(|f| f.n == n) {
            Rc::make_mut(&mut self.facts).retain(|f| f.n != n);
        }
    }

    fn tree(&self, n: usize) -> Option<&Tree> {
        self.trees.binary_search_by_key(&n, |t| t.n).ok().map(|i| &self.trees[i])
    }

    /// The tree `t` of its local, in place of the one there.
    fn put_tree(&mut self, t: Tree) {
        let trees = Rc::make_mut(&mut self.trees);
        match trees.binary_search_by_key(&t.n, |x| x.n) {
            Ok(i) => trees[i] = t,
            Err(i) => trees.insert(i, t),
        }
    }

    /// Of `o`, the trees joined, a tree of a local in one alone kept.
    fn or_trees(&mut self, o: &St, of: impl Fn(&Tree) -> bool) {
        if Rc::ptr_eq(&self.trees, &o.trees) {
            return;
        }
        for t in o.trees.iter().filter(|t| of(t)) {
            let mut t = t.clone();
            if let Some(h) = self.tree(t.n) {
                t.or(h);
            }
            self.put_tree(t);
        }
    }

    /// `o` joined: the states, the trees; a fact of a place is kept of
    /// those both have, of their tags (by local in order, O(F) of F facts).
    fn or(&mut self, o: &St) {
        self.p.iter_mut().zip(&o.p).for_each(|(a, b)| *a |= b);
        self.or_trees(o, |_| true);
        if Rc::ptr_eq(&self.facts, &o.facts) {
            return;
        }
        let (mut kept, mut j) = (Vec::new(), 0);
        for f in self.facts.iter() {
            j += o.facts[j..].partition_point(|g| g.n < f.n);
            let Some(g) = o.facts[j..].iter().take_while(|g| g.n == f.n).find(|g| g.steps == f.steps) else { continue };
            if f.tags == g.tags {
                kept.push(f.clone());
                continue;
            }
            let mut f = Fact::clone(f);
            f.tags.extend(&g.tags);
            f.tags.sort_unstable();
            f.tags.dedup();
            if f.tags.len() < f.all {
                kept.push(Rc::new(f));
            }
        }
        self.facts = Rc::new(kept);
    }

    /// The head of a loop, of the size of `self`: each local keeps it; of
    /// the facts of `self`, those of the locals not `written` in the loop
    /// (a bit by local, [`written::in_loops`]; decision 3).
    fn head(&self, written: &[u64]) -> St {
        let mut s = St { p: vec![0; self.p.len()], ..St::default() };
        let w = s.p.len() / PLANES;
        s.p[(PLANES - 1) * w..].fill(!0);
        let kept = |f: &&Rc<Fact>| written[f.n / 64] >> (f.n % 64) & 1 == 0;
        s.facts = match self.facts.iter().all(|f| kept(&f)) {
            true => self.facts.clone(),
            false => Rc::new(self.facts.iter().filter(kept).cloned().collect()),
        };
        s
    }

    /// Of `o`, the states its paths left (not `THRU`), joined, and their trees.
    fn or_left(&mut self, o: &St) {
        let w = self.p.len() / PLANES;
        self.p[..(PLANES - 1) * w].iter_mut().zip(&o.p).for_each(|(a, b)| *a |= b);
        self.or_trees(o, |_| true);
    }

    /// The head `h` of the loop put in: a path that keeps it has its states
    /// and trees (the facts, of the paths in the loop, kept).
    fn put(&mut self, h: &St) {
        let thru: Vec<usize> = h.trees.iter().map(|t| t.n).filter(|&n| self.get(n) & THRU != 0).collect();
        self.or_trees(h, |t| thru.contains(&t.n));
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
    Some(match (bad & (GONE | EACH | PART) != 0, bad & UNDEF != 0, all) {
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
/// The locals whose turns are to leave them as they were ([`Frame::fix`]).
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
    fixed: Vec<(usize, Option<Span>, &'static str)>,
}

impl Frame {
    /// The requirement `s` sent to this loop, once by local and requirement.
    fn send(&mut self, s: Sent) {
        if self.seen.insert((s.n, s.allowed)) {
            self.sent.push(s);
        }
    }

    /// Decision 6: the owned local `n`, a path of which is `what` at `at` on
    /// the tree of the base (the entry of this loop or of one around), is
    /// left by the paths back to the head as it was (of them, `THRU`),
    /// once by local (`seen` of no requirement).
    fn fix(&mut self, n: usize, at: Option<Span>, what: &'static str) {
        if self.seen.insert((n, 0)) {
            self.fixed.push((n, at, what));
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
    /// The chain of a place read walked ([`V::owned_elem`]): the address of
    /// its bottom, of a local, and the path its outermost link reads.
    chain: Option<Rc<(usize, Path)>>,
    /// R13: whether the value of the node walked is taken where it goes
    /// ([`V::owned_taking`]); of the value of the body, it is.
    pub(super) taking: bool,
    /// R13: by `Exits` around, the innermost last, whether its value is
    /// taken where it goes, as that of a `Leave` of it is.
    leaves_taking: Vec<bool>,
    /// By loop, the locals written in it ([`written::in_loops`]), made at the first.
    written: Option<Vec<(usize, Vec<u64>)>>,
}

impl Owned {
    /// The owned locals of `f`, in the states of its entry, of the table
    /// of the types that hold a leaf to drop ([`leaves`]).
    pub(super) fn of(f: &FnDef, m: &Module, leaves: &Rc<[bool]>) -> Owned {
        let mut mode = vec![None; f.locals.len()];
        for p in &f.params {
            mode[p.local.0 as usize] = Some(p.mode);
        }
        // Live at the entry, as a parameter: the local of the result made field by field.
        let fields = f.ret_local.filter(|r| r.by == ResultBy::Fields).map(|r| r.local);
        let entry = |l: LocalId| mode[l.0 as usize].is_some() || fields == Some(l);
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
        o.now = St { p: vec![0; o.kept.len().div_ceil(64) * PLANES], ..St::default() };
        let mut exit = vec![0; o.kept.len().div_ceil(64)];
        for (n, k) in o.kept.iter().enumerate() {
            o.now.set(n, if entry(k.local) { LIVE } else { UNDEF });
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

impl V<'_> {
    /// The number of `l`, if it is owned and a path reaches the node.
    fn owned_here(&self, l: LocalId) -> Option<usize> {
        self.owned.slot.get(l.0 as usize).copied().flatten().filter(|_| !self.reach.dead)
    }

    /// The owned local of number `n`, `what` (read, moved, …), is in a state
    /// of `allowed`, or opaque: of the states the paths left, here; of the
    /// head of the loop, if a path keeps it, sent to the loop.
    fn require(&mut self, n: usize, allowed: u8, what: &'static str) -> R<()> {
        self.require_as(n, self.owned.now.get(n), allowed, what)
    }

    /// [`V::require`] of the states `s` of `n` as the use sees them: of a
    /// tree read ([`V::dead_seen`]); of the head, as [`V::head_seen`].
    fn require_as(&mut self, n: usize, s: u8, allowed: u8, what: &'static str) -> R<()> {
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

    /// The local `l` read by `e`, the bottom of the chain of a path read
    /// ([`Owned::chain`]) or whole. R1: it is of a live one; of a path, as
    /// a use of it sees it ([`V::owned_path`]). R13: where a path reaches
    /// and the value is taken ([`Owned::taking`]), no owned local nor
    /// `Unowned` is read bare: the lowering moves it.
    pub(super) fn owned_read(&mut self, e: &Expr, l: LocalId) -> R<()> {
        let n = self.owned_here(l);
        let unowned = self.f.is_some_and(|f| f.locals[l.0 as usize].kind == LocalKind::Unowned) && !self.reach.dead;
        if self.owned.taking && (n.is_some() || unowned) {
            let name = self.f.map_or("", |f| &f.locals[l.0 as usize].name);
            return Err(self.err(Rule::V11, format!("the local `{name}` read bare where its value is taken")));
        }
        let live = if self.owned.elem == Some(l) { LIVE | EACH } else { LIVE };
        let Some(n) = n else { return Ok(()) };
        let at = std::ptr::from_ref(e) as usize;
        match self.owned.chain.clone().filter(|c| c.0 == at && c.1.root == l && !c.1.steps.is_empty()) {
            Some(c) => self.owned_path(n, &c.1.steps, live, "read"),
            None => self.require(n, live, "read"),
        }
    }

    /// Before the children of `e`: of an element of the variable of a `for`
    /// around (`xs[__i]`), its root read may be `EACH` (decision 1); of the
    /// outermost link of a chain of a place read, its path is read
    /// ([`Owned::chain`]); those before given back ([`V::owned_unelem`]).
    pub(super) fn owned_elem(&mut self, e: &Expr) -> (Option<LocalId>, Option<Rc<(usize, Path)>>) {
        let mut chain = self.owned.chain.clone();
        if !self.owned.kept.is_empty() && crate::paths::link(e).is_some() {
            let mut bottom = e;
            while let Some(b) = crate::paths::base(bottom) {
                bottom = b;
            }
            let at = std::ptr::from_ref(bottom) as usize;
            if chain.as_ref().is_none_or(|c| c.0 != at) {
                // Of an alias of a `Pick`, a union: its root is no owned local read.
                chain = Path::of_expr(self.aliases, e).and_then(Path::one).map(|p| Rc::new((at, p)));
            }
        }
        (self.owned_elem_of(e), std::mem::replace(&mut self.owned.chain, chain))
    }

    /// Past the children of `e`, those of [`V::owned_elem`] before them.
    pub(super) fn owned_unelem(&mut self, (elem, chain): (Option<LocalId>, Option<Rc<(usize, Path)>>)) {
        (self.owned.elem, self.owned.chain) = (elem, chain);
    }

    fn owned_elem_of(&mut self, e: &Expr) -> Option<LocalId> {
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
                Place::Pick { .. } => return None,
            }
        };
        let ExprKind::Local(v) = index.kind else { return None };
        self.owned.loops.iter().rposition(|l| l.var == Some(v))
    }

    /// R13: before child `c` of `of`, whether its value is taken where it
    /// goes, set; the one before given back. A `move` argument and a value
    /// stored (`Role::Dest`) are taken, but the value of a `Let` of an
    /// `Unowned` (the bits of places); the value of a block of an expression
    /// (an arm, a block expression) and of a `Leave` goes where the
    /// expression's does, of its `Exits` ([`Owned::leaves_taking`]).
    pub(super) fn owned_taking(&mut self, of: Of<'_>, c: &Child<'_>) -> bool {
        let unowned = |l: LocalId| self.f.is_some_and(|f| f.locals[l.0 as usize].kind == LocalKind::Unowned);
        let taking = match *c {
            Child::Expr(_, _, Role::Consume) => true,
            Child::Expr(_, _, Role::Dest) => match of {
                Of::Stmt(Stmt { kind: StmtKind::Let(l, _), .. }) => !unowned(*l),
                Of::Stmt(Stmt { kind: StmtKind::Leave(_), .. }) => self.owned.leaves_taking.last() != Some(&false),
                _ => true,
            },
            Child::Block(..) => self.owned.taking && matches!(of, Of::Expr(_)),
            Child::Expr(..) | Child::Place(..) => false,
        };
        std::mem::replace(&mut self.owned.taking, taking)
    }

    /// The outermost place `p`, used as `role` by `of`, walked: R5, R6, of
    /// the place an alias written through names (resolved) where it is
    /// taken, of a `Drop` of an overwrite alone moved or dropped through it
    /// (decision 4: the interpreter parts no root through an alias); the
    /// root of a path is live, or of a tree its part none gone above or
    /// under it (R2, [`V::owned_path`], of a root that keeps the head of a
    /// loop on its base: decision 6), which a `Move` or a `Drop` of the
    /// path makes ([`V::owned_parted`]), but the `Drop` of an overwrite
    /// ([`Owned::pair`]), which leaves it as it is; of an element of the
    /// variable of a `for` around ([`V::owned_each`]), live or `EACH`, which
    /// a `Move` or a `Drop` leaves `EACH`; R3, R4 of the whole, which a tree
    /// is not, but to a `drop if_live`, which leaves the tree (decision 5;
    /// of the head, it requires no tree of a leaf live: decision 6);
    /// R8, an assignment of the whole is of one not live ([`V::require_dead`]),
    /// and makes it live (its facts cleared past it, [`V::owned_writes`]); a
    /// payload on the path is a fact of its tag ([`V::owned_implied`]).
    pub(super) fn owned_place(&mut self, of: Of<'_>, p: &Place, role: PlaceRole) -> R<()> {
        let takes = matches!(role, PlaceRole::Move | PlaceRole::Dup | PlaceRole::Drop);
        let resolved =
            (takes && self.alias_kind(p.root()) == Some(true)).then(|| crate::alias::resolve(self.aliases, p));
        let alias = p.root();
        let p = resolved.as_ref().unwrap_or(p);
        let (root, whole) = (p.root(), matches!(p, Place::Local(_)));
        let if_live = matches!(of, Of::Stmt(Stmt { kind: StmtKind::Drop { when: DropWhen::IfLive, .. }, .. }));
        if if_live && !whole {
            return Err(self.err(Rule::V11, "a `drop if_live` of a path, not of a local whole"));
        }
        let what = match role {
            PlaceRole::Write => "the root of a write",
            PlaceRole::Alias => "named by an alias",
            PlaceRole::RefOf => "addressed",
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
        if resolved.is_some() && matches!(role, PlaceRole::Move | PlaceRole::Drop) && !self.owned.pair {
            let name = &f.locals[alias.0 as usize].name;
            return Err(self.err(Rule::V11, format!("the alias `{name}` {what} through, not of an overwrite")));
        }
        if whole && matches!(role, PlaceRole::Write) && l.kind == LocalKind::Unowned {
            return Err(self.err(Rule::V11, format!("the local `{}` that owns nothing is assigned whole", l.name)));
        }
        let Some(n) = self.owned_here(root) else { return Ok(()) };
        if let Place::Pick { .. } = p {
            return self.owned_pick(n, p, role, what);
        }
        // Of a place of an owned root, no `Pick`: one path.
        let paths = Path::of_place(self.aliases, p);
        let Some(path) = Path::one(paths) else { return Err(self.err(Rule::V11, "a place of more than one path")) };
        let each = self.owned_each(p);
        match (whole, role) {
            (true, PlaceRole::Write) if self.owned.kept[n].drops => self.require_dead(n, "assigned whole")?,
            (true, PlaceRole::Write) => {}
            (true, PlaceRole::Drop) if if_live => {
                let (s, at) = (self.owned.now.get(n), self.at);
                if let Some(l) = self.owned.loops.last_mut().filter(|_| s & THRU != 0) {
                    let here = s & !(THRU | PART);
                    l.send(Sent { n, allowed: LIVE | DEAD | OPAQUE, what: "dropped if live", at, here });
                }
            }
            (true, _) => self.require(n, LIVE, what)?,
            (false, _) => self.owned_path(n, &path.steps, if each.is_some() { LIVE | EACH } else { LIVE }, what)?,
        }
        let s = self.owned.now.get(n);
        let next = match (whole, role) {
            (true, PlaceRole::Write) => LIVE,
            (true, PlaceRole::Drop) if if_live => s & PART | if s & !PART != 0 { GONE } else { 0 },
            (true, PlaceRole::Move | PlaceRole::Drop) => GONE,
            (false, PlaceRole::Drop) if self.owned.pair => return Ok(()),
            (false, PlaceRole::Move | PlaceRole::Drop) => self.owned_parted(n, each, &path.steps, what)?,
            _ => s,
        };
        self.owned.now.set(n, next);
        if role != PlaceRole::Write {
            self.owned_implied(&path);
        }
        Ok(())
    }

    /// Of a `Pick` (V-35) of the owned root `n` used as `role`: each alt is
    /// required as a path is; a `Move` or a `Drop` of it leaves the root
    /// opaque, as which alt is gone is not known (its facts of no path).
    fn owned_pick(&mut self, n: usize, p: &Place, role: PlaceRole, what: &'static str) -> R<()> {
        for path in Path::of_place(self.aliases, p) {
            self.owned_path(n, &path.steps, LIVE, what)?;
        }
        if matches!(role, PlaceRole::Move | PlaceRole::Drop) {
            let s = self.owned.now.get(n);
            self.owned.now.set(n, s & !(LIVE | THRU | PART) | OPAQUE);
        }
        Ok(())
    }

    /// The `Let` of `l` of the value `e`, walked: R12 of an `Unowned`; R7,
    /// of an owned local of a leaf to drop, one not live; past it, the
    /// local is live (its facts cleared, [`V::owned_writes`]).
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
            self.require_dead(n, "defined by a `let`")?;
        }
        self.owned.now.set(n, LIVE);
        Ok(())
    }

    /// Of the statement walked, whether it is the `Drop` of an overwrite
    /// ([`Owned::pair`]), set; the one before given back.
    pub(super) fn owned_pair(&mut self, pair: bool) -> bool {
        std::mem::replace(&mut self.owned.pair, pair)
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
        if let Some(n) = self.leaked(now, mask) {
            return self.owned_err(n, what, why(self.dead_seen(now, n), DEAD).unwrap_or_default());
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
        match e {
            Event::Exits => o.leaves_taking.push(o.taking),
            Event::Exited => drop(o.leaves_taking.pop()),
            _ => {}
        }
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
            Event::Loop { var, at, .. } => {
                if o.written.is_none()
                    && let Some(body) = self.f.and_then(|f| f.body.as_ref())
                {
                    o.written = Some(written::in_loops(body, self.aliases, &o.slot, o.exit.len()));
                }
                let loops = o.written.as_deref().unwrap_or_default();
                let Ok(i) = loops.binary_search_by_key(&at, |l| l.0) else {
                    return Err(self.err(Rule::V11, "a loop walked that the scan of the writes did not meet"));
                };
                let head = o.now.head(&loops[i].1);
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
    /// paths that end its body or `continue` it, of which those fixed are
    /// `THRU` ([`Frame::fix`]); the requirements sent to it are checked on
    /// that, at where they were sent from, and those of a head kept sent on
    /// to the loop around. The states past it and those of
    /// the jumps to a loop around are the head put in.
    fn owned_looped(&mut self) -> R<()> {
        let (o, was) = (&mut self.owned, self.reach.was);
        let Some(f) = o.loops.pop() else { return Ok(()) };
        let mut head = f.entry;
        let backs = [(!was).then_some(&o.now), f.cont.as_ref()];
        backs.iter().flatten().for_each(|back| head.or_left(back));
        let fixed = f.fixed.iter().find(|x| backs.iter().flatten().any(|b| b.get(x.0) & !THRU != 0));
        if let Some(&(n, at, what)) = fixed {
            self.at = at;
            return self.owned_err(n, what, "on the parts of the entry of a loop, which a turn changes");
        }
        let w = head.p.len() / PLANES;
        if let Some(n) = self.leaked(&head, &f.left) {
            let (at, what) = f.left_at.unwrap_or_default();
            self.at = at;
            return self.owned_err(n, what, why(self.dead_seen(&head, n) & !THRU, DEAD).unwrap_or_default());
        }
        let o = &mut self.owned;
        if let (Some(l), Some(at)) = (o.loops.last_mut(), f.left_at) {
            let thru: Vec<u64> = f.left.iter().enumerate().map(|(j, &m)| head.p[(PLANES - 1) * w + j] & m).collect();
            l.leave(&thru, at);
        }
        for s in &f.sent {
            let h = self.head_seen(&head, s.n, s.allowed);
            let here = s.here | h & !THRU;
            if let Some(why) = why(s.here | h, s.allowed) {
                self.at = s.at;
                return self.owned_err(s.n, s.what, why);
            }
            if h & THRU != 0
                && let Some(l) = self.owned.loops.last_mut()
            {
                l.send(Sent { here, ..*s });
            }
        }
        let o = &mut self.owned;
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
