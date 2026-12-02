//! V-11, its first part (W8-04 U3a1): the states an owned local may be in,
//! on the one walk of `scope.rs`, which says what it meets of the flow of
//! control ([`Event`]) and whether a path reaches the node (`Reach`).
//!
//! An owned local is of `LocalKind::Value`, of a type not Copy, and no
//! borrowed parameter (a `move` or an `inout` one is, live at the entry;
//! another is undefined there). Where a node is, each has the set of the
//! states it may be in: live, gone (moved or dropped), undefined (before its
//! `Let`, out of its scope), opaque (a path of it moved or dropped: U6 reads
//! the parts; till then, it meets every requirement, which misses an error
//! and rejects no correct program). Past the arms of a node, the set is the
//! union of those of the paths that reach; where no path reaches, nothing
//! is required or changed.
//! - R1, R2: a read of an owned local is of a live one, and so is the root
//!   of a place: of a path written, named by an `Alias`, of a `Move`, a
//!   `Dup` or a `Drop` (of a path, which leaves the root opaque).
//! - R3, R4: a `Move` and a `Drop(_, Sure)` of the whole are of a live one,
//!   a `Drop(_, IfLive)` of any; it is gone past them. R5: an `IfLive` is
//!   of a local whole. R6: the root of a `Move`, a `Dup` or a `Drop` is an
//!   owned local, not a borrowed parameter, an `Unowned` or an alias read
//!   through (of a Copy one, V-12 says); of an alias written through, the
//!   place it names is (resolved, R5 too).
//! - R7: a `Let` of a local of a type with a kind of drop is of one not
//!   live (its value would be lost); past it, and past an assignment of the
//!   whole (R8), the local is live. One of a type of no kind of drop (the
//!   state of a flow) is defined anew live, as nothing drops it.
//! - R9, R10: where a scope closes, and on a jump out of a loop or an
//!   `Exits`, the locals defined in it are undefined, but a `hoisted` one of
//!   a kind of drop (dropped out of its scope, U4).
//! - R11: an `inout` parameter is live where the function returns.
//! - R12: an `Unowned` is of a type not Copy (so no variable of a `for`)
//!   and no parameter, and the value of its `Let` is of places
//!   (`owns::reads_places`, the tails the lowering names).
//! - R13: where a path reaches, an owned local and an `Unowned` are read
//!   bare nowhere a value is taken (a `move` argument, a value stored, and
//!   the value of a block or an arm there; [`V::owned_taking`]): the
//!   lowering moves it. The value of a `Let` of an `Unowned` and its tails
//!   are not taken (the bits of places); that of another `Let` is.
//!
//! Left to later units, each at one condition here or a place to add one:
//! the requirement of R8, an assignment of the whole to a local not live
//! ([`V::owned_place`]), with the parts, the leaks, the tags and the
//! elements (U6: an owned `for` or `match` leaves the root live on a path
//! that took nothing, W8-04 U5's decision 2).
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
//! around it. Opaque meets every requirement there too. U6, which reads the
//! parts, requires of a path of a root that keeps the head a head live, and
//! rejects a join of parts and a head.
//!
//! The states are planes of bits, one plane by state and one bit by owned
//! local: a copy, a union or a head put in is O(⌈T/64⌉) of T owned locals,
//! at each arm, loop and jump; a node is O(1), and a requirement sent is
//! checked once by loop it is sent past. A function with no owned local
//! keeps no state (the checks of the forms alone run: R5, R6, R12).

use std::collections::HashSet;

use onsa_diag::Span;

use super::scope::{Event, Jump};
use super::{R, Rule, V};
use crate::ir::*;
use crate::layout::DropKind;
use crate::walk::{Child, Of, PlaceRole, Role};

const LIVE: u8 = 1;
const GONE: u8 = 2;
const UNDEF: u8 = 4;
const OPAQUE: u8 = 8;
/// In a loop, a path keeps the state of its head: the last plane.
const THRU: u8 = 16;
const PLANES: usize = 5;

/// The sets of states of the owned locals: plane `b` of the words holds the
/// bits of the state `1 << b`, a bit by local.
#[derive(Clone, Default)]
struct St(Vec<u64>);

impl St {
    fn get(&self, n: usize) -> u8 {
        let w = self.0.len() / PLANES;
        (0..PLANES).filter(|b| self.0[b * w + n / 64] >> (n % 64) & 1 == 1).fold(0, |s, b| s | 1 << b)
    }

    fn set(&mut self, n: usize, s: u8) {
        let (w, bit) = (self.0.len() / PLANES, 1u64 << (n % 64));
        for b in 0..PLANES {
            let word = &mut self.0[b * w + n / 64];
            *word = if s >> b & 1 == 1 { *word | bit } else { *word & !bit };
        }
    }

    fn or(&mut self, o: &St) {
        self.0.iter_mut().zip(&o.0).for_each(|(a, b)| *a |= b);
    }

    /// The head of a loop, of the size of `self`: each local keeps it.
    fn head(&self) -> St {
        let mut s = St(vec![0; self.0.len()]);
        let w = s.0.len() / PLANES;
        s.0[(PLANES - 1) * w..].fill(!0);
        s
    }

    /// Of `o`, the states its paths left (not `THRU`), joined.
    fn or_left(&mut self, o: &St) {
        let w = self.0.len() / PLANES;
        self.0[..(PLANES - 1) * w].iter_mut().zip(&o.0).for_each(|(a, b)| *a |= b);
    }

    /// The head `h` of the loop put in: a path that keeps it has its states.
    fn put(&mut self, h: &St) {
        let w = self.0.len() / PLANES;
        for j in 0..w {
            let thru = self.0[(PLANES - 1) * w + j];
            for b in 0..PLANES {
                let word = &mut self.0[b * w + j];
                *word = if b == PLANES - 1 { thru & h.0[b * w + j] } else { *word | thru & h.0[b * w + j] };
            }
        }
    }
}

/// Why the states `s` are not all in `allowed`; `None`: they are, or
/// opaque, or of the head of a loop (`THRU`, what it is required of).
fn why(s: u8, allowed: u8) -> Option<&'static str> {
    let bad = s & !allowed & !OPAQUE & !THRU;
    let all = s & !bad & !OPAQUE == 0;
    Some(match (bad & GONE != 0, bad & UNDEF != 0, all) {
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

/// An owned local: its id, whether its type has a kind of drop, whether it is `hoisted`.
#[derive(Clone, Copy)]
struct Kept {
    local: LocalId,
    drops: bool,
    hoisted: bool,
}

/// A loop or an `Exits` around the node: the mark of `V::undo` before it,
/// and the union of the paths that leave it (of a loop, by its condition
/// and its `break`s; of an `Exits`, by its `Leave`s). Of a loop, in which
/// the states are effects on its head: the states of its entry, of the
/// paths that `continue` it, those of the jumps to a loop around it (its
/// number, a `break`, the union of their states), and the requirements on
/// its head.
#[derive(Default)]
struct Frame {
    mark: usize,
    out: Option<St>,
    entry: St,
    cont: Option<St>,
    outs: Vec<(usize, bool, St)>,
    sent: Vec<Sent>,
    seen: HashSet<(usize, u8)>,
}

impl Frame {
    /// The requirement `s` sent to this loop, once by local and requirement.
    fn send(&mut self, s: Sent) {
        if self.seen.insert((s.n, s.allowed)) {
            self.sent.push(s);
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
    /// R13: whether the value of the node walked is taken where it goes
    /// ([`V::owned_taking`]); of the value of the body, it is.
    pub(super) taking: bool,
}

impl Owned {
    /// The owned locals of `f`, in the states of its entry.
    pub(super) fn of(f: &FnDef, m: &Module) -> Owned {
        let mut mode = vec![None; f.locals.len()];
        for p in &f.params {
            mode[p.local.0 as usize] = Some(p.mode);
        }
        let mut o = Owned { taking: true, ..Owned::default() };
        for (i, l) in f.locals.iter().enumerate() {
            let facts = m.facts(l.ty);
            let owned = l.kind == LocalKind::Value && !facts.copy && mode[i] != Some(Mode::Borrow);
            o.slot.push(owned.then_some(o.kept.len()));
            if owned {
                let local = LocalId(i as u32);
                o.kept.push(Kept { local, drops: facts.drop != DropKind::None, hoisted: f.hoisted.contains(&local) });
            }
        }
        o.now = St(vec![0; o.kept.len().div_ceil(64) * PLANES]);
        for (n, k) in o.kept.iter().enumerate() {
            o.now.set(n, if mode[k.local.0 as usize].is_some() { LIVE } else { UNDEF });
        }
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
        n.map_or(Ok(()), |n| self.require(n, LIVE, "read"))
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
    /// it leaves opaque; R3, R4 of the whole; R8, an assignment of the whole
    /// makes it live (its requirement: U6).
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
        let Some(n) = self.owned_here(root) else { return Ok(()) };
        let next = match (whole, role) {
            (true, PlaceRole::Write) => LIVE,
            (true, PlaceRole::Drop) if if_live => GONE,
            (true, PlaceRole::Move | PlaceRole::Drop) => self.require(n, LIVE, what).map(|()| GONE)?,
            (false, PlaceRole::Move | PlaceRole::Drop) => self.require(n, LIVE, what).map(|()| OPAQUE)?,
            _ => return self.require(n, LIVE, what),
        };
        self.owned.now.set(n, next);
        Ok(())
    }

    /// The `Let` of `l` of the value `e`, walked: R12 of an `Unowned`; R7,
    /// of an owned local of a kind of drop, one not live;
    /// past it, the local is live.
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
            self.require(n, GONE | UNDEF, "defined by a `let`")?;
        }
        self.owned.now.set(n, LIVE);
        Ok(())
    }

    /// R9: where a scope closes, its locals defined since `mark` of `V::undo` are undefined.
    pub(super) fn owned_closed(&mut self, mark: usize) {
        let o = &mut self.owned;
        if !o.kept.is_empty() {
            close(&o.slot, &o.kept, &mut o.now, &self.undo[mark..]);
        }
    }

    /// R11: where the function returns (past the value of a `Return`, at the
    /// end of its body), reached, each `inout` parameter is live.
    pub(super) fn owned_exit(&mut self) -> R<()> {
        let Some(f) = self.f else { return Ok(()) };
        for p in f.params.iter().filter(|p| p.mode == Mode::Inout) {
            if let Some(n) = self.owned_here(p.local) {
                self.require(n, LIVE, "given back `inout`")?;
            }
        }
        Ok(())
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
        let (Owned { slot, kept, now, loops, exits, .. }, r) = (&mut self.owned, &self.reach);
        let (t, brk) = match e {
            Event::Loop { .. } => {
                let entry = std::mem::replace(now, now.head());
                loops.push(Frame { mark: self.undo.len(), entry, ..Frame::default() });
                return Ok(());
            }
            Event::Body => {
                if let Some(l) = loops.last_mut().filter(|_| r.leaves()) {
                    join(&mut l.out, now);
                }
                return Ok(());
            }
            Event::Looped => return self.owned_looped(),
            Event::Jump(Jump::Break(t)) if !r.was => (Some(t), true),
            Event::Jump(Jump::Continue(t)) if !r.was => (Some(t), false),
            Event::Jump(Jump::Leave) if !r.was => (None, true),
            _ => return Ok(()),
        };
        let frame = match t {
            Some(t) => loops.get(t),
            None => exits.last(),
        };
        let Some(mark) = frame.map(|f| f.mark) else {
            return Err(self.err(Rule::V11, "a jump out of no loop or `Exits` walked"));
        };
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
        if let Some(mut out) = f.out {
            out.put(&head);
            o.now = out;
        }
        for (t, brk, mut st) in f.outs {
            st.put(&head);
            route(&mut o.loops, t, brk, st);
        }
        Ok(())
    }
}
