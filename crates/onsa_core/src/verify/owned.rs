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
//!   owned local, not a borrowed parameter, an `Unowned` or an alias (of a
//!   Copy one, V-12 says).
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
//!
//! Left to later units, each at one condition here or a place to add one:
//! R7 of a `hoisted` local (U4, which drops it: [`V::owned_let`]); the
//! requirement of R8, an assignment of the whole to a local not live (U5,
//! which drops it first: [`V::owned_place`]); R13, a bare read of an owned
//! local where a value is taken (U3, which moves it); the parts, the leaks,
//! the tags and the elements (U6). A loop is seen in its first turn
//! (U3a2 makes its summary): its head is its entry, and past it the states
//! are those of the paths that leave by its condition (not the literal
//! `true`) or by a `break` of it (of one past the body of a loop in it too);
//! a `continue` goes to its head, not seen. That misses the errors of a
//! later turn and rejects no correct program: a set of the first turn is in
//! the set of every turn, and each requirement is that the set be in one.
//!
//! The states are planes of bits, one plane by state and one bit by owned
//! local: a copy or a union is O(⌈T/64⌉) of T owned locals, at each arm,
//! loop and jump; a node is O(1). A function with no owned local keeps no
//! state (the checks of the forms alone run: R5, R6, R12).

use super::scope::{Event, Jump};
use super::{R, Rule, V};
use crate::ir::*;
use crate::layout::DropKind;
use crate::walk::{Of, PlaceRole};

const LIVE: u8 = 1;
const GONE: u8 = 2;
const UNDEF: u8 = 4;
const OPAQUE: u8 = 8;
const PLANES: usize = 4;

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
/// and its `break`s; of an `Exits`, by its `Leave`s).
struct Frame {
    mark: usize,
    out: Option<St>,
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
}

impl Owned {
    /// The owned locals of `f`, in the states of its entry.
    pub(super) fn of(f: &FnDef, m: &Module) -> Owned {
        let mut mode = vec![None; f.locals.len()];
        for p in &f.params {
            mode[p.local.0 as usize] = Some(p.mode);
        }
        let mut o = Owned::default();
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
    /// of `allowed`, or opaque.
    fn require(&self, n: usize, allowed: u8, what: &str) -> R<()> {
        let s = self.owned.now.get(n);
        let bad = s & !allowed & !OPAQUE;
        if bad == 0 {
            return Ok(());
        }
        let why = match (bad & GONE != 0, bad & UNDEF != 0, s & !bad & !OPAQUE == 0) {
            (true, _, true) => "after a move or a drop",
            (true, _, false) => "where a path may have moved or dropped it",
            (false, true, true) => "before its definition",
            (false, true, false) => "where a path may leave it undefined",
            (false, false, true) => "while it is live",
            (false, false, false) => "where a path may leave it live",
        };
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

    /// R1: a read of an owned local is of a live one.
    pub(super) fn owned_read(&self, l: LocalId) -> R<()> {
        self.owned_here(l).map_or(Ok(()), |n| self.require(n, LIVE, "read"))
    }

    /// The outermost place `p`, used as `role` by `of`, walked: R5, R6; the
    /// root of a path is live (R2), which a `Move` or a `Drop` of it leaves
    /// opaque; R3, R4 of the whole; R8, an assignment of the whole makes it
    /// live (its requirement: U5).
    pub(super) fn owned_place(&mut self, of: Of<'_>, p: &Place, role: PlaceRole) -> R<()> {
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
        let takes = matches!(role, PlaceRole::Move | PlaceRole::Dup | PlaceRole::Drop);
        if takes && !copy && self.owned.slot[root.0 as usize].is_none() {
            let msg =
                format!("the local `{}` {what} owns no value (a borrowed parameter, an `Unowned`, an alias)", l.name);
            return Err(self.err(Rule::V11, msg));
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
    /// of an owned local of a kind of drop not `hoisted` (U4), one not live;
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
        if k.drops && !k.hoisted {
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
    pub(super) fn owned_exit(&self) -> R<()> {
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
            Event::Exits => o.exits.push(Frame { mark: self.undo.len(), out: None }),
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

    /// A loop, in its first turn (U3a2 makes its summary), and a jump: the
    /// state of a path that leaves a loop by its condition or by a `break`,
    /// or an `Exits` by a `Leave`, with the locals defined in it undefined
    /// (R10), is of the paths past it; a `continue` goes to the head of a
    /// later turn.
    fn owned_loop(&mut self, e: Event) -> R<()> {
        let (Owned { slot, kept, now, loops, exits, .. }, r) = (&mut self.owned, &self.reach);
        let frame = match e {
            Event::Loop { .. } => {
                loops.push(Frame { mark: self.undo.len(), out: None });
                return Ok(());
            }
            Event::Body => {
                if let Some(l) = loops.last_mut().filter(|_| r.leaves()) {
                    join(&mut l.out, now);
                }
                return Ok(());
            }
            Event::Looped => {
                if let Some(out) = loops.pop().and_then(|l| l.out) {
                    *now = out;
                }
                return Ok(());
            }
            Event::Jump(Jump::Break(t)) if !r.was => loops.get_mut(t),
            Event::Jump(Jump::Leave) if !r.was => exits.last_mut(),
            _ => return Ok(()),
        };
        let Some(frame) = frame else { return Err(self.err(Rule::V11, "a jump out of no loop or `Exits` walked")) };
        let mut st = now.clone();
        close(slot, kept, &mut st, &self.undo[frame.mark..]);
        join(&mut frame.out, &st);
        Ok(())
    }
}
