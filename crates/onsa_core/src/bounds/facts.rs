//! The facts of the conditions a node is under (W8-20, S-1298 B): that the
//! value of a key ([`Key`]) is in an interval, put where a condition holds
//! and ended by a write of its place or past the part it was put in.
//!
//! A fact keeps the time it was put; a write sets the time of what it
//! ends ([`Target`]: a root, a field of a root and so the keys through
//! it, or all), and a fact put before is no more ([`Facts::get`]). A part
//! a node does not always evaluate ends the facts put in it: they are put
//! back as they were at its start ([`Facts::back`], one stack), and a fact
//! ended in it is not made again by that (its time is before the write).
//! The entry of a loop ends the facts of what the loop writes, of a scan
//! of the function made once ([`loops`]).

use std::borrow::Cow;
use std::collections::HashMap;

use super::Iv;
use crate::alias::{self, Table, Wrote, resolve};
use crate::ir::*;
use crate::paths::Step;
use crate::walk::{Child, Of};

/// What a fact is of: a value, of a local or a place of it of fields only
/// (`p.0`, `self.1.2`), of `U8`, `U16` or `U32`; or the length of a span
/// (`len`: no field, its root a `Span`), which only [`Key::len`] makes. A
/// key of a place is of a value: it never meets the length of its root.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Key {
    pub root: LocalId,
    pub fields: Vec<u32>,
    pub len: bool,
}

impl Key {
    /// The key of the length of the span of the local `s` (`Env::key` of `len(s)`).
    pub fn len(s: LocalId) -> Key {
        Key { root: s, fields: Vec::new(), len: true }
    }
}

/// A reserved key, never the length of a real local. Its presence alone
/// says nothing runs here. It follows the same undo stack as any fact,
/// but no write (even Target::All) can make a path run again.
const NEVER: Key = Key { root: LocalId(u32::MAX), fields: Vec::new(), len: true };

/// That a value is below (`true`) or at most the length of the span of a key.
pub(super) type Rel = (LocalId, bool);

#[derive(Debug, Clone, Copy)]
pub(super) struct Fact {
    iv: Iv,
    rel: Option<Rel>,
    /// The time it was put.
    at: u32,
}

/// What a write ends: the facts of a root, of the keys through a field of
/// a root, or all.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Target {
    Root(LocalId),
    Field(LocalId, u32),
    All,
}

/// The targets a loop writes; none of more than [`MOST`] (all).
type Set = Option<Vec<Target>>;

/// More targets than this a loop writes end all at its entry.
const MOST: usize = 16;

/// The facts where a walk is, of a function.
pub(super) struct Facts {
    map: HashMap<Key, Fact>,
    /// Of each fact put, in order, the one it replaced ([`Facts::back`]).
    undo: Vec<(Key, Option<Fact>)>,
    ended: Ended,
    /// By loop ([`crate::walk::loop_at`], in order), what it writes ([`loops`]).
    loops: Vec<(usize, Set)>,
}

/// The times of the writes: one more at each.
#[derive(Default)]
struct Ended {
    now: u32,
    /// By root, of the root whole (`None`) or a field: the time of its last write.
    at: HashMap<(LocalId, Option<u32>), u32>,
    all: u32,
}

impl Facts {
    pub(super) fn new(loops: Vec<(usize, Set)>) -> Facts {
        Facts { map: HashMap::new(), undo: Vec::new(), ended: Ended::default(), loops }
    }

    /// The fact that `k` is of `iv` and `rel` from here (F6: of the time it is put).
    pub(super) fn put(&mut self, k: Key, iv: Iv, rel: Option<Rel>) {
        self.restore(vec![(k, Fact { iv, rel, at: self.ended.now })]);
    }

    pub(super) fn stop(&mut self) {
        self.put(NEVER, Iv::point(0), None);
    }

    pub(super) fn stopped(&self) -> bool {
        self.map.contains_key(&NEVER)
    }

    /// The facts `kept` put again, each of the time it was put first ([`Facts::live`]).
    pub(super) fn restore(&mut self, kept: Vec<(Key, Fact)>) {
        for (k, f) in kept {
            let was = self.map.insert(k.clone(), f);
            self.undo.push((k, was));
        }
    }

    /// The facts put from `mark`, each of the time it was put: of one a
    /// write ended, put again, it stays ended ([`Facts::get`], A5).
    pub(super) fn live(&self, mark: usize) -> Vec<(Key, Fact)> {
        self.undo[mark..].iter().filter_map(|(k, _)| Some((k.clone(), *self.map.get(k)?))).collect()
    }

    /// Whether no fact is here.
    pub(super) fn none(&self) -> bool {
        self.map.is_empty()
    }

    /// Whether no fact is here nor to be put back: a write ends nothing then.
    pub(super) fn idle(&self) -> bool {
        self.map.is_empty() && self.undo.is_empty()
    }

    /// The interval of `k` here, of a fact put and of no write since.
    pub(super) fn get(&self, k: &Key) -> Option<Iv> {
        self.fact(k).map(|f| f.iv)
    }

    /// The relation of `k` to a length here ([`Facts::get`]).
    pub(super) fn rel(&self, k: &Key) -> Option<Rel> {
        self.fact(k)?.rel
    }

    fn fact(&self, k: &Key) -> Option<&Fact> {
        let f = self.map.get(k)?;
        let at = |field| self.ended.at.get(&(k.root, field)).copied().unwrap_or(0);
        let field = k.fields.first().map_or(0, |&a| at(Some(a)));
        (self.ended.all.max(at(None)).max(field) <= f.at).then_some(f)
    }

    /// Where the facts put from here are put back from ([`Facts::back`]).
    pub(super) fn mark(&self) -> usize {
        self.undo.len()
    }

    /// The facts as they were at `mark`.
    pub(super) fn back(&mut self, mark: usize) {
        for (k, was) in self.undo.drain(mark..).rev() {
            match was {
                Some(f) => self.map.insert(k, f),
                None => self.map.remove(&k),
            };
        }
    }

    /// The facts of `x` end; the walks ask only of facts not idle (`Env::ending`).
    pub(super) fn kill(&mut self, x: Target) {
        self.ended.end(x);
    }

    /// The loop at `at` begins: the facts of what it writes end; of a loop
    /// the scan did not meet, all.
    pub(super) fn entry(&mut self, at: usize) {
        match self.loops.binary_search_by_key(&at, |l| l.0) {
            Ok(i) => match &self.loops[i].1 {
                Some(xs) => xs.iter().for_each(|x| self.ended.end(*x)),
                None => self.ended.end(Target::All),
            },
            Err(_) => self.ended.end(Target::All),
        }
    }
}

impl Ended {
    fn end(&mut self, x: Target) {
        self.now += 1;
        match x {
            Target::Root(l) => _ = self.at.insert((l, None), self.now),
            Target::Field(l, a) => _ = self.at.insert((l, Some(a)), self.now),
            Target::All => self.all = self.now,
        }
    }
}

/// What a write `w` ends, each given to `f`, the one choice of the walks
/// and of the scan of the loops: its place resolved through the aliases of
/// `t` (each alt of a `Pick`), nothing of one through an `Index` (no key
/// has one, and the length of a span is not written so), of the root whole
/// its root, of a first step `Field(a)` the field `a` of its root, of a
/// `Payload` its root. An `inout` argument of a type no key is under (an
/// array, a span: its elements, the places a view of the verifier's table
/// views) ends none, nor the length of a span (C13: a callee does not
/// assign a span parameter whole, §5.3, E0710); one of no place, all.
pub(super) fn targets(t: &Table, parts: Parts<'_>, w: Wrote<'_>, f: &mut dyn FnMut(Target)) {
    let place = match w {
        Wrote::Let(l) => return f(Target::Root(l)),
        Wrote::Opaque => return f(Target::All),
        Wrote::Place(p) => Cow::Borrowed(p),
        Wrote::Arg(x) if !holds(parts, x.ty) => return,
        Wrote::Arg(x) => match x.as_place() {
            Some(p) => Cow::Owned(p),
            None => return f(Target::All),
        },
    };
    shapes(&place, &mut |r, outer| {
        shapes(&resolve(t, &Place::Local(r)), &mut |root, named| {
            let s = Shape { first: named.first.or(outer.first), index: named.index || outer.index };
            match s.first {
                _ if s.index => {}
                Some(Step::Field(a)) => f(Target::Field(root, a)),
                Some(Step::Index | Step::Payload(..)) | None => f(Target::Root(root)),
            }
        })
    });
}

/// Whether a value of `ty` may be or hold a key: an integer of an interval,
/// a struct or a tuple.
fn holds(parts: Parts<'_>, ty: CTy) -> bool {
    matches!(
        parts.kind(ty),
        Ok(TyKind::Int(IntKind::U8 | IntKind::U16 | IntKind::U32)
            | TyKind::Struct(_)
            | TyKind::Ref(_)
            | TyKind::Tuple(_))
    )
}

/// Of the steps from a root to a place: the first, and whether one is an `Index`.
#[derive(Debug, Clone, Copy, Default)]
struct Shape {
    first: Option<Step>,
    index: bool,
}

/// Each root of `p` (of each alt of a `Pick`) and the shape of its steps.
fn shapes(p: &Place, f: &mut dyn FnMut(LocalId, Shape)) {
    let (b, step) = match p {
        Place::Local(l) => return f(*l, Shape::default()),
        Place::Pick { alts, .. } => return alts.iter().for_each(|a| shapes(a, f)),
        Place::Field(b, i) => (b, Step::Field(*i)),
        Place::Index(b, ..) => (b, Step::Index),
        Place::Payload(b, tag, i) => (b, Step::Payload(*tag, *i)),
    };
    shapes(b, &mut |r, s| f(r, Shape { first: s.first.or(Some(step)), index: s.index || step == Step::Index }));
}

/// The targets each loop of `body` writes ([`crate::walk::loops`],
/// [`targets`]), of the aliases of `t`; the `Let` of a local of `fixed` not
/// counted (its facts are put past it, in the loop).
pub(super) fn loops(body: &Block, t: &Table, parts: Parts<'_>, fixed: &[bool]) -> Vec<(usize, Set)> {
    let wrote = |of: Of<'_>, c: Option<&Child<'_>>, set: &mut Set| {
        alias::wrote(t, of, c, &mut |w| {
            if !matches!(w, Wrote::Let(l) if fixed.get(l.0 as usize) == Some(&true)) {
                targets(t, parts, w, &mut |x| add(set, x));
            }
        })
    };
    let join = |a: &mut Set, b: &Set| match b {
        Some(xs) => xs.iter().for_each(|x| add(a, *x)),
        None => *a = None,
    };
    crate::walk::loops(body, &|| Some(Vec::new()), &wrote, &join)
}

fn add(set: &mut Set, x: Target) {
    let Some(xs) = set else { return };
    if !xs.contains(&x) {
        xs.push(x);
    }
    if x == Target::All || xs.len() > MOST {
        *set = None;
    }
}
