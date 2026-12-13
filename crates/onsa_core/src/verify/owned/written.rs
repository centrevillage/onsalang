//! V-11, the roots written (W8-04 U6-3, decision 3): a write of a root
//! clears its facts, and the head of a loop keeps those of its entry of the
//! roots written nowhere in it (its condition, its body, the loops in it).
//! What a node writes is said once ([`wrote`]), to the walk
//! ([`V::owned_writes`]) and to the scan of the loops ([`in_loops`]), on the
//! same lists of children (`walk.rs`).

use super::super::V;
use crate::alias::{self, Table, Wrote, resolve};
use crate::ir::*;
use crate::walk::{Child, Of, loops};

/// The roots `of` writes, each given, an alias resolved: of its child `c`,
/// the places an `inout` argument writes
/// ([`crate::alias::written`]); past its children (`None`), the place
/// assigned or the local of a `Let` ([`alias::wrote`], the one reading of the intervals too). A `Move`
/// and a `Drop` change no tag: none.
pub(in crate::verify) fn wrote(aliases: &Table, of: Of<'_>, c: Option<&Child<'_>>, each: &mut dyn FnMut(LocalId)) {
    let root = |l: LocalId| resolve(aliases, &Place::Local(l)).root();
    alias::wrote(aliases, of, c, &mut |w| match w {
        Wrote::Let(l) => each(l),
        Wrote::Place(p) => each(root(p.root())),
        Wrote::Arg(x) => x.place_root().into_iter().for_each(|l| each(root(l))),
        Wrote::Opaque => {}
    });
}

/// By loop ([`crate::walk::loop_at`], in order; a `Build` is one), the
/// owned locals (`slot`) written in it ([`wrote`]), a bit by local: once by
/// function ([`loops`]), O(N + L·⌈T/64⌉) of N nodes, L loops, T owned locals.
pub(super) fn in_loops(body: &Block, aliases: &Table, slot: &[Option<usize>], words: usize) -> Vec<(usize, Vec<u64>)> {
    let add = |of: Of<'_>, c: Option<&Child<'_>>, set: &mut Vec<u64>| {
        wrote(aliases, of, c, &mut |l| {
            if let Some(n) = slot[l.0 as usize] {
                set[n / 64] |= 1 << (n % 64);
            }
        })
    };
    let join = |a: &mut Vec<u64>, b: &Vec<u64>| a.iter_mut().zip(b).for_each(|(a, b)| *a |= b);
    loops(body, &|| vec![0; words], &add, &join)
}

impl V<'_> {
    /// Of `of`, the roots of its child `c` writes (past its children,
    /// `None`), where a path reaches: their facts cleared, and opaque, live
    /// again ([`wrote`], [`super::St::wrote`]).
    pub(in crate::verify) fn owned_writes(&mut self, of: Of<'_>, c: Option<&Child<'_>>) {
        let (o, dead) = (&mut self.owned, self.reach.dead);
        if o.kept.is_empty() || dead {
            return;
        }
        wrote(self.aliases, of, c, &mut |l| {
            if let Some(n) = o.slot[l.0 as usize] {
                o.now.wrote(n);
            }
        });
    }
}
