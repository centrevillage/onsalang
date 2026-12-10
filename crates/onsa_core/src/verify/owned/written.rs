//! V-11, the roots written (W8-04 U6-3, decision 3): a write of a root
//! clears its facts, and the head of a loop keeps those of its entry of the
//! roots written nowhere in it (its condition, its body, the loops in it).
//! What a node writes is said once ([`wrote`]), to the walk
//! ([`V::owned_writes`]) and to the scan of the loops ([`in_loops`]), on the
//! same lists of children (`walk.rs`).

use super::super::V;
use crate::alias::{Table, resolve, written};
use crate::ir::*;
use crate::walk::{
    Child, Eval, Of, Part, PlaceRole, Role, block_children, expr_children, place_children, stmt_children,
};

/// The roots `of` writes, each given, an alias resolved: of its child `c`,
/// a place assigned, the places an `inout` argument writes
/// ([`crate::alias::written`]); past its children (`None`), the local of a
/// `Let`. A `Move` and a `Drop` change no tag: none.
pub(in crate::verify) fn wrote(aliases: &Table, of: Of<'_>, c: Option<&Child<'_>>, each: &mut dyn FnMut(LocalId)) {
    let root = |l: LocalId| resolve(aliases, &Place::Local(l)).root();
    match (of, c) {
        (Of::Stmt(Stmt { kind: StmtKind::Let(l, _), .. }), None) => each(*l),
        (Of::Place, _) | (_, None) => {}
        (_, Some(Child::Place(p, PlaceRole::Write))) => each(root(p.root())),
        (_, Some(Child::Expr(x, _, Role::Inout))) => {
            written(aliases, x, &mut |p| p.place_root().into_iter().for_each(|l| each(root(l))));
        }
        _ => {}
    }
}

/// The address of the node of a loop, a statement or a `Build` (its low
/// bit set: a node is aligned), by which the walk finds it among [`in_loops`].
pub(in crate::verify) fn loop_at(of: Of<'_>) -> usize {
    match of {
        Of::Stmt(s) => std::ptr::from_ref(s) as usize,
        Of::Expr(e) => std::ptr::from_ref(e) as usize | 1,
        Of::Place | Of::Block => 0,
    }
}

/// By loop ([`loop_at`], in order; a `Build` is one), the owned locals (`slot`) written in it
/// ([`wrote`]), a bit by local: once by function, the set of a loop joined
/// to the one around past it, O(N + L·⌈T/64⌉) of N nodes, L loops, T owned
/// locals.
pub(super) fn in_loops(body: &Block, aliases: &Table, slot: &[Option<usize>], words: usize) -> Vec<(usize, Vec<u64>)> {
    let mut scan = Scan { aliases, slot, words, loops: Vec::new() };
    scan.block(body, &mut vec![0; words]);
    scan.loops.sort_unstable_by_key(|l| l.0);
    scan.loops
}

/// A list of the children of a node (`walk.rs`), given each.
type List<'a, 'b> = dyn Fn(&mut dyn FnMut(Child<'a>)) + 'b;

struct Scan<'a> {
    aliases: &'a Table,
    slot: &'a [Option<usize>],
    words: usize,
    loops: Vec<(usize, Vec<u64>)>,
}

impl Scan<'_> {
    fn block(&mut self, b: &Block, set: &mut [u64]) {
        block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => self.children(Of::Stmt(s), set, &|f| stmt_children(s, f)),
            Part::Value(v, _) => self.children(Of::Expr(v), set, &|f| expr_children(v, f)),
        });
    }

    /// The children of `of` `list` gives: of a loop, those it runs again
    /// (`Eval::Loop`) of a set of their own.
    fn children<'a>(&mut self, of: Of<'a>, set: &mut [u64], list: &List<'a, '_>) {
        let mut inner: Option<Vec<u64>> = None;
        list(&mut |c| {
            let set = match c {
                Child::Expr(_, Eval::Loop, _) | Child::Block(_, _, Eval::Loop) => {
                    inner.get_or_insert_with(|| vec![0; self.words]).as_mut_slice()
                }
                _ => &mut *set,
            };
            self.wrote(of, Some(&c), set);
            match c {
                Child::Expr(x, ..) => self.children(Of::Expr(x), set, &|f| expr_children(x, f)),
                Child::Block(b, ..) => self.block(b, set),
                Child::Place(p, role) => self.children(Of::Place, set, &|f| place_children(p, role, f)),
            }
        });
        self.wrote(of, None, set);
        if let Some(inner) = inner {
            set.iter_mut().zip(&inner).for_each(|(a, b)| *a |= b);
            self.loops.push((loop_at(of), inner));
        }
    }

    fn wrote(&self, of: Of<'_>, c: Option<&Child<'_>>, set: &mut [u64]) {
        wrote(self.aliases, of, c, &mut |l| {
            if let Some(n) = self.slot[l.0 as usize] {
                set[n / 64] |= 1 << (n % 64);
            }
        });
    }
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
        wrote(&self.aliases, of, c, &mut |l| {
            if let Some(n) = o.slot[l.0 as usize] {
                o.now.wrote(n);
            }
        });
    }
}
