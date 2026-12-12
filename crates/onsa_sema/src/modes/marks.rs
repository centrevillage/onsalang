//! The candidate of R-198's E0711 (§5.2, S-605, S-807; §18.1, 27): a `move`
//! on a value that is no place. Of a block, an `if` or a `match`, or a path
//! of fields on one (R-563), the outer `move` goes and, at a consuming
//! position, each tail that is an owned Affine place gets one; of any other
//! value, the `move` goes.
//!
//! Applied, it leaves no error of the stage (§18.1): the `move`s left are
//! on owned Affine tails at a consuming position, which take them, and none
//! is put on a tail that is no place or a Dup one (no E0703 of S-605, S-795).
//! Applied again, nothing is left to fix: it stops at once.

use onsa_diag::internal::bug;
use onsa_diag::{Edit, Fix};
use onsa_syntax::ast::{ExprId, ExprKind};

use super::check::Walker;
use super::consume::{Verdict, outcome};
use super::place::place_of;
use super::walk::Pos;
use crate::tails::Tail;

impl Walker<'_> {
    /// The candidate of the E0711 of the `move` at `m` on `e`, no place, at
    /// `pos`; none when a tail (of the root of a path, R-563) is an Affine
    /// place that does not move from there (borrowed, `inout`; at a consuming
    /// position an element too), and at a consuming position of an element
    /// of a value that is not Dup, which removing the `move` leaves an E0711
    /// (S-1291). The tails of the root of a path of a Copy value are read (S-1282).
    pub(super) fn unplaced(&mut self, e: ExprId, m: u32, pos: Pos) -> Option<Fix> {
        let x = e;
        if pos.row().consumes && self.element_of_value(x) {
            return None;
        }
        let remove = self.unmark(self.ast.expr(x).span.file, m, "move");
        // SPEC-GAP(S-1292): a block, an `if` or a `match` at the root of a path of fields is read as the operand.
        let root = self.root_of_path(x, None);
        if !matches!(self.ast.expr(root).kind, ExprKind::Block(_) | ExprKind::If { .. } | ExprKind::Match { .. }) {
            return Some(remove);
        }
        let pos = if root != x && self.reads_root(x) { Pos::Read } else { pos };
        let mut tails = Vec::new();
        crate::tails::tails(self.ast, root, &self.info.diverging, &mut tails);
        let mut edits = remove.edits().to_vec();
        for tail in tails {
            let Tail::Value(v) = tail else { continue };
            if let Some(at) = self.wants_move(v, pos)? {
                edits.push(Edit::insert(remove.edits()[0].span.file, at, "move "));
            }
        }
        Some(match edits.len() {
            1 => remove,
            _ => Fix::new("write `move` on the tails", edits),
        })
    }

    /// Where the tail `v` (without parentheses) at `pos` takes `move`
    /// (S-807: where it is written, [`Verdict::Unmarked`]): an owned Affine
    /// place with none, before its parentheses. `None` if it is an Affine
    /// place that cannot move ([`Verdict::Stays`]), or at a consuming
    /// position an element of a value that is not Dup (S-1291).
    fn wants_move(&mut self, v: ExprId, pos: Pos) -> Option<Option<u32>> {
        let Some(place) = place_of(self.ast, self.names, v) else {
            return (!(pos.row().consumes && self.element_of_value(v))).then_some(None);
        };
        let Some(&ty) = self.info.expr_types.get(&v) else { bug(Some(self.ast.expr(v).span), "a tail with no type") };
        let Some(movable) = self.movable(&place, ty) else { return Some(None) };
        match outcome(movable, pos.row(), false) {
            // An element where nothing consumes it is read: the `move` only goes.
            Verdict::Read | Verdict::Copy(..) | Verdict::Move => Some(None),
            Verdict::Unmarked => self.before_parens(v).map(Some),
            Verdict::Stays => None,
        }
    }

    /// The offset before the parentheses around `v` (a mark is not written
    /// in them, §5.2); `None` if a comment stands in them (looked for from
    /// the inside of those of `v` out).
    fn before_parens(&self, v: ExprId) -> Option<u32> {
        let span = self.ast.inside(v);
        let (mut start, mut end) = (span.start as usize, span.end as usize);
        loop {
            let ((before, c), (after, d)) = (code_before(&self.text[..start]), code_after(&self.text[end..]));
            match (before.ends_with('('), after.starts_with(')')) {
                (false, false) => return Some(start as u32),
                (true, true) if !(c || d) => (start, end) = (before.len() - 1, self.text.len() - after.len() + 1),
                _ => return None,
            }
        }
    }
}

/// `s` without the blanks and line comments at its end, and whether a
/// comment was there (a `//` in a string of that line counts too: no fix).
fn code_before(mut s: &str) -> (&str, bool) {
    let mut comment = false;
    loop {
        let t = s.trim_end();
        let line = t.rfind('\n').map_or(0, |i| i + 1);
        match t[line..].find("//") {
            Some(k) => (s, comment) = (&t[..line + k], true),
            None => return (t, comment),
        }
    }
}

/// `s` without the blanks and line comments at its start, and whether a
/// comment was there.
fn code_after(mut s: &str) -> (&str, bool) {
    let mut comment = false;
    loop {
        let t = s.trim_start();
        if !t.starts_with("//") {
            return (t, comment);
        }
        (s, comment) = (t.find('\n').map_or("", |i| &t[i..]), true);
    }
}
