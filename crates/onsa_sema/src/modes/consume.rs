//! Consumption and moves (§5.2, §5.4): a value at a
//! consuming position, decided by the state of its root, its kind and its
//! `move` mark. An erroneous consumption moves nothing (§18.1: a later
//! diagnostic is then no symptom of it).

use onsa_diag::internal::bug;
use onsa_diag::{Code, Diagnostic, FileId, Fix, Span, Stage};
use onsa_syntax::ast::{ExprId, ExprKind};

use super::check::Walker;
use super::flow::Run;
use super::place::{Place, Proj, place_of};
use super::walk::{Pos, Row};
use super::write::Of;
use crate::Kind;
use crate::binding::Bind;
use crate::body::{Dropped, Outcome, Taken};
use crate::def::Fields;
use crate::kind::params_in_body;
use crate::summary::Read;
use crate::ty::{Ty, TyId};

/// S-784, S-785: at `?` and a `move self` receiver, how to read the value
/// instead.
const EXTRACT: &str = "`?` and a `move self` receiver consume their operand (§5.2, §9.1): read it with `match` instead, or own it (a `move` parameter)";

/// S-1290: how to use an element of an array value instead.
const BORROW_THE_ELEMENT: &str = "bind the array and borrow the element (`let a = f(…)`, then `a[i].len()` or `for x in a[i]`), or take the elements out with `for x in f(…)`";

/// The E0711 of `move` on a value that is no place (§5.2, R-198), wherever
/// it stands ([`Walker::needs_a_place`]).
pub(super) const MOVE_NEEDS_A_PLACE: &str =
    "`move` needs a place (a variable or its field); other values are already owned by the expression";

/// What a place does at a consuming position (§5.2), by its kind, the state
/// of its root and its path: the one table of the E0711s and E0703s here
/// and of the candidate of `marks.rs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Movable {
    /// A Dup value: copied.
    Copied(Kind),
    /// An Affine value of an `inout` parameter (R-117, S-41) and of a
    /// borrow: it cannot move.
    Inout,
    Borrowed,
    /// An element of an owned array (a path not of fields only,
    /// [`Place::fields`]): it moves with the array only.
    Element,
    /// An owned Affine place: it moves.
    Owned,
}

/// What a place does at a position (§5.2), by what it is ([`Movable`]), the
/// row of the position and whether `move` is written on it ([`outcome`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Verdict {
    /// Read where it stands: the position consumes nothing.
    Read,
    /// A Dup value of the kind, released or copied (S-1030); a `move` on
    /// it is the E0703 of these words, if any (S-609, S-795).
    Copy(Kind, Option<&'static str>),
    /// An owned Affine place moved (a path of fields taken out, S-85).
    Move,
    /// An owned Affine place with no `move` where it is written (S-807).
    Unmarked,
    /// An Affine place that cannot move (`inout`, borrowed, an element at a
    /// consuming position): E0711 where consumed, no candidate of a `move`.
    Stays,
}

/// The one decision of [`Verdict`] (§5.2): consumed, read, or an error.
pub(super) fn outcome(m: Movable, row: Row, marked: bool) -> Verdict {
    match (m, row.consumes) {
        (Movable::Copied(kind), _) => Verdict::Copy(kind, row.marked.filter(|_| marked)),
        (Movable::Inout | Movable::Borrowed, _) | (Movable::Element, true) => Verdict::Stays,
        (Movable::Element | Movable::Owned, false) => Verdict::Read,
        (Movable::Owned, true) if row.takes_move && !marked => Verdict::Unmarked,
        (Movable::Owned, true) => Verdict::Move,
    }
}

impl Walker<'_> {
    /// What the place `p`, of the type `ty`, does where it is consumed;
    /// `None` of no kind (the error type, a second-class value).
    pub(super) fn movable(&mut self, p: &Place, ty: TyId) -> Option<Movable> {
        Some(match (self.kind_of(ty)?, self.info.locals[p.root.0 as usize].state) {
            (kind @ (Kind::Copy | Kind::Shared), _) => Movable::Copied(kind),
            (_, Bind::Inout) => Movable::Inout,
            (_, Bind::Borrow { .. }) => Movable::Borrowed,
            (_, Bind::Owned | Bind::OwnedMut) if !p.fields() => Movable::Element,
            (_, Bind::Owned | Bind::OwnedMut) => Movable::Owned,
        })
    }

    /// The value `e` at the consuming position `pos` (`Own`, `Value`, `MoveArg`,
    /// `Return` or `Extract`), with the offset of the `move` written on it,
    /// if any.
    pub(super) fn consume(&mut self, r: &mut Run, e: ExprId, pos: Pos, mark: Option<u32>) {
        // A direct argument changes its place after the call (§7, S-796); a tail where it is (S-1322).
        let of = if std::mem::take(&mut self.inside.direct) { Of::Arg } else { Of::Other };
        let x = e;
        let at = self.ast.expr(x).span;
        let place = place_of(self.ast, self.names, x);
        // A mark on a node whose tail is a `fn!` is the E0710 of its tails.
        if place.is_none() && mark.is_some() && self.marked_tail(x, pos) {
            return self.expr(r, x, pos);
        }
        // The second-class values come first, before the table (R-325).
        if self.out_of_place(r, x, pos) {
            return;
        }
        let Some(place) = place else {
            let Some(m) = mark else { return self.expr(r, x, pos) };
            self.needs_a_place(x, m, pos);
            return self.expr(r, x, Pos::Read);
        };
        let (l, live) = (place.root, self.live(r, &place));
        self.expr(r, x, Pos::Read);
        let Some(&ty) = self.info.expr_types.get(&x) else {
            onsa_diag::internal::bug(Some(at), "a consumed place with no type")
        };
        // The error type. Not live, its E0704 above (and a move recorded only, S-799).
        let Some(movable) = self.movable(&place, ty) else { return };
        let (text, local) = (self.text, &self.info.locals[l.0 as usize]);
        let (name, root) = (&text[at.start as usize..at.end as usize], &local.name);
        let plain = |message: String| Diagnostic::new(Stage::Modes, Code::E0711, at, message);
        let error = |message: String| match pos {
            Pos::Extract => plain(message).with_rule(EXTRACT),
            _ => plain(message),
        };
        let d = match outcome(movable, pos.row(), mark.is_some()) {
            // Copied; a `move` on a `move` argument (S-609) or where a value is put (S-795) is E0703.
            Verdict::Copy(kind, how) => {
                self.release(r, &place, (x, at), (kind, of));
                let (Some(how), Some(m)) = (how, mark) else { return };
                let message = format!("`{name}` is {}, so it is copied; {how} (§5.2)", kind.name());
                Diagnostic::new(Stage::Modes, Code::E0703, at, message).with_fix(self.unmark(at.file, m, "move"))
            }
            // R-117, S-41: with no candidate (the fix is the mode, away from here).
            Verdict::Stays => error(match movable {
                Movable::Inout => format!(
                    "cannot move `{name}`: `{root}` is an `inout` parameter, which does not own its value (§5.2)"
                ),
                Movable::Borrowed => format!(
                    "cannot move `{name}`: `{root}` is borrowed here and the value is Affine; only owned values move (§5.2, §5.4)"
                ),
                Movable::Element => format!(
                    "cannot move `{name}` out of an array: its elements move with the array (`for x in move xs`) (§5.2)"
                ),
                Movable::Owned | Movable::Copied(_) => bug(Some(at), "an owned or Dup place that stays"),
            }),
            Verdict::Unmarked => {
                let d = match pos {
                    Pos::MoveArg => {
                        let message = "this parameter is `move`; write `move` before the argument (§5.2)";
                        Diagnostic::new(Stage::Modes, Code::E0703, at, message)
                    }
                    _ => error(format!("Affine value `{name}` is consumed here; write `move {name}` (§5.2)")),
                };
                self.add_move(e, &place).into_iter().fold(d, Diagnostic::with_fix)
            }
            Verdict::Read => bug(Some(at), "a consumption at a position that consumes nothing"),
            // An erroneous move (E0712 at the anonymous function) moves nothing.
            Verdict::Move if self.captured(l) => return,
            Verdict::Move if !live => return self.record(&place, at, of),
            // S-85: a path of fields is taken out, and its root moves whole.
            Verdict::Move => return self.move_place(r, &place, (x, at), of),
        };
        if live {
            self.report(d);
        }
    }

    /// S-1290, R-561: whether `e`, no place (on a value made, or on a block,
    /// an `if` or a `match` of any tails), is a path through an element whose
    /// value is not Dup (Affine, a `T: ?Dup` too), which no consuming
    /// position takes out.
    pub(super) fn element_of_value(&mut self, e: ExprId) -> bool {
        let root = self.root_of_path(e, None);
        if !matches!(self.ast.expr(root).kind, ExprKind::Index { .. }) {
            return false;
        }
        // Of the value at the end of the path: a Copy field of it is read, a Dup one copied (S-1034).
        let ty = self.info.expr_types.get(&e).copied();
        ty.and_then(|t| self.kind_of(t)) == Some(Kind::Affine)
    }

    /// [`Walker::element_of_value`] `e` at the consuming position `pos`:
    /// E0711, as of an element of a place (§5.2), no candidate. Then read: an
    /// erroneous consumption moves nothing (§18.1).
    pub(super) fn taken_element(&mut self, r: &mut Run, e: ExprId, pos: Pos) -> bool {
        if !pos.row().consumes || !self.element_of_value(e) {
            return false;
        }
        let at = self.ast.expr(e).span;
        let name = &self.text[at.start as usize..at.end as usize];
        let message =
            format!("cannot move `{name}` out of an array: an element is not taken out of an array value (§5.2)");
        self.report(Diagnostic::new(Stage::Modes, Code::E0711, at, message).with_rule(BORROW_THE_ELEMENT));
        self.expr(r, e, Pos::Read);
        true
    }

    /// The owned Affine place `p`, the expression `x`, is moved at `at`
    /// (§5.2): its root, also when `p` is a path of fields, which it takes
    /// out (S-85).
    pub(super) fn move_place(&mut self, r: &mut Run, p: &Place, (x, at): (ExprId, Span), of: Of) {
        if !p.proj.is_empty() {
            self.m.takes.insert(at, p.clone());
            if !p.fields() {
                bug(Some(at), "a field taken out through an element or a payload")
            }
            let rest = Taken { root: p.root, at: x, path: p.proj.clone() };
            self.drop_point(r, at, Dropped::Rest(rest), (true, None));
        }
        self.outcome(x, if p.proj.is_empty() { Outcome::Move } else { Outcome::TakeOut });
        self.move_local(r, p, (x, at), of);
    }

    /// The owned Affine local of `p` is moved at `at` (§5.2), the whole (a
    /// field taken out of it too, S-85): a change (§7) of `of`, after the
    /// call of an argument; the rest of a path taken out by one, not Copy,
    /// changes where it is (S-1284). Of a place a `for` or a guard holds,
    /// the E0715 only (S-798).
    fn move_local(&mut self, r: &mut Run, p: &Place, (x, at): (ExprId, Span), of: Of) {
        let (l, whole) = (p.root, Place { root: p.root, proj: Vec::new() });
        if self.held(&whole, at, (!p.proj.is_empty()).then_some(p)) {
            return self.record(&whole, at, of);
        }
        r.cur.change(l, |d| d.moved(l, at));
        if of == Of::Arg {
            self.rest_places(p, x).iter().for_each(|q| self.changed(r, q, at));
        }
        self.change(r, whole, at, of);
    }

    /// The parts of the path of fields `p` (the expression `x`) that taking
    /// it out leaves and that are not Copy (S-1284: dropped where it is
    /// taken out): beside each step, the fields or the elements of the type
    /// of its base, read in this body (a field of a generic type under its
    /// arguments). A part of no kind (the error type) is none.
    pub(super) fn rest_places(&mut self, p: &Place, x: ExprId) -> Vec<Place> {
        let (a, mut e, mut rest) = (self.a, x, Vec::new());
        for n in (0..p.proj.len()).rev() {
            let at = self.ast.expr(e).span;
            e = match &self.ast.expr(e).kind {
                ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => *base,
                _ => bug(Some(at), "a step of a path taken out that is no field"),
            };
            let Some(&t) = self.info.expr_types.get(&e) else { bug(Some(at), "the base of a field with no type") };
            let parts: Vec<(Proj, Option<Kind>)> = match a.types.get(t) {
                Ty::Tuple(ts) => ts.iter().enumerate().map(|(k, &t)| (Proj::Elem(k as u32), self.kind_of(t))).collect(),
                Ty::Named(d, args) => match a.def(*d).as_struct().map(|s| &s.fields) {
                    Some(Fields::Named(fs)) => {
                        fs.iter().map(|f| (Proj::Field(f.name.clone()), self.kind_under(f.ty, args))).collect()
                    }
                    _ => bug(Some(at), "a field taken out of a type with no fields"),
                },
                Ty::Error => Vec::new(),
                _ => bug(Some(at), "a field taken out of a type with no fields"),
            };
            let beside =
                parts.into_iter().filter(|(s, k)| *s != p.proj[n] && matches!(k, Some(Kind::Shared | Kind::Affine)));
            rest.extend(beside.map(|(s, _)| Place { root: p.root, proj: p.proj[..n].to_vec() }.then(&[s])));
        }
        rest
    }

    /// The kind of the type `t` of a declaration read with the arguments
    /// `args` of this body (the facts of each, [`crate::kind::params_in_body`]).
    fn kind_under(&mut self, t: TyId, args: &[TyId]) -> Option<Kind> {
        if args.is_empty() {
            return self.kind_of(t);
        }
        let body = Read::new(self.a, params_in_body(self.a, &self.generics));
        Read::new(self.a, args.iter().map(|&a| body.of(a)).collect()).of(t).kind
    }

    /// `move e` at `pos` (`e` its operand, a tail where it is not the
    /// operand of a call, §5.2): consumed where a value is; else, on a place,
    /// the E0703 of S-605 (one for each tail, the walk reports the first) and
    /// on no place R-198's E0711 (at any position). At the argument of an
    /// unknown callee (§18.1), R-198's only.
    pub(super) fn marked(&mut self, r: &mut Run, m: ExprId, e: ExprId, pos: Pos) {
        let span = self.ast.expr(m).span;
        if pos.row().consumes {
            return self.consume(r, e, pos, Some(span.start));
        }
        if place_of(self.ast, self.names, e).is_none() {
            self.needs_a_place(e, span.start, pos);
        } else if pos != Pos::Unknown && !self.m.ended.contains(&m) {
            let message = "`move` here consumes nothing: this value is not consumed where it stands (§5.2)";
            let at = self.ast.expr(e).span;
            let d = Diagnostic::new(Stage::Modes, Code::E0703, at, message);
            self.report(d.with_fix(self.unmark(span.file, span.start, "move")));
        }
        self.expr(r, e, Pos::Read);
    }

    /// R-198: `move` (at `m`) on `e`, no place, at `pos`: E0711 at any
    /// position, with the candidate of `marks.rs`.
    pub(super) fn needs_a_place(&mut self, e: ExprId, m: u32, pos: Pos) {
        if !self.reports {
            return;
        }
        let d = Diagnostic::new(Stage::Modes, Code::E0711, self.ast.expr(e).span, MOVE_NEEDS_A_PLACE);
        let fix = self.unplaced(e, m, pos);
        self.report(fix.into_iter().fold(d, Diagnostic::with_fix));
    }

    /// The candidate that writes `move` before `e` (outside its parentheses:
    /// a mark is not written in them, §5.2), of the place `p`. None when a
    /// `for` or a guard holds the whole of its root, which the `move` moves
    /// (a field taken out too, S-85): it would leave an E0715 of this stage
    /// (§18.1).
    fn add_move(&self, e: ExprId, p: &Place) -> Option<Fix> {
        if self.holder(&Place { root: p.root, proj: Vec::new() }).is_some() {
            return None;
        }
        let span = self.ast.outer_span(e);
        Some(Fix::insert("add `move`", span.file, span.start, "move "))
    }

    /// The candidate that removes the mark `word` at `m` and the blanks
    /// after it (not a comment, which is no part of the mark).
    pub(super) fn unmark(&self, file: FileId, m: u32, word: &str) -> Fix {
        let after = &self.text[m as usize + word.len()..];
        let end = self.text.len() - after.trim_start_matches([' ', '\t']).len();
        Fix::delete(format!("remove `{word}`"), Span::new(file, m, end as u32))
    }
}
