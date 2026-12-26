//! The writes (§5.1, §5.2, §7): the target of an
//! assignment, an `inout` argument and the receiver of an `inout self`
//! method. A place that cannot be changed is E0701 (with R-161's candidate
//! when `var` is the one fix); a write to a place that can changes the state
//! (§7, S-789). An erroneous write changes nothing (§18.1: a later
//! diagnostic is then no symptom of it).

use std::collections::BTreeMap;

use onsa_diag::internal::bug;
use onsa_diag::{Code, Diagnostic, Edit, Fix, Span, Stage};
use onsa_syntax::ast::{ExprId, PatKind, StmtKind};

use super::check::{Changed, Walker};
use super::flow::Run;
use super::place::{Place, Proj, place_of};
use super::state::Status;
use super::walk::Pos;
use crate::Kind;
use crate::binding::{Bind, Head};
use crate::body::{LocalId, LocalKind};
use crate::names::body::{BindingKind, Origin};
use crate::sources::written;

/// What writes a place.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum How {
    Assign(ExprId),
    Inout,
    /// The receiver of an `inout self` method (`x.fill!(0.0)`).
    Bang,
}

/// What a change is of (S-1325): a direct argument or receiver passed to
/// the callee (`inout`, the receiver of `!`, `move`), which makes the
/// bindings derived from its place unusable after the call (§7, S-796;
/// `exclusive`'s, not compared again with its places,
/// [`Walker::changed_in_args`]); or any other, made where it is written (a
/// statement or a tail in an argument, the rest of a path taken out, `?`,
/// an inner call).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Of {
    Arg,
    Other,
}

impl How {
    /// The words of an E0701 of the write.
    pub(super) fn verb(self) -> &'static str {
        match self {
            How::Assign(_) => "cannot assign to this place",
            How::Inout => "cannot pass as `inout` this place",
            How::Bang => "cannot call an `inout self` method on this place",
        }
    }
}

impl Walker<'_> {
    /// The write `how` of `target`, after evaluating the place and any
    /// assigned value (§3.5). An assignment drops the value its place held (R-32,
    /// `Walker::overwrite`). A whole local assigned is live again, and not read; any
    /// other write reads its place first (an E0704 of a moved or stale root,
    /// S-789). A value captured is not written (R-25). An `inout` argument
    /// and a receiver change their place after the call (§7, S-796). A place
    /// a borrowed `for` or a guard holds is not written, after the E0701
    /// (E0715, `frozen.rs`). A partial view writes its base (§5.2: whether it
    /// can, by its root), walked as the call of `slice` it is. A write of the
    /// place of an owned head open is recorded (R-548, `frozen.rs`).
    pub(super) fn write_place(&mut self, r: &mut Run, target: ExprId, how: How) {
        let at = self.ast.expr(target).span;
        let Some(place) = self.written_place(target) else {
            let message = match how {
                How::Assign(_) => bug(Some(at), "an assignment to no place (the types stage's E0415)"),
                How::Inout => {
                    "an `inout` argument must be a place (a `var`, an `inout` parameter, or a field / element of one), not a temporary (§5.2)"
                }
                How::Bang => "the receiver of an `inout self` method must be a place, not a temporary (§5.2)",
            };
            self.report(Diagnostic::new(Stage::Modes, Code::E0701, at, message));
            return self.expr(r, target, Pos::Read);
        };
        let assign = matches!(how, How::Assign(_));
        let (l, whole) = (place.root, assign && place.proj.is_empty());
        let of = if assign { Of::Other } else { Of::Arg };
        let live = self.eval_write(r, target, how, &place, whole);
        if self.captured(l) {
            return self.captured_write(l, at, how);
        }
        if !self.writable(l) {
            return self.read_only(l, at, how);
        }
        if self.held(&place, at, None) {
            return self.record(&place, at, of);
        }
        if !whole && !live {
            // Its E0704 above; overlapping another argument, the E0702 at it, first (S-799).
            return self.record(&place, at, of);
        }
        if assign {
            self.overwrite(r, (l, whole), target);
        }
        if whole {
            r.cur.change(l, |d| d.revive(l));
        }
        self.change(r, place, at, of);
    }

    /// Whether the root is live at the check: when evaluating an indexed
    /// place (§3.5), at the write for fields alone. A whole target is not read.
    fn eval_write(&mut self, r: &mut Run, target: ExprId, how: How, place: &Place, whole: bool) -> bool {
        let indexed = match how {
            How::Assign(value) if place.proj.contains(&Proj::Index) => Some(value),
            How::Assign(value) => {
                self.expr(r, value, Pos::Value);
                self.waits(r, value, Pos::Value);
                None
            }
            _ => None,
        };
        self.rewrites(place);
        let live = self.live(r, place);
        if !whole {
            self.expr(r, target, Pos::Read);
        }
        if let Some(value) = indexed {
            self.assigned_value(r, target, value);
        }
        live
    }

    /// The one place `target` writes ([`written`]: through its partial
    /// views, which add no step, R-482); none of a value that is no place.
    fn written_place(&self, target: ExprId) -> Option<Place> {
        match written(self.cx(), target)?.as_slice() {
            &[b] => place_of(self.ast, self.names, b),
            _ => None,
        }
    }

    /// The place `w` changes at `at`, now or (of an argument, `of`) after
    /// the call (§7, S-796: `g(inout o, len_of(b))` reads `b` before it).
    pub(super) fn change(&mut self, r: &mut Run, w: Place, at: Span, of: Of) {
        self.record(&w, at, of);
        match of {
            Of::Arg => self.inside.after_call.push((w, at)),
            Of::Other => self.changed(r, &w, at),
        }
    }

    /// The change of `w` at `at`, of `of`, in the arguments of a call, to
    /// compare with the places of the calls it is in (S-799); of a direct
    /// argument, marked with the call's depth.
    pub(super) fn record(&mut self, w: &Place, at: Span, of: Of) {
        if self.reports && self.inside.calls > 0 {
            let direct = (of == Of::Arg).then_some(self.inside.calls);
            self.inside.changes.push(Changed { place: w.clone(), at, direct, release: false });
        }
    }

    /// The place `w` changed at `at`: the bindings in scope a place of
    /// which overlaps it are unusable there (§7, S-803: kept once for each
    /// place).
    pub(super) fn changed(&mut self, r: &mut Run, w: &Place, at: Span) {
        let k = self.change_of(w);
        let deps = &self.deps;
        for &l in self.m.places[k as usize].1.along.keys().filter(|&&l| deps.in_scope(l, at)) {
            r.cur.change(l, |d| d.stale(l, Status::Stale { changes: BTreeMap::from([(k, at)]) }));
        }
    }

    /// The number of the change of `w` ([`super::check::Made::places`]), made once.
    pub(super) fn change_of(&mut self, w: &Place) -> u32 {
        let (deps, places) = (&self.deps, &mut self.m.places);
        *self.m.ids.entry(w.clone()).or_insert_with(|| {
            places.push((w.clone(), deps.change(w)));
            places.len() as u32 - 1
        })
    }

    /// The E0701 of the write `how` at `at` to a place of `l`, which cannot
    /// be changed (§5.1, §5.2, §5.4): by what `l` is.
    fn read_only(&mut self, l: LocalId, at: Span, how: How) {
        let local = &self.info.locals[l.0 as usize];
        let n = &local.name;
        let why = match (local.kind, local.state) {
            (LocalKind::SelfParam(_), _) => "`self` is borrowed; declare the method with `inout self`".to_string(),
            (LocalKind::Param(_) | LocalKind::ClosureParam(_), _) => {
                format!("`{n}` is a borrowed parameter; declare it `inout {n}`")
            }
            // No `var` for it to be (R-567).
            _ if self.names.bindings[l.0 as usize].kind == BindingKind::ParVar => {
                format!("`{n}` is the index of `par`, read-only")
            }
            (LocalKind::Let, Bind::Owned | Bind::Borrow { no_drop: true }) => {
                format!("`{n}` is immutable (`let`); declare it with `var`")
            }
            (_, Bind::Borrow { .. }) => format!("`{n}` is a borrow binding (§5.4), read-only"),
            (LocalKind::For { .. }, _) => format!("`{n}` is a `for` variable, read-only"),
            (LocalKind::MatchBind, _) => format!("`{n}` is a `match` binding, read-only"),
            (LocalKind::Let | LocalKind::Var, _) => {
                bug(Some(at), "a `let` or `var` that is neither owned nor borrowed")
            }
        };
        let d = Diagnostic::new(Stage::Modes, Code::E0701, at, format!("{}: {why} (§5.2)", how.verb()))
            .with_note(self.bound_at(l), "declared here");
        let fix = self.var_fix(l);
        self.report(fix.into_iter().fold(d, Diagnostic::with_fix));
    }

    /// R-161: the candidate that writes `var` for the `let` of `l`, only
    /// when it is the one fix and leaves no error of this stage
    /// (§18.1): (1) the `let` binds the name alone; (2) the write is not
    /// in an anonymous function that captures `l` (R-25's E0701 there, before
    /// this one); (3) `var`'s value is
    /// consumed, so not a second-class one and not a borrowed Affine one;
    /// (4) the `let` has no attribute; (5) no binding derives from `l`,
    /// which a write after `var` would leave unusable (§7).
    fn var_fix(&mut self, l: LocalId) -> Option<Fix> {
        let b = &self.names.bindings[l.0 as usize];
        let (Origin::Let(s), BindingKind::Let) = (b.origin, b.kind) else { return None };
        let StmtKind::Let { attrs, pat, .. } = &self.ast.stmt(s).kind else {
            bug(Some(self.ast.stmt(s).span), "the head of a `let` binding is no `let`")
        };
        let (bound, PatKind::Bind(name)) = (self.ast.pat(*pat), &self.ast.pat(*pat).kind) else { return None };
        if b.sites != [*pat] || !attrs.is_empty() || self.deps.read_or_held(l) {
            return None;
        }
        let owned = self.borrows(Head::Let(s)).is_none();
        match self.kind_of(self.info.locals[l.0 as usize].ty) {
            Some(Kind::Copy | Kind::Shared) => {}
            Some(_) if owned => {}
            _ => return None,
        }
        let span = self.ast.stmt(s).span;
        let word = Span::new(span.file, span.start, span.start + 3);
        let mut edits = vec![Edit::replace(word, "var")];
        // `var` is followed by a name, not a pattern: `let (p)` is `var p` (§5.1, R-598).
        if bound.parens > 0 {
            edits.push(Edit::delete(Span { end: name.span.start, ..bound.span }));
            edits.push(Edit::delete(Span { start: name.span.end, ..bound.span }));
        }
        self.text[span.start as usize..].starts_with("let").then(|| Fix::new("change `let` to `var`", edits))
    }
}
