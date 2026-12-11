//! The captures (§5.3, §5.4): an anonymous function is
//! walked once, in a frame of its own from a new state: it changes no state
//! outside, and what it captures is read-only, read from no state (no
//! E0704; its variables do not change during the call it is in, S-1305).
//! The body of a `par` outside a flow body reads what is outside as an
//! anonymous function captures it (§7), in a frame of the same kind.
//! What a frame captures is the record of the names stage
//! (`BodyInfo::captures`, in the order of the first reads; D-15).

use std::mem::replace;

use onsa_diag::internal::bug;
use onsa_diag::unsupported::Feature;
use onsa_diag::{Code, Diagnostic, Span, Stage};
use onsa_syntax::ast::{Ast, ExprId, ExprKind};

use super::check::Walker;
use super::flow::Run;
use super::walk::Pos;
use super::write::How;
use crate::Kind;
use crate::binding::Bind;
use crate::body::{BodyInfo, Capturer, LocalId};
use crate::names::body::{Origin, par_head};

/// An anonymous function or a `par` the walk is in, and the values it
/// captures that its body has read so far.
pub(super) struct Frame {
    of: ExprId,
    read: Vec<LocalId>,
}

impl Walker<'_> {
    /// The anonymous function `e` with the body `body`, walked by the walk
    /// that reports only (a loop's summary does not go in: it changes no
    /// state outside).
    pub(super) fn closure(&mut self, r: &mut Run, e: ExprId, body: ExprId) {
        if !self.reports {
            return;
        }
        // Its parameters, its outermost scope: their drop points at the end of its body (R-32).
        let ExprKind::Closure { params, .. } = &self.ast.expr(e).kind else { bug(None, "a closure that is not one") };
        let n = params.len() as u32;
        let params: Vec<_> =
            (0..n).filter_map(|param| self.origins.get(&Origin::Closure { closure: e, param }).copied()).collect();
        self.capturing(r, e, (params, Some(e), n), body);
    }

    /// The `par` `e` outside a flow body with the body `body` (§7): what it
    /// captures is read where it is, by every walk (a Dup value released
    /// before is used after, §5.2), then its body is walked as an anonymous
    /// function's, its index its parameter.
    pub(super) fn par(&mut self, r: &mut Run, e: ExprId, body: ExprId) {
        let (info, head) = (self.info, par_head(self.ast.expr(e).span, None));
        for &l in info.captures.get(&e).into_iter().flatten() {
            self.restore(r, l, (head, None, None));
        }
        if self.reports {
            let index = self.origins.get(&Origin::Par(e)).copied();
            self.capturing(r, e, (index.into_iter().collect(), None, 0), body);
        }
    }

    /// The frame of `e`, from a new state with the locals `params` and the
    /// `n` parameters of the anonymous function `closure` ([`Walker::start`]).
    fn capturing(&mut self, r: &mut Run, e: ExprId, params: (Vec<LocalId>, Option<ExprId>, u32), body: ExprId) {
        self.uncapturable(e);
        let run = self.start(params.0, params.1, params.2);
        let (outer, changes) = (replace(r, run), self.inside.changes.len());
        self.inside.frames.push(Frame { of: e, read: Vec::new() });
        self.expr(r, body, Pos::Return);
        self.ends(r, 0, self.ast.expr(body).span);
        self.inside.frames.pop();
        // Its body is not evaluated with the arguments it may be in (S-799);
        // that of a `par` changes nothing outside.
        self.inside.changes.truncate(changes);
        *r = outer;
    }

    fn captures(&self, e: ExprId) -> &[LocalId] {
        self.info.captures.get(&e).map_or(&[], |c| c.as_slice())
    }

    fn is_par(&self, e: ExprId) -> bool {
        is_par(self.info, self.ast, e)
    }

    /// `l` is a value an anonymous function or a `par` the walk is in captures.
    pub(super) fn captured(&self, l: LocalId) -> bool {
        self.inside.frames.iter().any(|f| self.captures(f.of).contains(&l))
    }

    /// The E0712 of the anonymous function or the `par` `e` (§5.3, §7):
    /// one, of the first value its body reads that cannot be captured
    /// (S-722): an `inout` parameter whatever its kind (§5.3), an Affine value.
    fn uncapturable(&mut self, e: ExprId) {
        let info = self.info;
        for &l in info.captures.get(&e).into_iter().flatten() {
            let local = &info.locals[l.0 as usize];
            let why = match local.state {
                Bind::Inout => "is an `inout` parameter",
                _ if self.kind_of(local.ty) == Some(Kind::Affine) => "is Affine",
                _ => continue,
            };
            let (at, message, note) = match self.is_par(e) {
                true => (
                    par_head(self.ast.expr(e).span, None),
                    format!(
                        "the body of `par` reads outer values as a closure captures them; `{}` {why} (§7)",
                        local.name
                    ),
                    "outer value declared here",
                ),
                false => (
                    self.ast.expr(e).span,
                    format!(
                        "a closure cannot capture an `inout` parameter or an Affine value; `{}` {why} (§5.3)",
                        local.name
                    ),
                    "captured value declared here",
                ),
            };
            let d = Diagnostic::new(Stage::Modes, Code::E0712, at, message);
            return self.report(d.with_note(local.span, note));
        }
    }

    /// `l` is read at `at`: at its first read in an anonymous function or a
    /// `par` that captures it (after the E0712 of the frame), a
    /// second-class value is E0710 (R-331, S-217, S-1029) and a Shared one E0200
    /// (R-85 (5), S-80: by its type, so a static value and a `T` with no
    /// bound too; S-1301 of a `par`); a Copy one is copied. The words are
    /// those of the innermost such frame.
    pub(super) fn read_captured(&mut self, l: LocalId, at: Span) {
        // Not in a loop's summary, which goes before the walk that reports.
        if !self.reports {
            return;
        }
        let (info, ast, mut first) = (self.info, self.ast, None);
        for f in &mut self.inside.frames {
            if info.captures.get(&f.of).is_some_and(|c| c.contains(&l)) && !f.read.contains(&l) {
                f.read.push(l);
                first = Some(is_par(info, ast, f.of));
            }
        }
        let ty = info.locals[l.0 as usize].ty;
        let Some(par) = first.filter(|_| info.locals[l.0 as usize].state != Bind::Inout) else { return };
        let d = match (self.class_of(ty), self.kind_of(ty), par) {
            (Some(class), _, false) => self.second_class_error(class, "captured", (at, false)),
            (Some(class), _, true) => self.second_class_error(class, "read in the body of `par`", (at, false)),
            (None, Some(Kind::Shared), false) => Feature::CapturedShared.diagnostic(Stage::Modes, at, &[]),
            (None, Some(Kind::Shared), true) => Feature::ParShared.diagnostic(Stage::Modes, at, &[]),
            _ => return,
        };
        self.report(d);
    }

    /// R-25: the write `how` at `at` to a place of `l`, which an anonymous
    /// function or a `par` the walk is in captures, is E0701 whatever `l`
    /// is: a value captured is read-only (§5.3, §7), `var` or not, so with
    /// no candidate. The words are those of the innermost such frame.
    pub(super) fn captured_write(&mut self, l: LocalId, at: Span, how: How) {
        let local = &self.info.locals[l.0 as usize];
        let inner = self.inside.frames.iter().rev().find(|f| self.captures(f.of).contains(&l));
        let (message, note) = match inner.is_some_and(|f| self.is_par(f.of)) {
            true => (
                format!("{}: `{}` is outside the body of `par`, read-only in it (§7)", how.verb(), local.name),
                "outer value declared here",
            ),
            false => (
                format!("{}: `{}` is captured by a closure, read-only (§5.3)", how.verb(), local.name),
                "captured value declared here",
            ),
        };
        let d = Diagnostic::new(Stage::Modes, Code::E0701, at, message);
        self.report(d.with_note(local.span, note));
    }
}

/// The frame `e` is a `par`'s, not an anonymous function's (D-15).
fn is_par(info: &BodyInfo, ast: &Ast, e: ExprId) -> bool {
    matches!(info.capturer(ast, e), Some(Capturer::Par { .. }))
}
