//! Call depth, step budgets and constant evaluation (§12.5).

use std::cell::Cell;

use onsa_core::{ConstId, ConstInit, FnId, Mode, Outcome, ResultBy, ResultLocal};
use onsa_diag::Span;

use crate::place::{ArgVal, Frame, Loc, PlaceRef};
use crate::value::{Slot, Value, slot, unset};
use crate::{CallSite, Failure, Interp, MAX_CALL_DEPTH, R, Signal, internal, panic};

pub(super) const MAX_STEPS: u32 = 1 << 20;

pub(super) enum ConstState {
    Unevaluated,
    Skipped,
    Deferred(Box<crate::Panic>),
    Failed,
    /// Its value, read in place by a chain on it ([`Interp::const_slot`]).
    Done(Slot),
}

/// Restore the depth and step budget even if an internal error unwinds
/// through an evaluation (P-1).
struct DepthBack<'a> {
    depth: &'a Cell<u32>,
    saved: u32,
    steps: &'a Cell<Option<u32>>,
}

impl Drop for DepthBack<'_> {
    fn drop(&mut self) {
        self.depth.set(self.saved);
        self.steps.set(None);
    }
}

impl<'m> Interp<'m> {
    /// What an entry at `at` gives back: only a failure leaves an entry.
    pub(super) fn failure_of(s: Signal, at: Span) -> Failure {
        match s {
            Signal::Fail(f) => *f,
            Signal::Return(_) | Signal::Break(_) | Signal::Continue(_) | Signal::Leave(_) => {
                internal(at, "control flow escaped an evaluation")
            }
        }
    }

    pub(super) fn const_val(&self, id: ConstId, span: Span) -> R<Value> {
        let r = PlaceRef { root: self.const_slot(id)?, projs: vec![] };
        self.read(&r, self.m.const_(id).ty, span)
    }

    /// The slot of the value of `id` ([`Interp::const_val`]), which a chain
    /// on it reads in place, its leaf copied only (W8-04 U9). Read only:
    /// places given out are read-only, as Core writes no `const` (V-05).
    pub(super) fn const_slot(&self, id: ConstId) -> R<Slot> {
        match &*self.consts[id.0 as usize].borrow() {
            ConstState::Done(s) => return Ok(s.clone()),
            ConstState::Deferred(p) => return crate::panic_from(p.origin, p.span, &p.message),
            ConstState::Skipped => internal(self.m.const_(id).span, "read of a constant without a value"),
            ConstState::Failed => return Err(Signal::Fail(Box::new(Failure::Upstream(self.m.const_(id).span)))),
            ConstState::Unevaluated if self.steps.get().is_some() => {
                internal(self.m.const_(id).span, "constant read before its turn in evaluation order")
            }
            ConstState::Unevaluated => {}
        }
        // Outside evaluation materialize the recorded value once on demand.
        self.load_const(id)
    }

    /// One top-level initializer (§12.5). Every dependency has a result.
    pub(super) fn eval_const(&self, id: ConstId) -> Result<Slot, Failure> {
        let at = self.m.const_(id).span;
        self.enter(|| {
            self.steps.set(Some(MAX_STEPS));
            self.load_const(id)
        })
        .map_err(|s| Self::failure_of(s, at))
    }

    fn load_const(&self, id: ConstId) -> R<Slot> {
        let c = self.m.const_(id);
        let result = match c.init() {
            Some(ConstInit::Expr(e)) => self.execute_expr(e),
            Some(ConstInit::Fn(g)) => self.execute_body(*g, Vec::new()),
            // Of the outcomes of its leaves, before any reader (`consts::evaluate`).
            Some(ConstInit::Fold(_)) => internal(c.span, "a fold read before its evaluation"),
            None => match *c.outcome().unwrap() {
                Outcome::Value(v) => Ok(crate::consts::restore(self, v, c.span)),
                Outcome::Deferred(d) => return crate::panic_from(d.origin, d.at, &self.m.messages[d.msg.0 as usize]),
                Outcome::Failed | Outcome::Skipped => internal(c.span, "read of a constant without a value"),
            },
        }
        .map(slot);
        *self.consts[id.0 as usize].borrow_mut() = match &result {
            Ok(s) => ConstState::Done(s.clone()),
            Err(_) => ConstState::Failed,
        };
        result
    }

    /// Charge an initializer before allocating an array or buffer, including all
    /// elements of a `Build`. Calls in its body count separately.
    pub(super) fn array_steps(&self, elem: onsa_core::CTy, n: u32, at: Span) -> R<()> {
        if self.steps.get().is_some() {
            self.spend(n.saturating_mul(self.m.facts(elem).leaves), at)?;
        }
        Ok(())
    }

    #[inline]
    pub(super) fn spend(&self, n: u32, at: Span) -> R<()> {
        if let Some(left) = self.steps.get() {
            let Some(rest) = left.checked_sub(n) else {
                return step_limit(at);
            };
            self.steps.set(Some(rest));
        }
        Ok(())
    }

    // ------------------------------------------------------------ calls

    /// The entry of an evaluation (spec §12.5): `f` counts its calls
    /// from depth 0, and the depth of the evaluation that was running comes
    /// back after it, also when an internal error unwinds. The one place an
    /// evaluation starts; [`Interp::begin_call`] is the one place a call is
    /// counted.
    pub(super) fn enter<T>(&self, f: impl FnOnce() -> R<T>) -> R<T> {
        self.started.set(true);
        let _back = DepthBack { depth: &self.depth, saved: self.depth.replace(0), steps: &self.steps };
        f()
    }

    pub(super) fn begin_call(&self, site: Span) -> R<()> {
        if self.depth.get() >= MAX_CALL_DEPTH {
            return depth_limit(site);
        }
        self.spend(1, site)?;
        self.depth.set(self.depth.get() + 1);
        Ok(())
    }

    pub(super) fn end_call(&self) {
        self.depth.set(self.depth.get() - 1);
    }

    /// A call of a function without a body: lowering turns every call of a
    /// `target fn` into a primitive or E0200 (`lower/body/call.rs`
    /// `lower_target_call`), so Core never calls one (an internal error, S-67).
    #[cold]
    #[inline(never)]
    pub(super) fn no_body(&self, fn_: FnId) -> ! {
        let f = self.m.fn_(fn_);
        internal(f.span, format!("a call of `{}`, which has no body", f.name))
    }

    /// The frame of a call of `fn_`, with the parameters bound to `args`, and
    /// the local of the result made field by field with no part written.
    #[inline(never)]
    pub(super) fn bind_params(
        &self,
        fn_: FnId,
        args: impl IntoIterator<Item = ArgVal, IntoIter: ExactSizeIterator>,
    ) -> R<Frame> {
        let args = args.into_iter();
        let f = self.m.fn_(fn_);
        if args.len() != f.params.len() {
            internal(f.span, format!("`{}` called with {} arguments", f.name, args.len()));
        }
        let mut frame = Frame::new(vec![None; f.locals.len()]);
        for (p, a) in f.params.iter().zip(args) {
            let loc = match (p.mode, a) {
                // Of a borrowed one, read only (R-383).
                (Mode::Inout | Mode::Borrow, ArgVal::Place(pr)) => Loc::Alias(pr),
                (_, ArgVal::Val(v)) => Loc::Slot(slot(v)),
                (_, ArgVal::Place(pr)) => Loc::Slot(slot(self.read(&pr, p.ty, f.span)?)),
            };
            frame.locals[p.local.0 as usize] = Some(loc);
        }
        if let Some(ResultLocal { local, by: ResultBy::Fields }) = f.ret_local {
            frame.locals[local.0 as usize] =
                Some(Loc::Slot(slot(unset(self.m, &self.states, f.locals[local.0 as usize].ty))));
        }
        Ok(frame)
    }
}

/// A failure that goes out of the call of `callee` at `site`: a panic
/// records it ([`crate::Panic::calls`]).
#[cold]
#[inline(never)]
pub(super) fn out_of_call(mut e: Box<Failure>, site: Span, callee: Option<FnId>) -> Signal {
    if let Failure::Panic(p) = &mut *e {
        p.calls.push(CallSite { span: site, callee });
    }
    Signal::Fail(e)
}

#[cold]
#[inline(never)]
fn step_limit(at: Span) -> R<()> {
    crate::panic_from(
        onsa_core::PanicOrigin::StepLimit,
        at,
        format!("the evaluation exceeded the step limit of {MAX_STEPS}"),
    )
}

/// The panic of a call beyond [`MAX_CALL_DEPTH`] (spec §12.5), at the call.
#[cold]
#[inline(never)]
fn depth_limit(site: Span) -> R<()> {
    panic(site, format!("the call depth reached its limit of {MAX_CALL_DEPTH}"))
}
