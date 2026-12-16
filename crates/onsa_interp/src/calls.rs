//! Calls and the entries of an evaluation: the call depth (spec §12.5), the
//! safety net of the stack, and the evaluation of the `const`s.

use std::cell::Cell;

use onsa_core::{ConstId, ConstInit, FnId, Mode, Outcome, ResultBy, ResultLocal};
use onsa_diag::Span;

use crate::place::{ArgVal, Frame, Loc};
use crate::value::{Slot, Value, slot, unset};
use crate::{CallSite, Failure, Interp, MAX_CALL_DEPTH, R, STACK_RESERVE, Signal, internal, panic};

const MAX_STEPS: u32 = 1 << 20;

pub(super) enum ConstState {
    Unevaluated,
    Failed,
    /// Its value, read in place by a chain on it ([`Interp::const_slot`]).
    Done(Slot),
}

/// Where the safety net is checked.
#[derive(Clone, Copy)]
enum Check {
    /// A call nested in an evaluation.
    Call,
    /// The entry of an evaluation (a call from outside, a `const`).
    Entry,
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
    /// What an entry at `at` gives back: only a failure leaves an entry
    /// (`run_body` handles returns from functions).
    pub(super) fn failure_of(s: Signal, at: Span) -> Failure {
        match s {
            Signal::Fail(f) => *f,
            Signal::Return(_) | Signal::Break(_) | Signal::Continue(_) | Signal::Leave(_) => {
                internal(at, "control flow escaped an evaluation")
            }
        }
    }

    pub(super) fn const_val(&self, id: ConstId) -> R<Value> {
        Ok(self.const_slot(id)?.borrow().clone())
    }

    /// The slot of the value of `id` ([`Interp::const_val`]), which a chain
    /// on it reads in place, its leaf copied only (W8-04 U9). Read only:
    /// Core writes no `const` (V-05), and no place in it is given out.
    pub(super) fn const_slot(&self, id: ConstId) -> R<Slot> {
        match &*self.consts[id.0 as usize].borrow() {
            ConstState::Done(s) => return Ok(s.clone()),
            ConstState::Failed => return Err(Signal::Fail(Box::new(Failure::Upstream(self.m.const_(id).span)))),
            ConstState::Unevaluated if self.steps.get().is_some() => {
                internal(self.m.const_(id).span, "constant read before its turn in evaluation order")
            }
            ConstState::Unevaluated => {}
        }
        // Outside evaluation materialize the recorded value once on demand.
        self.check_stack(self.m.const_(id).span, Check::Entry);
        self.load_const(id)
    }

    /// One top-level initializer (§12.5). Every dependency has a result.
    pub(super) fn eval_const(&self, id: ConstId) -> Result<Slot, Failure> {
        let at = self.m.const_(id).span;
        self.enter(at, || {
            self.steps.set(Some(MAX_STEPS));
            self.load_const(id)
        })
        .map_err(|s| Self::failure_of(s, at))
    }

    fn load_const(&self, id: ConstId) -> R<Slot> {
        let c = self.m.const_(id);
        let result = match c.init() {
            Some(ConstInit::Expr(e)) => self.eval(&mut Frame::new(Vec::new()), e),
            Some(ConstInit::Fn(g)) => self.run_body(*g, Vec::new()),
            None => match *c.outcome().unwrap() {
                Outcome::Value(v) => Ok(crate::consts::restore(self, v, c.span)),
                Outcome::Deferred(d) => return panic(d.at, &self.m.messages[d.msg.0 as usize]),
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

    /// The entry of an evaluation at `at` (spec §12.5): `f` counts its calls
    /// from depth 0, and the depth of the evaluation that was running comes
    /// back after it, also when an internal error unwinds. The one place an
    /// evaluation starts; [`Interp::call_with`] is the one place a call is
    /// counted.
    pub(super) fn enter<T>(&self, at: Span, f: impl FnOnce() -> R<T>) -> R<T> {
        self.check_stack(at, Check::Entry);
        let _back = DepthBack { depth: &self.depth, saved: self.depth.replace(0), steps: &self.steps };
        f()
    }

    /// The safety net (see [`STACK_RESERVE`]) at a call or an entry at `at`.
    #[inline(always)]
    fn check_stack(&self, at: Span, check: Check) {
        match onsa_diag::stack::remaining() {
            Some(left) if left >= STACK_RESERVE => {}
            left => self.out_of_stack(at, check, left),
        }
    }

    #[cold]
    #[inline(never)]
    fn out_of_stack(&self, at: Span, check: Check, left: Option<usize>) -> ! {
        let Some(left) = left else {
            onsa_diag::internal::bug(
                Some(at),
                "the interpreter runs on a thread without the stack of a command (`onsa_diag::stack`)",
            )
        };
        let used = onsa_diag::stack::STACK_SIZE - left;
        let message = match check {
            Check::Call => format!(
                "the interpreter has used {used} bytes of stack at a call depth of {}, below the limit of \
                     {MAX_CALL_DEPTH}: the limit does not fit the stack",
                self.depth.get()
            ),
            Check::Entry => format!("an evaluation starts with only {left} bytes of stack left"),
        };
        onsa_diag::internal::bug(Some(at), message)
    }

    /// A call of `fn_` made at `site`, nested in an evaluation: the one place
    /// the call depth is counted (spec §12.5).
    ///
    /// Each frame on the way down a recursion (this one, [`Interp::exec_block`],
    /// [`Interp::exec`], [`Interp::eval`] and the arm of `eval` that holds the
    /// call) is kept small: an arm with more locals, or a message to format, is
    /// a function of its own, off the way down (R-05).
    pub(super) fn call_with(&self, fn_: FnId, args: Vec<ArgVal>, site: Span) -> R<Value> {
        // S-1312 (§12.5): a wrapper is no call of its own; the call its body
        // makes is the call of the wrapper, counted and placed there.
        if self.in_wrapper.replace(false) {
            let r = self.run_body(fn_, args);
            self.in_wrapper.set(true);
            self.wrapped.set(Some(fn_));
            return r;
        }
        // The limit comes before the safety net, so a right limit is reached
        // first.
        if self.depth.get() >= MAX_CALL_DEPTH {
            return depth_limit(site);
        }
        self.spend(1, site)?;
        self.check_stack(site, Check::Call);
        self.depth.set(self.depth.get() + 1);
        self.in_wrapper.set(self.m.fn_(fn_).wrapper);
        self.wrapped.set(None);
        let r = self.run_body(fn_, args);
        self.in_wrapper.set(false);
        self.depth.set(self.depth.get() - 1);
        // Of a wrapper, the function it called, as a call by name records it.
        let callee = self.wrapped.take().filter(|_| self.m.fn_(fn_).wrapper).unwrap_or(fn_);
        match r {
            Err(Signal::Fail(e)) => Err(out_of_call(e, site, Some(callee))),
            r => r,
        }
    }

    /// The body of `fn_` with its parameters bound to `args`, not counted.
    #[inline(always)]
    pub(super) fn run_body(&self, fn_: FnId, args: Vec<ArgVal>) -> R<Value> {
        let f = self.m.fn_(fn_);
        let Some(body) = &f.body else { return self.no_body(fn_) };
        let mut frame = self.bind_params(fn_, args)?;
        match self.exec_block(&mut frame, body) {
            Ok(v) | Err(Signal::Return(v)) => Ok(v),
            Err(Signal::Break(_) | Signal::Continue(_) | Signal::Leave(_)) => {
                internal(f.span, "a `break`, `continue` or `leave` outside its loop or `Exits`")
            }
            Err(e) => Err(e),
        }
    }

    /// A call of a function without a body: lowering turns every call of a
    /// `target fn` into a primitive or E0200 (`lower/body/call.rs`
    /// `lower_target_call`), so Core never calls one (an internal error, S-67).
    #[cold]
    #[inline(never)]
    fn no_body(&self, fn_: FnId) -> R<Value> {
        let f = self.m.fn_(fn_);
        internal(f.span, format!("a call of `{}`, which has no body", f.name))
    }

    /// The frame of a call of `fn_`, with the parameters bound to `args`, and
    /// the local of the result made field by field with no part written.
    #[inline(never)]
    fn bind_params(&self, fn_: FnId, args: Vec<ArgVal>) -> R<Frame> {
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
                (_, ArgVal::Place(pr)) => Loc::Slot(slot(self.read(&pr, f.span)?)),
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
    panic(at, format!("the evaluation exceeded the step limit of {MAX_STEPS}"))
}

/// The panic of a call beyond [`MAX_CALL_DEPTH`] (spec §12.5), at the call.
#[cold]
#[inline(never)]
fn depth_limit(site: Span) -> R<Value> {
    panic(site, format!("the call depth reached its limit of {MAX_CALL_DEPTH}"))
}
