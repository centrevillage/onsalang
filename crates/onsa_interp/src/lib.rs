//! Interpreter for Onsa Core; the reference semantics (M3, T3-7).
//!
//! A tree walker over [`onsa_core::Module`]. Numerics follow spec §3.4 and
//! §13.4 exactly: `F32` arithmetic stays in `f32`, integer operators are
//! checked / wrapping / saturating per instruction, every index is
//! bounds-checked, and a panic (§9.2) unwinds to the nearest call made from
//! outside the interpreter (a test, a `const` initializer, a tool).
//!
//! # Places and aliasing
//!
//! Every local lives in a [`Slot`]; an `inout` parameter is an alias of the
//! caller's place (slot + projections), so writes through it land in the
//! caller's storage. `Span` values carry their slot too (see `value.rs`).
//!
//! # Decisions recorded for the spec (S-25)
//!
//! - `round` is round-half-to-even (IEEE `roundToIntegralTiesToEven`, like
//!   the `round_from` conversions of §3.3, WASM `nearest`, C `rint` under the
//!   default rounding mode). Half-away-from-zero is not available.
//! - `min` / `max` return NaN when either operand is NaN (WASM / JS
//!   semantics; the C backend must not use `fminf`), `min(-0.0, 0.0)` is
//!   `-0.0` and `max(-0.0, 0.0)` is `0.0`.

mod calls;
pub mod consts;
mod exec;
mod numeric;
mod place;
mod prim;
mod std_fns;
pub mod value;

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use onsa_core::{Bounds, CTy, ConstId, FnId, Module, PanicOrigin, TyKind};
use onsa_diag::{Diagnostic, Span};

use calls::ConstState;
use place::{ArgVal, PlaceRef};
pub use std_fns::unsupported;
pub use value::{ArrayData, Proj, Slot, SpanRef, Value, show, show_as, slot, zero};

/// A panic of the program (spec §9.2, and a call beyond the depth limit of
/// §12.5) with the position of the instruction that raised it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Panic {
    pub message: String,
    pub span: Span,
    /// The calls the panic went out of, innermost first, up to the entry of
    /// the evaluation (the body of a `test`): what `onsa test --json` reports
    /// as `calls` (spec §18.1, S-233). Reading a `const` is not a call, so the
    /// calls of its initializer come before the calls around the read, and
    /// the read itself has no position: the form until W9-03 makes a panic
    /// of an initializer the E0419 of §6.6.
    pub calls: Vec<CallSite>,
    /// A failed `assert` (of Core, or of `std.dsp.test.assert_near`) or
    /// another panic: what the message cannot tell (X9-36).
    pub origin: PanicOrigin,
    /// The `Show` strings of the two values a failed `assert` compared,
    /// each cut when long (§18.1, S-1261).
    pub shown: Option<[String; 2]>,
}

/// A call a panic went out of ([`Panic::calls`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CallSite {
    /// The position of the call expression in Core (the call of the source,
    /// or the flow's own position for a call a flow's generated function
    /// makes to another of the same flow).
    pub span: Span,
    /// The function called: none of the body of an anonymous function
    /// written in the call and expanded (`ExprKind::Build::call`, R-363).
    pub callee: Option<FnId>,
}

/// A form this version of the interpreter cannot run: E0200 (spec §18.1,
/// S-224). [`unsupported`] finds every one in a module before it runs; an
/// evaluation that reaches one stops with it. Today the one kind is a call of
/// a `std` `target fn` whose primitive the interpreter does not provide
/// ([`supports`](prim::supports)).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    /// The qualified name of the `std` function (`std.test.gen.f32`).
    pub std_fn: String,
    pub span: Span,
}

impl Unsupported {
    /// Its E0200 (spec §18.1, S-224): the one place that words the feature
    /// and the note.
    pub fn diagnostic(&self) -> Diagnostic {
        onsa_diag::unsupported::Feature::InterpreterStdFn.diagnostic(
            onsa_diag::Stage::Build,
            self.span,
            &[&self.std_fn],
        )
    }
}

/// Why an evaluation gave no value.
///
/// A failure of the interpreter itself (a value of the wrong type, a place
/// that does not exist, control flow that escapes a function: a state the
/// Core verifier should have ruled out) is neither: it is an internal error
/// (S-67, R-92, R-137) that unwinds through [`onsa_diag::internal::bug`] to
/// the guard of the caller (`onsa_driver::guard`). Every entry runs under one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Failure {
    Panic(Panic),
    Unsupported(Unsupported),
}

impl Failure {
    /// The position of the failure.
    pub fn span(&self) -> Span {
        match self {
            Failure::Panic(p) => p.span,
            Failure::Unsupported(u) => u.span,
        }
    }
}

/// Non-local control flow inside the interpreter. A failure is boxed: a
/// `Signal` is a part of every result of [`Interp::eval`], and its size is in
/// the frames the stack keeps for a level of nesting (see [`MAX_CALL_DEPTH`]).
#[derive(Debug)]
enum Signal {
    Fail(Box<Failure>),
    Return(Value),
    /// Out of the loop past `n` bodies of loops (`StmtKind::Break`).
    Break(u32),
    Continue(u32),
    /// Out of the innermost `Exits`, with its value.
    Leave(Value),
}

impl Signal {
    /// Out of the body of a loop it does not leave: a jump past it is past
    /// one body fewer. The condition of a loop is out of its body (§7), so
    /// a jump of it is not this.
    fn out_of_loop(self) -> Signal {
        debug_assert!(!matches!(self, Signal::Break(0) | Signal::Continue(0)), "a jump of the loop left past it");
        match self {
            Signal::Break(n) => Signal::Break(n - 1),
            Signal::Continue(n) => Signal::Continue(n - 1),
            s => s,
        }
    }
}

type R<T> = Result<T, Signal>;

fn panic<T>(span: Span, msg: impl Into<String>) -> R<T> {
    panic_from(PanicOrigin::Panic, span, msg)
}

/// An index out of range: a panic of the program (§18.1), or an internal
/// error at one known in range (S-196: the length check of `process` let it
/// through).
fn out_of_range<T>(bounds: Bounds, span: Span, msg: String) -> R<T> {
    match bounds {
        Bounds::Checked => panic(span, msg),
        Bounds::Known => internal(span, format!("{msg}, at an index known in range (S-196)")),
    }
}

fn panic_from<T>(origin: PanicOrigin, span: Span, msg: impl Into<String>) -> R<T> {
    let p = Panic { message: msg.into(), span, calls: Vec::new(), origin, shown: None };
    Err(Signal::Fail(Box::new(Failure::Panic(p))))
}

/// The interpreter found a state it cannot be in at `span`: an internal
/// error (S-67), never a panic of the program (R-137).
#[cold]
#[inline(never)]
#[track_caller]
fn internal(span: Span, msg: impl Into<String>) -> ! {
    onsa_diag::internal::bug(Some(span), msg)
}

/// The upper limit of the call depth (spec §12.5, S-222, R-05, R-112): the
/// calls nested in one evaluation, which starts at depth 0 (the body of a
/// `test`, a `const` initializer, any other entry from outside the
/// interpreter). Calls 1 to 128 run; the 129th is a panic of the program, at
/// that call. A tail call counts; reading a `const` is not a call, and its
/// initializer is an evaluation of its own, from 0. The same in every build.
///
/// The stack it needs (R-05: measured, `heavy_measure_the_stack_of_calls_and_levels`
/// in the unit tests prints it). The interpreter runs on a thread with
/// [`onsa_diag::stack::STACK_SIZE`] (160 MiB) of stack, and the safety net keeps
/// [`STACK_RESERVE`] (4 MiB) of it, so a call may use 156 MiB / 128 = 1.2 MiB
/// before the net comes before the limit. What a call uses is its body's
/// frames down to the next call: the expressions around that call nest up to
/// 256 levels (spec §2.5, S-183), which lower to up to
/// `onsa_core::CORE_DEPTH_LIMIT` Core nodes. Measured on aarch64-apple-darwin
/// (debug 2026-11-30, with `onsa_core` at `opt-level = 1` too, W8-03 C4c1;
/// release 2026-10-08, again after W2-03), bytes of stack,
/// with `onsa_interp` at `opt-level = 1` in the dev profile (`Cargo.toml`):
///
/// | | debug | release |
/// |---|---|---|
/// | one call, no nesting (`1 + f(n - 1)`) | 0.4 K | 0.7 K |
/// | one level of `0 + (x)` | 0.3 K | 0.3 K |
/// | one level of `(x, 0).0` | 0.7 K | 0.7 K |
/// | one level of `match`, `[x][0]` (the most) | 0.6–0.8 K | 0.7–0.8 K |
///
/// The arms of [`Interp::eval`] take the expression, not its span: a span
/// passed by value kept `eval`'s frame under each level (W2-03 measured 0.6 K
/// a level of `0 + (x)` that way).
///
/// So 128 calls, each under 256 levels of the most expensive kind made by
/// hand (one or two Core nodes a level), use 26 MB in debug and 27 MB in
/// release (the unit tests `the_limit_comes_before_the_net_under_256_levels`
/// and `heavy_measure_the_stack_of_calls_and_levels`). A level of the source
/// lowers to up to 11 nodes, of less stack each: a level of a guarded arm of
/// a `match` takes 1.25 K and of a `match` on a call 1.34 K (debug,
/// 2026-12-11, R-594, measured by the memory of `onsa test`), so 128 calls
/// under 256 levels of them use up to about 43 MiB, about a quarter of the
/// 156 MiB (of 11 nodes a level, estimated 1.6 K: 51 MiB, a third).
/// Without the `opt-level` the debug build uses 4.2 K a call and up to 5.1 K
/// a level. The guarantee in every environment (the evaluator keeps its own
/// stack) is W9-03's.
pub const MAX_CALL_DEPTH: u32 = 128;

/// The safety net under [`MAX_CALL_DEPTH`] (R-05): every call and every entry
/// checks the stack left to the thread ([`onsa_diag::stack::remaining`]), and
/// below this many bytes it stops with an internal error (S-67), not a signal.
/// With a right limit the limit comes first and the net is never reached by
/// calls; reaching it means the limit does not fit the stack, a bug of the
/// compiler.
///
/// The reserve is also the most stack one stretch between two checks may use:
/// the body of one function down to its next call, up to
/// `onsa_core::CORE_DEPTH_LIMIT` Core nodes of [`STACK_PER_NODE`] each
/// (asserted below; 3.3 MiB). That holds with the `opt-level` of the dev
/// profile: without it a level took up to 5.1 K.
///
/// The nested evaluations of `const`s (a `const` read in an initializer,
/// whose initializer reads another, ...) are not calls and have no limit
/// (S-222): every one checks the net at its entry, and a chain too long for
/// the stack stops with the internal error. A stand-in until W9-03 evaluates
/// the `const`s in the order of their dependencies, with no recursion.
pub const STACK_RESERVE: usize = 4 << 20;

/// The most stack the interpreter takes a Core node: a level of the most
/// expensive kind in the table of [`MAX_CALL_DEPTH`] is one or two nodes and
/// takes up to 0.8 K, in the release build and in the dev profile with
/// `onsa_interp` at `opt-level = 1` (`Cargo.toml`). Without that `opt-level`
/// the debug build takes up to 5.1 K a level, and this value does not hold
/// ([`STACK_RESERVE`]); the assert below ties the numbers, not that.
pub const STACK_PER_NODE: usize = 820;

// The reserve is a part of the stack of a command, and holds a stretch of
// the limit of Core nodes.
const _: () = assert!(STACK_RESERVE < onsa_diag::stack::STACK_SIZE);
const _: () = assert!(onsa_core::CORE_DEPTH_LIMIT as usize * STACK_PER_NODE <= STACK_RESERVE);

pub struct Interp<'m> {
    pub m: &'m Module,
    /// The kinds of the types of `m` ([`Interp::kind`]).
    kinds: &'m [TyKind],
    consts: Vec<RefCell<ConstState>>,
    /// Of each type of `m`, whether it is of the state of a flow
    /// ([`value::state_types`]).
    states: Vec<bool>,
    /// The calls nested in the current evaluation (see [`MAX_CALL_DEPTH`]).
    depth: Cell<u32>,
    /// The evaluations running: more than one when a `const` is evaluated
    /// inside another evaluation (only for the message of the safety net).
    evals: Cell<u32>,
    /// In the body of a wrapper (`FnDef::wrapper`), out of any call it makes;
    /// the function the last of those calls called, the callee of the call
    /// of the wrapper (S-1312).
    in_wrapper: Cell<bool>,
    wrapped: Cell<Option<FnId>>,
    /// The `Buf`s made (`Buf.zeroed`) and not dropped outside initializers.
    bufs: Cell<i64>,
    /// Remaining steps of this initializer, unlimited outside one (§12.5).
    steps: Cell<Option<u32>>,
}

impl<'m> Interp<'m> {
    pub fn new(m: &'m Module) -> Interp<'m> {
        Interp {
            m,
            kinds: m.tys.kinds(),
            consts: m.consts.iter().map(|_| RefCell::new(ConstState::Unevaluated)).collect(),
            states: value::state_types(m),
            depth: Cell::new(0),
            evals: Cell::new(0),
            in_wrapper: Cell::new(false),
            wrapped: Cell::new(None),
            bufs: Cell::new(0),
            steps: Cell::new(None),
        }
    }

    /// The `Buf`s made and not dropped yet, of no initializer of a `const`,
    /// which drops nothing (W8-04, decision 7): `onsa test` requires a test
    /// that passes to leave it as it was (`onsa_driver::testing`).
    pub fn bufs(&self) -> i64 {
        self.bufs.get()
    }

    /// One `Buf` more made (`by` 1) or dropped (-1), out of a `const`.
    fn count_buf(&self, by: i64) {
        if self.steps.get().is_none() {
            self.bufs.set(self.bufs.get() + by);
        }
    }

    /// The kind of `t`, as [`Types::kind`](onsa_core::Types::kind) reads it,
    /// by the built-in index of a slice: in the dev profile this crate is
    /// optimized and `onsa_core` is not, and the index of its `Vec` is a call
    /// into its unoptimized code for most nodes the evaluator reads.
    #[inline]
    fn kind(&self, t: CTy) -> &'m TyKind {
        &self.kinds[t.index()]
    }

    pub fn fn_by_name(&self, name: &str) -> Option<FnId> {
        self.m.fns.iter().position(|f| f.name == name).map(|i| FnId(i as u32))
    }

    /// Call a function with by-value arguments (an `inout` parameter gets a
    /// fresh slot, so the caller does not see its writes; use
    /// [`Interp::call_inout`] for that).
    ///
    /// A call from outside is the entry of an evaluation: its body is at
    /// depth 0 (spec §12.5). Every entry runs on a thread with the stack of a
    /// command ([`onsa_diag::stack`]); on another thread it stops with an
    /// internal error (S-67). A host without such a thread (the browser's
    /// IDE, `onsa_web`) needs another way to bound the stack before it runs
    /// the interpreter: the evaluator with its own stack of W9-03, or a
    /// [`onsa_diag::stack::remaining`] of its own.
    pub fn call(&self, fn_: FnId, args: Vec<Value>) -> Result<Value, Failure> {
        let site = self.m.fn_(fn_).span;
        let args = args.into_iter().map(ArgVal::Val).collect();
        self.enter(site, || self.run_body(fn_, args)).map_err(|s| Self::failure_of(s, site))
    }

    /// Call with an `inout` first argument held in `state` (flows: `process(inout s, ...)`).
    pub fn call_inout(&self, fn_: FnId, state: &Slot, rest: Vec<Value>) -> Result<Value, Failure> {
        let mut args = vec![ArgVal::Place(PlaceRef { root: state.clone(), projs: Vec::new() })];
        args.extend(rest.into_iter().map(ArgVal::Val));
        let site = self.m.fn_(fn_).span;
        self.enter(site, || self.run_body(fn_, args)).map_err(|s| Self::failure_of(s, site))
    }

    /// Value of a `const` (evaluated on first use; T3-9), from wherever it is
    /// read: its initializer is an evaluation of its own (spec §12.5).
    pub fn const_value(&self, id: ConstId) -> Result<Value, Failure> {
        let at = self.m.const_(id).init.span;
        self.const_val(id).map_err(|s| Self::failure_of(s, at))
    }
}

/// A fresh slot holding `v` (for callers that build `inout` state).
pub fn new_slot(v: Value) -> Slot {
    Rc::new(RefCell::new(v))
}

#[cfg(test)]
mod tests;
