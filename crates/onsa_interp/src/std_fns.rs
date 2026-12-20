//! The primitives the interpreter does not provide (S-69 (3)): the check of
//! a run before it starts; and the `std` `target fn`s it runs itself.

use onsa_core::prim::{GenOp, Prim};
use onsa_core::{EvalRoots, FloatKind, FnId, Module, PanicOrigin};
use onsa_diag::Span;

use crate::calls::out_of_call;
use crate::numeric::{bool_of, float_of};
use crate::prim::{args, supports};
use crate::random::Rng;
use crate::value::{self, Value};
use crate::{ArgVal, Failure, FpMode, Interp, R, Signal, Unsupported, internal, panic, panic_from};

/// The E0200 of a primitive the interpreter does not provide ([`supports`]):
/// each is a `std` declaration, which it names.
pub(super) fn unsupported_at(prim: &Prim, span: Span) -> Unsupported {
    match prim.std_name() {
        Some(std_fn) => Unsupported { std_fn, span },
        None => onsa_diag::internal::bug(Some(span), format!("the interpreter lacks `{}`", prim.name())),
    }
}

/// Check the selected entries in the graph before folding (§15.2).
pub fn unsupported(m: &Module, roots: &[FnId]) -> Vec<Unsupported> {
    let (uses, _) = m.graph.unsupported_in(EvalRoots::Functions(roots), supports);
    uses.into_iter().map(|(p, at)| unsupported_at(p, at)).collect()
}

impl<'m> Interp<'m> {
    /// [`Prim::AssertNear`] on its operands.
    pub(super) fn assert_near(&self, prim: &Prim, vs: &[Value], span: Span) -> R<Value> {
        let [a, b, tol] = args(prim, vs, span);
        let f = |v| float_of(v, FloatKind::F64, span);
        assert_near(f(a), f(b), f(tol), span)
    }

    /// A primitive the interpreter does not provide: the check before the
    /// run finds it first.
    pub(super) fn lacking(&self, prim: &Prim, span: Span) -> R<Value> {
        Err(Signal::Fail(Box::new(Failure::Unsupported(unsupported_at(prim, span)))))
    }
}

/// `std.dsp.test.assert_near(a, b, tol)` (spec §11.8, S-241): it passes when
/// `a == b || abs(a - b) <= tol` with the `F64` operations of §3.4; a `tol`
/// that is not finite and at least 0 (`-0.0` is 0) fails before `a` and `b`
/// are compared; a NaN fails. A failure is a panic at the call. The messages
/// are the ones the doc comment of `std/dsp/test.onsa` writes, with the values
/// in the `Show` form of §6.3 (`spec/tools.md` §4). Both failures are those of
/// an assertion ([`PanicOrigin::Assert`]), a bad `tol` too.
fn assert_near(a: f64, b: f64, tol: f64, span: Span) -> R<Value> {
    let show = |x: f64| value::show_scalar(&Value::F64(x));
    if !(tol.is_finite() && tol >= 0.0) {
        return panic_from(
            PanicOrigin::Assert,
            span,
            format!("assert_near: the tolerance {} is not a finite number at least 0", show(tol)),
        );
    }
    if a == b || (a - b).abs() <= tol {
        return Ok(Value::Unit);
    }
    panic_from(
        PanicOrigin::Assert,
        span,
        format!(
            "assert_near failed: {} and {} differ by {}, more than {}",
            show(a),
            show(b),
            show((a - b).abs()),
            show(tol)
        ),
    )
}

/// The two private fields of `Gen[T]`, also in a constant.
fn endpoints(g: &Value, at: Span) -> (&Value, &Value) {
    let Some([lo, hi]) = g.struct_fields() else { internal(at, "expected a generator") };
    (lo, hi)
}

pub(super) fn generator(op: GenOp, vs: &[Value], at: Span) -> R<Value> {
    let [a, b] = args(&Prim::Gen(op), vs, at);
    let valid = match (op, a, b) {
        (GenOp::U32, Value::U32(lo), Value::U32(hi)) => lo <= hi,
        (GenOp::F32, Value::F32(lo), Value::F32(hi)) => lo.is_finite() && hi.is_finite() && lo <= hi,
        (GenOp::Pair, a, b) => {
            let (al, ah) = endpoints(a, at);
            let (bl, bh) = endpoints(b, at);
            let pair = |x: &Value, y: &Value| Value::Tuple(vec![x.clone(), y.clone()]);
            return Ok(Value::Struct(vec![pair(al, bl), pair(ah, bh)]));
        }
        _ => internal(at, "wrong generator arguments"),
    };
    if !valid {
        return panic(at, "invalid generator range");
    }
    Ok(Value::Struct(vs.to_vec()))
}

fn draw(rng: &mut Rng, fp: FpMode, lo: &Value, hi: &Value, at: Span) -> Value {
    match (lo, hi) {
        (Value::U32(l), Value::U32(h)) => Value::U32(rng.u32_in(*l, *h)),
        (Value::F32(l), Value::F32(h)) => Value::F32(rng.f32_in(*l, *h, fp)),
        (Value::Tuple(l), Value::Tuple(h)) => {
            Value::Tuple(l.iter().zip(h).map(|(l, h)| draw(rng, fp, l, h, at)).collect())
        }
        _ => internal(at, "wrong generator endpoints"),
    }
}

impl Interp<'_> {
    /// The predicate cannot use Random, so this nested interpreter entry
    /// cannot itself enter another check (§8.5).
    pub(super) fn check(&self, vs: &[Value], at: Span, counted: bool) -> R<Value> {
        let [Value::U32(n), generator, p] = args(&Prim::Check, vs, at) else { internal(at, "expected a case count") };
        let (lo, hi) = endpoints(generator, at);
        let (g, caps) = match p {
            Value::Fn(g) => (*g, &[][..]),
            Value::Closure { fn_, caps } => (*fn_, caps.as_ref()),
            _ => internal(at, "expected a predicate"),
        };
        let mut rng = self.rng.get();
        for _ in 0..*n {
            let x = draw(&mut rng, self.fp.get(), lo, hi, at);
            let mut args = vec![ArgVal::Val(x.clone())];
            args.extend_from_slice(caps);
            if counted {
                self.begin_call(at)?;
            }
            let result = self.execute_body(g, args);
            if counted {
                self.end_call();
            }
            let failure = match result {
                Ok(v) if bool_of(&v, at) => continue,
                Ok(_) => panic_from(PanicOrigin::Assert, at, "check failed"),
                Err(Signal::Fail(e)) => Err(out_of_call(e, at, Some(g))),
                Err(s) => Err(s),
            };
            return failure.map_err(|mut s| {
                if let Signal::Fail(e) = &mut s
                    && let Failure::Panic(p) = &mut **e
                {
                    p.input = Some(self.shown(self.m.fn_(g).params[0].ty, &x));
                }
                s
            });
        }
        self.rng.set(rng);
        Ok(Value::Unit)
    }
}
