//! Emulate the target's floating-point environment (§15.5, S-156).
use crate::Value;
use onsa_core::BinOp;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FpMode {
    #[default]
    Strict,
    Ftz(Tiny),
}

/// Test for tininess before rounding (ARM) or after rounding to the
/// destination precision with an unbounded exponent (x86).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tiny {
    Before,
    After,
}

fn flush32(x: f32) -> f32 {
    if x.is_subnormal() { 0.0f32.copysign(x) } else { x }
}

fn flush64(x: f64) -> f64 {
    if x.is_subnormal() { 0.0f64.copysign(x) } else { x }
}

impl Value {
    pub(super) fn flush(&mut self) {
        match self {
            Self::F32(x) => *x = flush32(*x),
            Self::F64(x) => *x = flush64(*x),
            _ => {}
        }
    }
}

impl FpMode {
    pub(super) fn f32(self, x: f32) -> f32 {
        if self == Self::Strict { x } else { flush32(x) }
    }

    pub(super) fn f64(self, x: f64) -> f64 {
        if self == Self::Strict { x } else { flush64(x) }
    }

    pub(super) fn narrow(self, x: f64) -> f32 {
        let Self::Ftz(tiny) = self else { return x as f32 };
        let x = flush64(x);
        let r = x as f32;
        if r.abs() == f32::MIN_POSITIVE && tiny.below32(x.abs()) { 0.0f32.copysign(r) } else { flush32(r) }
    }
}

impl Tiny {
    pub(super) fn binary32(self, op: BinOp, x: f32, y: f32, calc: impl Fn(f32, f32) -> f32) -> f32 {
        let (x, y) = (flush32(x), flush32(y));
        let r = calc(x, y);
        if r.abs() == f32::MIN_POSITIVE && matches!(op, BinOp::Mul | BinOp::Div) {
            // Exact product, and enough precision for the quotient (53 >= 2*24+2).
            let (a, b) = (x.abs() as f64, y.abs() as f64);
            if self.below32(if op == BinOp::Mul { a * b } else { a / b }) {
                return 0.0f32.copysign(r);
            }
        }
        flush32(r)
    }

    pub(super) fn binary64(self, op: BinOp, x: f64, y: f64, calc: impl Fn(f64, f64) -> f64) -> f64 {
        let (x, y) = (flush64(x), flush64(y));
        let r = calc(x, y);
        if r.abs() == f64::MIN_POSITIVE && matches!(op, BinOp::Mul | BinOp::Div) {
            // With a normal divisor and |r| = MIN the numerator is at most
            // about 4, even for the largest divisor. Scaling cannot overflow.
            const SCALE: f64 = f64::from_bits((1023 + 600) << 52);
            let (a, b, m) = (x.abs() * SCALE, y.abs(), f64::MIN_POSITIVE * SCALE);
            let mul = op == BinOp::Mul;
            let below = match self {
                // Positive magnitudes: exact cancellation gives +0. A
                // negative residual keeps its sign even if rounded to -0.
                Tiny::Before if mul => a.mul_add(b, -m).is_sign_negative(),
                Tiny::Before => (-m).mul_add(b, a).is_sign_negative(),
                Tiny::After if mul => a * b < m,
                Tiny::After => a / b < m,
            };
            if below {
                return 0.0f64.copysign(r);
            }
        }
        flush64(r)
    }

    fn below32(self, x: f64) -> bool {
        const SCALE: f64 = (1u128 << 64) as f64;
        match self {
            Self::Before => x < f32::MIN_POSITIVE as f64,
            Self::After => ((x * SCALE) as f32) < f32::MIN_POSITIVE * SCALE as f32,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Interp;
    use onsa_core::{Module, Overflow};
    use onsa_diag::{FileId, Span};

    // §15.5: just below MIN the spacing with an unbounded exponent is
    // half the subnormal spacing. At the midpoint both machines flush.
    macro_rules! boundary {
        ($test:ident, $f:ident, $v:ident) => {
            #[test]
            fn $test() {
                let m = $f::MIN_POSITIVE;
                let u = $f::EPSILON;
                let module = Module::default();
                for (tiny, close) in [(Tiny::Before, 0.0), (Tiny::After, m)] {
                    let it = Interp::with_fp(&module, FpMode::Ftz(tiny));
                    for (op, x, y, want) in [
                        (BinOp::Mul, m, 1.0, m),
                        (BinOp::Mul, m, 1.0 - u / 2.0, 0.0),
                        (BinOp::Mul, m * (1.0 + u), 1.0 - u, close),
                        (BinOp::Mul, m, 0.5, 0.0),
                        (BinOp::Div, 2.0 * m, 2.0, m),
                        (BinOp::Div, m * (2.0 - u), 2.0, 0.0),
                        (BinOp::Div, m, 1.0 + u, 0.0),
                        (BinOp::Div, 1.0, 1.0 / m, m),
                    ] {
                        for (a, b) in [(x, y), (-x, y), (x, -y), (-x, -y)] {
                            let args = (Value::$v(a), Value::$v(b));
                            let at = Span::new(FileId(0), 0, 0);
                            let r = it.binary(op, Overflow::Checked, args.0, args.1, at).unwrap();
                            let Value::$v(v) = r else { unreachable!() };
                            let expected = want.copysign(a.signum() * b.signum());
                            assert_eq!(v.to_bits(), expected.to_bits(), "{tiny:?}: {a} {op:?} {b}");
                        }
                    }
                }
            }
        };
    }
    boundary!(boundary32, f32, F32);
    boundary!(boundary64, f64, F64);

    #[test]
    fn boundary_narrow() {
        let m = f32::MIN_POSITIVE;
        let u = f32::EPSILON as f64;
        for (tiny, close) in [(Tiny::Before, 0.0), (Tiny::After, m)] {
            for (delta, want) in [(0.0, m), (u / 4.0, close), (u / 2.0, 0.0), (u, 0.0)] {
                for sign in [-1.0f32, 1.0] {
                    let x = (sign * m) as f64 * (1.0 - delta);
                    assert_eq!(FpMode::Ftz(tiny).narrow(x).to_bits(), (sign * want).to_bits(), "{tiny:?}: {x}");
                }
            }
        }
    }
}
