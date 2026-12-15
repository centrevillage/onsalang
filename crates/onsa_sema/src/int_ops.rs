//! Checked integer arithmetic shared by type positions and the interpreter
//! (§3.4, §4.5). Operands are Onsa integers, at most 64 bits wide.

use crate::ty::IntKind;
pub use onsa_syntax::constexpr::IntOp;

#[derive(Debug)]
pub enum IntPanic {
    Overflow { x: i128, sym: &'static str, y: i128, k: IntKind },
    NegOverflow { x: i128 },
    DivOverflow { x: i128, y: i128 },
    DivZero,
}

impl IntPanic {
    pub fn message(&self) -> String {
        match self {
            Self::Overflow { x, sym, y, k } => format!("integer overflow in `{x} {sym} {y}` ({})", k.name()),
            Self::NegOverflow { x } => format!("integer overflow in `-{x}`"),
            Self::DivOverflow { x, y } => format!("integer overflow in `{x} / {y}`"),
            Self::DivZero => "division by zero".into(),
        }
    }
}

pub fn checked(op: IntOp, k: IntKind, x: i128, y: i128) -> Result<i128, IntPanic> {
    let (exact, sym) = match op {
        IntOp::Add => (x.checked_add(y), "+"),
        IntOp::Sub => (x.checked_sub(y), "-"),
        IntOp::Mul => (x.checked_mul(y), "*"),
        IntOp::Div | IntOp::Rem if y == 0 => return Err(IntPanic::DivZero),
        IntOp::Div => {
            let q = x / y;
            return k.in_range(q).then_some(q).ok_or(IntPanic::DivOverflow { x, y });
        }
        // MIN % -1 is 0 (§3.4, R-19).
        IntOp::Rem => return Ok(x % y),
    };
    exact.filter(|&r| k.in_range(r)).ok_or(IntPanic::Overflow { x, sym, y, k })
}

pub fn neg(k: IntKind, x: i128) -> Result<i128, IntPanic> {
    k.in_range(-x).then_some(-x).ok_or(IntPanic::NegOverflow { x })
}
