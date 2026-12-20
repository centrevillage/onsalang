//! The scalar types of the export boundary (spec §11.6, §14.2) as the tools
//! that drive the generated C hold them: the bytes a C program reads and
//! writes (little-endian, as C holds them), and the
//! comparison of spec §13.4. One codec for the conformance harness
//! ([`crate::conformance`]) and the host steps ([`crate::host`]).

use onsa_core::{CTy, FloatKind, IntKind, TyKind, Types};
use onsa_driver::backends::wire;
use onsa_interp::Value;
use onsa_interp::value::int_value;

/// A scalar type of the boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scalar {
    F32,
    F64,
    Int(IntKind),
    Bool,
    Char,
}

impl Scalar {
    /// Every scalar type of the boundary.
    pub const ALL: [Scalar; 12] = [
        Scalar::F32,
        Scalar::F64,
        Scalar::Int(IntKind::I8),
        Scalar::Int(IntKind::I16),
        Scalar::Int(IntKind::I32),
        Scalar::Int(IntKind::I64),
        Scalar::Int(IntKind::U8),
        Scalar::Int(IntKind::U16),
        Scalar::Int(IntKind::U32),
        Scalar::Int(IntKind::U64),
        Scalar::Bool,
        Scalar::Char,
    ];

    /// The type Core prints as `name` ([`Scalar::name`]): the one way from a
    /// type written in data (the test vectors' `OPS.tsv`) to its scalar.
    pub fn from_name(name: &str) -> Option<Scalar> {
        Scalar::ALL.into_iter().find(|s| s.name() == name)
    }

    pub fn of(ty: &TyKind) -> Option<Scalar> {
        Some(match ty {
            TyKind::Float(FloatKind::F32) => Scalar::F32,
            TyKind::Float(FloatKind::F64) => Scalar::F64,
            TyKind::Int(k) => Scalar::Int(*k),
            TyKind::Bool => Scalar::Bool,
            TyKind::Char => Scalar::Char,
            _ => return None,
        })
    }

    /// The built-in type, at the id it has in every table.
    pub fn ty(self) -> CTy {
        match self {
            Scalar::F32 => Types::float(FloatKind::F32),
            Scalar::F64 => Types::float(FloatKind::F64),
            Scalar::Int(k) => Types::int(k),
            Scalar::Bool => Types::BOOL,
            Scalar::Char => Types::CHAR,
        }
    }

    /// The C type the C backend spells this type with (`float`, `int32_t`):
    /// the check of a type the backend recorded for a value of this type.
    pub fn c_type(self) -> Option<&'static str> {
        onsa_backend_c::scalar_c(Types::builtin(self.ty())?)
    }

    /// The Onsa name (`F32`, `U8`), for messages: as Core prints the type.
    pub fn name(self) -> String {
        onsa_core::dump::type_name(&onsa_core::Module::default(), self.ty())
    }

    pub fn size(self) -> usize {
        match self {
            Scalar::F32 | Scalar::Char => 4,
            Scalar::F64 => 8,
            Scalar::Int(k) => k.bits() as usize / 8,
            Scalar::Bool => 1,
        }
    }

    pub fn zero(self) -> Value {
        match self {
            Scalar::F32 => Value::F32(0.0),
            Scalar::F64 => Value::F64(0.0),
            Scalar::Int(k) => int_value(k, 0),
            Scalar::Bool => Value::Bool(false),
            Scalar::Char => Value::Char('\0'),
        }
    }

    /// Whether `v` is a value of this type.
    pub fn holds(self, v: &Value) -> bool {
        match (self, v) {
            (Scalar::F32, Value::F32(_))
            | (Scalar::F64, Value::F64(_))
            | (Scalar::Bool, Value::Bool(_))
            | (Scalar::Char, Value::Char(_)) => true,
            (Scalar::Int(k), v) => v.int_kind() == Some(k),
            _ => false,
        }
    }

    /// The little-endian bytes of `v` (of this type), as C holds it.
    pub fn bytes(self, v: &Value, out: &mut Vec<u8>) {
        assert!(self.holds(v), "a {self:?} value expected, got {v:?}");
        wire::write(out, v);
    }

    /// The value of `b` (`self.size()` bytes, little-endian).
    pub fn read(self, mut b: &[u8]) -> Result<Value, String> {
        // Report malformed C output as a case failure before wire::read assumes valid data.
        static BUILTINS: std::sync::LazyLock<onsa_core::Module> = std::sync::LazyLock::new(onsa_core::Module::default);
        match self {
            Scalar::Bool if b[0] > 1 => return Err(format!("a `bool` byte {} (neither 0 nor 1)", b[0])),
            Scalar::Char => {
                let u = u32::from_le_bytes(b.try_into().unwrap());
                if char::from_u32(u).is_none() {
                    return Err(format!("a `Char` {u:#x} that is not a scalar value"));
                }
            }
            _ => {}
        }
        Ok(wire::read(&BUILTINS, self.ty(), &mut b))
    }
}

/// Bit equality (§13.4): signed zeros differ, NaN signs and payloads do not.
pub fn same(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::F32(x), Value::F32(y)) => x.to_bits() == y.to_bits() || x.is_nan() && y.is_nan(),
        (Value::F64(x), Value::F64(y)) => x.to_bits() == y.to_bits() || x.is_nan() && y.is_nan(),
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Char(x), Value::Char(y)) => x == y,
        _ => a.to_i128().is_some() && a.to_i128() == b.to_i128() && a.int_kind() == b.int_kind(),
    }
}

/// A value with its bits, for messages: `2.0 (0x40000000)`.
pub fn show(v: &Value) -> String {
    match v {
        Value::F32(x) => format!("{x:?} ({:#010x})", x.to_bits()),
        Value::F64(x) => format!("{x:?} ({:#018x})", x.to_bits()),
        Value::Bool(b) => b.to_string(),
        Value::Char(c) => format!("{c:?} (U+{:04X})", *c as u32),
        v => match v.to_i128() {
            Some(n) => n.to_string(),
            None => format!("{v:?}"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each scalar is the one of its built-in type, and `()` is none.
    #[test]
    fn each_scalar_is_the_one_of_its_type() {
        for s in Scalar::ALL {
            assert_eq!(Types::builtin(s.ty()).and_then(Scalar::of), Some(s), "{}", s.name());
        }
        assert_eq!(Scalar::of(&TyKind::Unit), None);
    }
}
