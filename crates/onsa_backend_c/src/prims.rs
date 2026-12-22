//! The primitives and types the C backend provides.
use onsa_core::{CTy, Module, TyKind, TypeDefKind, prim::Prim};
use onsa_diag::unsupported::Feature;

pub(crate) use onsa_core::prims::check;

/// Whether the C backend provides `prim`: the one place that decides it
/// (D-15). A unit that reaches one it does not provide is E0200 before it
/// is generated ([`check`]).
pub(crate) fn supports(p: &Prim) -> bool {
    match p {
        Prim::BufFilled
        | Prim::BufZeroed
        | Prim::StrLen
        | Prim::AssertNear
        | Prim::Check
        | Prim::Gen(_)
        | Prim::BytesDefault => false,
        Prim::Math(..)
        | Prim::IntAbs(_)
        | Prim::IntMin(_)
        | Prim::IntMax(_)
        | Prim::NarrowParts { .. }
        | Prim::IntToFloat { .. }
        | Prim::FloatToFloat { .. }
        | Prim::TruncToInt { .. }
        | Prim::ToBits(_)
        | Prim::FromBits(_)
        | Prim::Parts(..)
        | Prim::DivEuclid(_)
        | Prim::RemEuclid(_)
        | Prim::IsNan(_)
        | Prim::IsFinite(_)
        | Prim::Len
        | Prim::Slice
        | Prim::Fill
        | Prim::AddFrom
        | Prim::CopyFrom => true,
    }
}

pub(crate) fn unsupported_type(m: &Module, t: CTy) -> Option<Feature> {
    match m.tys.kind(t) {
        TyKind::Buf(_) => Some(Feature::Buf),
        TyKind::Struct(id) if matches!(m.ty(*id).kind, TypeDefKind::Opaque) => Some(Feature::OpaqueType),
        _ => None,
    }
}
