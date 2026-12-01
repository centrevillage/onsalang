//! The signals of `process` (W8-03 U8c): what they are is of their types.

use super::*;
use onsa_core::FloatKind;

/// The samples and the channels of a signal are of its type, `Span[T]` or
/// `[Span[T]; n]`, an input's as an output's; another type is no signal.
/// A planar one is passed by its address, a `Span` by its value.
#[test]
fn a_signal_reads_its_samples_and_its_channels_of_its_type() {
    let mut tys = Types::default();
    let f32t = Types::float(FloatKind::F32);
    for el in [f32t, Types::U32] {
        let span = tys.intern(TyKind::Span(el));
        let planar = tys.intern(TyKind::Array(span, 2));
        for output in [false, true] {
            let p = |ty: CTy| IoParam { name: "a".into(), onsa: "a".into(), ty, output };
            assert_eq!((p(span).elem(&tys), p(span).planar(&tys)), (el, None));
            assert_eq!((p(planar).elem(&tys), p(planar).planar(&tys)), (el, Some(2)));
            let mode = if output { Mode::Inout } else { Mode::Borrow };
            assert!(!crate::emit::by_ptr(&tys, mode, span) && crate::emit::by_ptr(&tys, mode, planar));
        }
    }
    let array = tys.intern(TyKind::Array(f32t, 2));
    assert_eq!((signal(&tys, array), signal(&tys, f32t)), (None, None));
}
