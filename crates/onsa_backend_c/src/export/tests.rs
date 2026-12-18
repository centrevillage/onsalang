//! The signals of `process` (W8-03 U8c): the views of the export plan.

use super::*;
use onsa_core::{FloatKind, Mode, Types};

/// Preserve the samples, channels and view of each planned signal.
/// A planar one is passed by its address, a `Span` by its value.
#[test]
fn a_signal_keeps_the_samples_channels_and_view_of_the_plan() {
    let mut tys = Types::default();
    let f32t = Types::float(FloatKind::F32);
    for el in [f32t, Types::U32] {
        let span = tys.intern(TyKind::Span(el));
        let planar = tys.intern(TyKind::Array(span, 2));
        for output in [false, true] {
            for (view, channels) in [(span, None), (planar, Some(2))] {
                let signal = Signal { name: "a".into(), elem: el, channels, view };
                let p = IoParam::new(&signal, output, "a".into());
                assert_eq!((p.elem, p.planar, p.ty, p.output), (el, channels, view, output));
            }
            let mode = if output { Mode::Inout } else { Mode::Borrow };
            assert!(!mode.by_address(&tys, span) && mode.by_address(&tys, planar));
        }
    }
}
