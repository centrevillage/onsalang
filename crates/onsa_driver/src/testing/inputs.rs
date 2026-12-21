//! Inputs of a selected export without init or non-floating signal inputs (§18.2).

use super::{SelectedFlow, random_seed};
use crate::backends::wire;
use onsa_core::{
    CTy, FloatKind, FlowMeta, Lit, ParamInfo, ParamKey, ParamNumber, StdEvent, TyKind, Types,
    params::{self, BlockMeta},
};
use onsa_interp::{ArrayData, Interp, SpanRef, Value, random::Rng, slot};

pub(super) const FRAMES: u32 = 131;
pub(super) const SPLIT: u32 = FRAMES / 2;

/// §18.2, S-573: the events of an input of a type of std: at the head (0), the middle (1) or the last frame (2), the
/// word of §11.11 and the expression of it that a failure shows.
// SPEC-GAP(S-1460): §18.2 has a fixed sequence for each type and does not give it.
pub(super) fn std_events(kind: StdEvent) -> &'static [(usize, u32, &'static str)] {
    match kind {
        StdEvent::MidiMessage => &[
            (0, 0x90_3C64, "midi.Message.note_on(0, 60, 100)"),
            (1, 0xB0_017F, "midi.Message.cc(0, 1, 127)"),
            (1, 0xE0_7F7F, "midi.Message.bend(0, 8191)"),
            (2, 0x80_3C40, "midi.Message.note_off(0, 60, 64)"),
        ],
        StdEvent::TransportEvent => {
            &[(0, 1, "transport.Event.START"), (1, 0, "transport.Event.STOP"), (2, 2, "transport.Event.CONTINUE")]
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Point {
    Default,
    Low,
    High,
    Random(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Stimulus {
    Frames,
    Silence,
    Impulse,
    Noise,
}

pub(super) struct Case {
    pub point: Point,
    pub stimulus: Stimulus,
    pub reversed: bool,
    pub args: Vec<Value>,
}

/// Generate the points first, then one set of signals for all points and event orders.
/// Cloning a span shares its read-only samples across render calls.
pub(super) fn inputs(interp: &Interp, selected: &SelectedFlow, seed: u64) -> Vec<Case> {
    let flow = &interp.m.flows[selected.index];
    let mut rng = Rng(random_seed(selected.path, seed));
    let points = points(interp, flow, &mut rng);
    let mut orders = vec![(false, events(interp, flow, false))];
    if flow.fns.constructors.len() > 1 {
        orders.push((true, events(interp, flow, true)));
    }
    use Stimulus::*;
    let signals = if flow.sig_inputs.is_empty() {
        vec![(Frames, Value::U32(FRAMES))]
    } else {
        [Silence, Impulse, Noise].into_iter().map(|s| (s, signal(interp, flow, s, &mut rng))).collect()
    };
    let mut cases = Vec::new();
    for (point, params) in points {
        for (stimulus, signal) in &signals {
            for (reversed, events) in &orders {
                let mut args: Vec<_> = params.iter().chain(events).cloned().collect();
                args.extend([signal.clone(), Value::F32(48000.0)]);
                cases.push(Case { point, stimulus: *stimulus, reversed: *reversed, args });
            }
        }
    }
    cases
}

fn points(interp: &Interp, flow: &FlowMeta, rng: &mut Rng) -> Vec<(Point, Option<Value>)> {
    use Point::*;
    if flow.params.is_empty() {
        return vec![(Default, None)];
    }
    let mut seen = Vec::new();
    let mut points = Vec::new();
    for point in [Default, Low, High, Random(1), Random(2)] {
        let fields = flow.params.iter().map(|(_, ty, meta)| {
            let n = match meta.as_ref().unwrap() {
                BlockMeta::Host(h) => h.default(),
                BlockMeta::Param(p) => parameter(&params::info(interp.m, p), point, rng),
            };
            let lit = match n {
                ParamNumber::Int(x) => Lit::Int(x),
                ParamNumber::Bool(b) => Lit::Bool(b),
                ParamNumber::Float(x) if *ty == Types::float(FloatKind::F32) => Lit::F32(x as f32),
                ParamNumber::Float(x) => Lit::F64(x),
            };
            // SPEC-GAP(S-1450): materialize as a Params literal, including strict-ftz.
            interp.literal(&lit, *ty, flow.name_span)
        });
        let params = Value::Struct(fields.collect());
        let mut bits = Vec::new();
        wire::write(&mut bits, &params);
        if !seen.contains(&bits) {
            seen.push(bits);
            points.push((point, Some(params)));
        }
    }
    points
}

fn unit(rng: &mut Rng) -> f64 {
    f64::from(rng.u32_in(0, u32::MAX)) / f64::from(u32::MAX)
}

fn parameter(p: &ParamInfo, point: Point, rng: &mut Rng) -> ParamNumber {
    use ParamNumber::*;
    let default = p.number(ParamKey::Default).unwrap();
    if point == Point::Default {
        return default;
    }
    if let Bool(_) = default {
        return Bool(match point {
            Point::Low => false,
            Point::High => true,
            _ => rng.u32_in(0, 1) != 0,
        });
    }
    // SPEC-GAP(S-1450): without a minimum the grid starts at the default.
    let lo = p.number(ParamKey::Min).unwrap_or(default);
    let hi = p.number(ParamKey::Max).unwrap_or(default);
    if point == Point::Low {
        return lo;
    }
    if point == Point::High {
        return hi;
    }
    if lo == hi {
        return default;
    }
    match (lo, hi, p.number(ParamKey::Step)) {
        (Int(lo), Int(hi), step) => {
            let Int(step) = step.unwrap_or(Int(1)) else { unreachable!() };
            let k = rng.u32_in(0, ((hi - lo) / step) as u32);
            Int(lo + i128::from(k) * step)
        }
        (Float(lo), Float(hi), step) => {
            let x = if let Some(Float(step)) = step {
                // Opposite ends can overflow the difference or the product.
                let width = hi - lo;
                let count = if width.is_finite() { width / step } else { hi / step - lo / step };
                let k = rng.u32_in(0, count as u32);
                f64::from(k).mul_add(step, lo)
            } else {
                let u = unit(rng);
                (1.0 - u) * lo + u * hi
            };
            Float(x.clamp(lo, hi))
        }
        _ => unreachable!(),
    }
}

pub(super) fn span(data: ArrayData) -> Value {
    Value::Span(SpanRef { start: 0, len: data.len(), root: slot(Value::Array(data)), projs: vec![] })
}

fn signal(interp: &Interp, flow: &FlowMeta, stimulus: Stimulus, rng: &mut Rng) -> Value {
    let mut channel = |ty: CTy| {
        let samples = (0..FRAMES).map(|i| match stimulus {
            Stimulus::Silence => 0.0,
            Stimulus::Impulse => f64::from(i == 0),
            Stimulus::Noise => 2.0 * unit(rng) - 1.0,
            Stimulus::Frames => unreachable!(),
        });
        span(if ty == Types::float(FloatKind::F32) {
            ArrayData::F32(samples.map(|x| x as f32).collect())
        } else {
            ArrayData::Any(samples.map(Value::F64).collect())
        })
    };
    let mut inputs = flow.sig_inputs.iter().map(|(_, ty)| match *interp.m.tys.kind(*ty) {
        TyKind::Array(elem, n) => Value::Array(ArrayData::Any((0..n).map(|_| channel(elem)).collect())),
        _ => channel(*ty),
    });
    if inputs.len() == 1 { inputs.next().unwrap() } else { Value::Struct(inputs.collect()) }
}

fn events(interp: &Interp, flow: &FlowMeta, reversed: bool) -> Option<Value> {
    let constructors = &flow.fns.constructors;
    if constructors.is_empty() {
        return None;
    }
    let mut inputs: Vec<_> = onsa_core::export::event_inputs(interp.m, &flow.fns).iter().enumerate().collect();
    if reversed {
        inputs.reverse();
    }
    let mut events = Vec::new();
    for (at, pos) in [0, SPLIT, FRAMES - 1].into_iter().enumerate() {
        let on = pos == SPLIT;
        for &(i, &(_, ty)) in &inputs {
            // The constructor takes the declared type, `ty` is what the event stores.
            let declared = interp.m.fn_(constructors[i]).params[1].ty;
            let lits = match (interp.m.std_event(declared), interp.m.tys.kind(ty)) {
                (Some(kind), _) => {
                    std_events(kind).iter().filter(|r| r.0 == at).map(|r| Lit::Int(r.1.into())).collect()
                }
                (None, TyKind::Int(_)) => vec![Lit::Int(i128::from(on))],
                (None, TyKind::Float(FloatKind::F32)) => vec![Lit::F32(f32::from(on))],
                (None, TyKind::Float(FloatKind::F64)) => vec![Lit::F64(f64::from(on))],
                (None, TyKind::Bool) => vec![Lit::Bool(on)],
                (None, TyKind::Unit) => vec![Lit::Unit],
                _ => unreachable!(),
            };
            events.extend(lits.iter().map(|lit| {
                let value = Box::new(interp.literal(lit, ty, flow.name_span));
                Value::Event { pos, input: i as u32, value }
            }));
        }
    }
    Some(span(ArrayData::Any(events)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::tests::lower;
    use onsa_interp::{FpMode, Tiny};

    fn cases(src: &str, fp: FpMode, seed: u64) -> Vec<Case> {
        let (_, m) = lower(&[("dsp.onsa", src)]);
        let interp = Interp::with_fp(&m, fp);
        let [(_, i)] = m.exports.flows[..] else { panic!() };
        let selected = SelectedFlow::new(&m, i);
        assert_eq!(selected.skip, None);
        let cases = inputs(&interp, &selected, seed);
        assert!(!cases.is_empty());
        for c in &cases {
            assert!(matches!(c.args.last(), Some(Value::F32(48000.0))));
            let out = interp.call(m.flows[i].fns.render.unwrap(), c.args.clone()).unwrap();
            assert!(out.struct_fields().is_some());
        }
        cases
    }

    // §11.7, §18.2. Endpoints need not be on the grid.
    #[test]
    fn points_and_host_defaults() {
        let src = r#"@export pub flow sweep(
  @param(default: 3, max: 26, step: 4) a: I16 at block,
  @param(default: 2.0, min: -2.0) b: F32 at block,
  @param(default: 0, min: -2147483648, max: 2147483647) c: I32 at block,
  @param(default: 8, min: 0, max: 4294967295) d: U32 at block,
  @param(default: 1.0, min: -1.7e308, max: 1.7e308) e: F64 at block,
  @param(default: true) f: Bool at block,
  @param(default: 0.5, min: -0.25, max: 2.0, step: 0.5) g: F32 at block,
  @param(default: -1.0, max: 4.75, step: 0.5) h: F64 at block,
  @param(default: 9) fixed: U8 at block,
  @host(tempo) bpm: F64 at block, @host(beat) beat: F64 at block,
  @host(bar_start) bar: F64 at block, @host(sig_num) num: U16 at block, @host(sig_den) den: U16 at block,
) -> F32 at sample { b }"#;
        let cs = cases(src, FpMode::Strict, 42);
        assert_eq!(
            cs.iter().map(|c| c.point).collect::<Vec<_>>(),
            [Point::Default, Point::Low, Point::High, Point::Random(1), Point::Random(2)]
        );
        for c in cs {
            use Value::*;
            let [Struct(fields), U32(131), F32(_)] = &c.args[..] else { panic!() };
            let [
                I16(a),
                F32(b),
                I32(i),
                U32(u),
                F64(e),
                Bool(f),
                F32(g),
                F64(h),
                U8(9),
                F64(120.0),
                F64(0.0),
                F64(0.0),
                U16(4),
                U16(4),
            ] = fields[..]
            else {
                panic!()
            };
            let row = (a, b, i, u, e, f, g, h);
            match c.point {
                Point::Default => assert_eq!(row, (3, 2.0, 0, 8, 1.0, true, 0.5, -1.0)),
                Point::Low => assert_eq!(row, (3, -2.0, i32::MIN, 0, -1.7e308, false, -0.25, -1.0)),
                Point::High => assert_eq!(row, (26, 2.0, i32::MAX, u32::MAX, 1.7e308, true, 2.0, 4.75)),
                Point::Random(_) => {
                    assert!((3..=26).contains(&a) && (a - 3) % 4 == 0);
                    assert!((-2.0..=2.0).contains(&b));
                    assert!((-1.7e308..=1.7e308).contains(&e));
                    assert!((-0.25..=2.0).contains(&g) && (g + 0.25) % 0.5 == 0.0);
                    assert!((-1.0..=4.75).contains(&h) && (h + 1.0) % 0.5 == 0.0);
                }
            }
        }
    }

    #[test]
    fn dedup_after_literal_rounding_preserves_zero_sign() {
        let src = r#"@export pub flow tiny(
  @param(min: -1.0e-40, max: 1.0e-40, default: 0.0) x: F32 at block,
  @param(default: -1.0e-310) y: F64 at block
) -> F32 at sample { x }"#;
        let cs = cases(src, FpMode::Strict, 0);
        assert!(cs.len() >= 3);
        let p = cs[1].args[0].struct_fields().unwrap();
        assert_eq!(p[0].as_f32(), Some(-1.0e-40));
        assert_eq!(p[1].as_f64(), Some(-1.0e-310));
        let cs = cases(src, FpMode::Ftz(Tiny::Before), 0);
        assert_eq!(cs.len(), 2);
        for (c, z) in cs.iter().zip([0.0f32, -0.0]) {
            let p = c.args[0].struct_fields().unwrap();
            assert_eq!(p[0].as_f32().unwrap().to_bits(), z.to_bits());
            assert_eq!(p[1].as_f64().unwrap().to_bits(), (-0.0f64).to_bits());
        }
    }

    #[test]
    fn signals_per_channel_and_frames_without_input() {
        let cs = cases("@export pub flow tone() -> F32 at sample { 0.0 }", FpMode::Strict, 0);
        assert_eq!(cs.len(), 1);
        assert_eq!(cs[0].stimulus, Stimulus::Frames);
        assert!(matches!(cs[0].args[..], [Value::U32(131), Value::F32(_)]));
        let stereo = "@export pub flow pair(x: [F32; 2] at sample) -> [F32; 2] at sample { x }";
        assert_eq!(cases(stereo, FpMode::Strict, 0).len(), 3);
        let src = "@export pub flow mix(x: [F32; 2] at sample, y: F64 at sample) -> F64 at sample { y }";
        let cs = cases(src, FpMode::Strict, 0);
        use Stimulus::*;
        assert_eq!(cs.iter().map(|c| c.stimulus).collect::<Vec<_>>(), [Silence, Impulse, Noise]);
        for c in cs {
            let [Value::Array(ArrayData::Any(pair)), Value::Span(y)] = c.args[0].struct_fields().unwrap() else {
                panic!()
            };
            let [Value::Span(l), Value::Span(r)] = &pair[..] else { panic!() };
            for (s, wide) in [(l, false), (r, false), (y, true)] {
                assert_eq!(s.len, 131);
                let xs: Vec<_> = (0..131)
                    .map(|i| {
                        let v = s.array().get(i);
                        if wide { v.as_f64().unwrap() } else { f64::from(v.as_f32().unwrap()) }
                    })
                    .collect();
                match c.stimulus {
                    Silence => assert_eq!(xs, [0.0; 131]),
                    Impulse => {
                        assert_eq!(xs[0], 1.0);
                        assert_eq!(xs[1..], [0.0; 130]);
                    }
                    Noise => {
                        assert!(xs.iter().all(|x| (-1.0..=1.0).contains(x)));
                        assert!(xs.iter().any(|&x| x < 0.0) && xs.iter().any(|&x| x > 0.0));
                    }
                    Frames => panic!(),
                }
            }
            if c.stimulus == Noise {
                assert!((0..131).any(|i| l.array().get(i).as_f32() != r.array().get(i).as_f32()));
            }
        }
    }

    #[test]
    fn seed_and_path_determine_points_and_shared_noise() {
        let run = |name, seed| {
            let src = format!(
                "@export pub flow {name}(x: F32 at sample,
                @param(default: 0.0, min: -1.0, max: 1.0) g: F64 at block) -> F32 at sample {{ x }}"
            );
            let cs = cases(&src, FpMode::Strict, seed);
            let mut points = vec![];
            let mut noise = vec![];
            for c in cs.iter().filter(|c| c.stimulus == Stimulus::Noise) {
                wire::write(&mut points, &c.args[0]);
                let mut samples = vec![];
                wire::write(&mut samples, &c.args[1]);
                if !noise.is_empty() {
                    assert_eq!(noise, samples);
                }
                noise = samples;
            }
            assert!(!noise.is_empty());
            (points, noise)
        };
        let a = run("mono", 0);
        assert_eq!(a, run("mono", 0));
        for b in [run("other", 0), run("mono", 1)] {
            assert_ne!(a.0, b.0);
            assert_ne!(a.1, b.1);
        }
    }

    #[test]
    fn event_positions_values_and_both_orders() {
        let src = r#"@export pub flow listen(
  a: I8 at event, x: F32 at sample, b: Bool at event, c: () at event, d: F64 at event,
  @param(default: 1.0) gain: F32 at block
) -> F32 at sample { x * gain }"#;
        let cs = cases(src, FpMode::Strict, 0);
        assert_eq!(cs.len(), 6);
        for (i, c) in cs.iter().enumerate() {
            assert_eq!(c.reversed, i % 2 == 1);
            let [Value::Struct(_), Value::Span(s), Value::Span(_), Value::F32(_)] = &c.args[..] else { panic!() };
            assert_eq!(s.len, 12);
            for j in 0..12 {
                let Value::Event { pos, input, value } = s.array().get(j) else { panic!() };
                assert_eq!(pos, [0, 65, 130][j as usize / 4]);
                assert_eq!(input, if c.reversed { 3 - j % 4 } else { j % 4 });
                let on = pos == 65;
                match input {
                    0 => assert!(matches!(*value, Value::I8(n) if n == i8::from(on))),
                    1 => assert_eq!(value.as_bool(), Some(on)),
                    2 => assert!(matches!(*value, Value::Unit)),
                    3 => assert_eq!(value.as_f64(), Some(f64::from(on))),
                    _ => panic!(),
                }
            }
        }
        let src = "@export pub flow echo(m: U32 at event) -> U32 at event { Some(m) }";
        let cs = cases(src, FpMode::Strict, 0);
        assert_eq!(cs.len(), 1);
        assert!(!cs[0].reversed);
        assert!(matches!(cs[0].args[..], [Value::Span(_), Value::U32(131), Value::F32(_)]));
    }
}
