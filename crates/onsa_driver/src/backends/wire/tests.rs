use super::*;
use Value::*;
use onsa_core::{IntKind, TypeDef, TypeId, Types};
use onsa_interp::{Proj, SpanRef, slot};

fn def(m: &mut Module, kind: TypeDefKind) -> CTy {
    let id = TypeId(m.types.len() as u32);
    let ty = if matches!(kind, TypeDefKind::Enum { .. }) { TyKind::Enum(id) } else { TyKind::Struct(id) };
    m.types.push(TypeDef { name: "T".into(), kind });
    m.tys.intern(ty)
}

fn roundtrip(m: &Module, ty: CTy, v: Value, expected: &[u8]) {
    let mut wire = vec![];
    write(&mut wire, &v);
    assert_eq!(wire, expected);
    let mut bytes = expected;
    let decoded = read(m, ty, &mut bytes);
    assert!(bytes.is_empty());
    wire.clear();
    write(&mut wire, &decoded);
    assert_eq!(wire, expected);
}

#[test]
fn scalars_and_products() {
    let mut m = Module::default();
    let ints =
        [IntKind::I8, IntKind::I16, IntKind::I32, IntKind::I64, IntKind::U8, IntKind::U16, IntKind::U32, IntKind::U64];
    let mut ts = ints.map(Types::int).to_vec();
    ts.extend([Types::BOOL, Types::CHAR, Types::UNIT, Types::float(FloatKind::F32), Types::float(FloatKind::F64)]);
    let t = m.tys.intern(TyKind::Tuple(ts.into()));
    let v = Tuple(vec![
        I8(-1),
        I16(-2),
        I32(-3),
        I64(-4),
        U8(128),
        U16(257),
        U32(65536),
        U64(1 << 40),
        Bool(true),
        Char('音'),
        Unit,
        F32(-0.0),
        F64(1.0),
    ]);
    roundtrip(
        &m,
        t,
        v,
        &[
            255, 254, 255, 253, 255, 255, 255, 252, 255, 255, 255, 255, 255, 255, 255, 128, 1, 1, 0, 0, 1, 0, 0, 0, 0,
            0, 0, 1, 0, 0, 1, 0xf3, 0x97, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 240, 63,
        ],
    );
    let a = m.tys.intern(TyKind::Array(Types::BOOL, 2));
    let inner = def(&mut m, TypeDefKind::Enum { variants: vec![("A".into(), vec![]), ("B".into(), vec![a])] });
    let outer = def(&mut m, TypeDefKind::Enum { variants: vec![("C".into(), vec![inner, inner])] });
    let t = def(&mut m, TypeDefKind::Struct { fields: vec![("x".into(), outer), ("y".into(), Types::BOOL)] });
    let fields = vec![
        Enum { tag: 1, fields: vec![Array(ArrayData::Any(vec![Bool(true), Bool(false)]))] },
        Enum { tag: 0, fields: vec![] },
    ];
    roundtrip(&m, t, Struct(vec![Enum { tag: 0, fields }, Bool(true)]), &[0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]);
}

#[test]
fn spans_events_and_buffers() {
    let mut m = Module::default();
    let f = Types::float(FloatKind::F32);
    let s = m.tys.intern(TyKind::Span(f));
    let root = slot(Struct(vec![Array(ArrayData::F32(vec![4., 1., 2., 3.]))]));
    roundtrip(
        &m,
        s,
        Span(SpanRef { root, projs: vec![Proj::Field(0)], start: 1, len: 2 }),
        &[2, 0, 0, 0, 0, 0, 128, 63, 0, 0, 0, 64],
    );
    let ev = def(&mut m, TypeDefKind::Event { inputs: vec![("reset".into(), Types::UNIT), ("note".into(), f)] });
    let s = m.tys.intern(TyKind::Span(ev));
    let root = slot(Array(ArrayData::Any(vec![
        Event { pos: 0, input: 0, value: Box::new(Unit) },
        Event { pos: 3, input: 1, value: Box::new(F32(1.)) },
    ])));
    roundtrip(
        &m,
        s,
        Span(SpanRef { root, projs: vec![], start: 0, len: 2 }),
        &[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 128, 63],
    );
    let b = m.tys.intern(TyKind::Buf(f));
    roundtrip(&m, b, buffer(vec![]), &[0; 4]);
    roundtrip(&m, b, buffer(vec![1.]), &[1, 0, 0, 0, 0, 0, 128, 63]);
}

#[test]
#[should_panic(expected = "mid > len")]
fn a_length_past_the_reply_reserves_nothing() {
    let mut m = Module::default();
    let b = m.tys.intern(TyKind::Buf(Types::U32));
    read(&m, b, &mut &[255; 8][..]);
}

fn buffer(v: Vec<f32>) -> Value {
    Buf(slot(Array(ArrayData::F32(v))))
}

fn outputs(m: &mut Module, elem: CTy) -> CTy {
    let b = m.tys.intern(TyKind::Buf(elem));
    def(m, TypeDefKind::Struct { fields: vec![("left".into(), b)] })
}

#[test]
fn bit_comparison() {
    let mut m = Module::default();
    let ty = outputs(&mut m, Types::float(FloatKind::F32));
    let out = Struct(vec![buffer(vec![f32::NAN, -0.0, 1.0])]);
    let mut bytes = vec![0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 128, 255, 0, 0, 0, 128, 0, 0, 128, 63];
    let exact = |bytes: &[u8]| compare("C", &m, ty, false, &out, bytes, None);
    exact(&response(0, &out)).unwrap();
    exact(&bytes).unwrap();
    bytes[15] = 0;
    let err = exact(&bytes).unwrap_err();
    assert!(err.contains("left[1]") && err.contains("-0.0") && err.contains(" 0.0"), "{err}");
    bytes[15] = 128;
    bytes[18] = 0;
    bytes[19] = 64;
    let err = exact(&bytes).unwrap_err();
    assert!(err.contains("left[2]") && err.contains("1.0") && err.contains("2.0"), "{err}");
}

#[test]
fn finite_stats() {
    let mut m = Module::default();
    let ty = outputs(&mut m, Types::float(FloatKind::F32));
    let run = |a, b, stats: &mut Stats| {
        compare("C", &m, ty, false, &Struct(vec![buffer(a)]), &response(0, &Struct(vec![buffer(b)])), Some(stats))
    };
    for xs in [vec![], vec![0.], vec![1.], vec![f32::NAN, f32::INFINITY]] {
        let mut stats = Stats::default();
        run(xs.clone(), xs, &mut stats).unwrap();
        assert_eq!((stats.max_error, stats.db(), stats.other), (0., None, false));
    }
    let mut s = Stats::default();
    run(vec![0.], vec![1.], &mut s).unwrap();
    assert_eq!((s.max_error, s.db()), (1., None));
    run(vec![2., f32::INFINITY], vec![2., 0.], &mut s).unwrap();
    assert!((s.db().unwrap() - 6.02059991328).abs() < 1e-9);
    let err = run(vec![0.], vec![f32::INFINITY], &mut s).unwrap_err();
    assert!(err.contains("left[0]"));
}

#[test]
fn events_only_compare_the_aligned_prefix() {
    let mut m = Module::default();
    let t = m.tys.intern(TyKind::Tuple(Box::new([Types::U32, Types::float(FloatKind::F64)])));
    let ty = outputs(&mut m, t);
    let ev = |xs: &[(u32, f64)]| {
        Struct(vec![Buf(slot(Array(ArrayData::Any(xs.iter().map(|&(p, x)| Tuple(vec![U32(p), F64(x)])).collect()))))])
    };
    let out = ev(&[(1, 1.), (2, 2.), (3, 3.)]);
    for xs in [&[(1, 2.)][..], &[(1, 2.), (1, f64::INFINITY), (3, f64::NAN)]] {
        let bytes = response(0, &ev(xs));
        assert!(compare("C", &m, ty, true, &out, &bytes, None).unwrap_err().contains("left"));
        let mut s = Stats::default();
        compare("C", &m, ty, true, &out, &bytes, Some(&mut s)).unwrap();
        assert_eq!((s.max_error, s.db(), s.other), (1., Some(0.), true));
    }
}

/// The rows written from the text alone (M5-05 U1/t): the first index that
/// differs in a comparison of the bits.
#[test]
fn the_table_of_the_bits() {
    let mut m = Module::default();
    let ty = outputs(&mut m, Types::float(FloatKind::F32));
    let b = f32::from_bits;
    let (nan, other_nan, inf, tiny) = (f32::NAN, b(0xffc0_0001), f32::INFINITY, b(1));
    let rows: &[(&[f32], &[f32], Option<&str>)] = &[
        (&[1., 2., 3.], &[1., 2., 3.], None),
        (&[1., 2., 3.], &[1., 2., b(0x4040_0001)], Some("[2]")),
        (&[1., 2., 3., 4.], &[1., 9., 3., 9.], Some("[1]")),
        (&[nan], &[other_nan], None),
        (&[nan], &[1.], Some("[0]")),
        (&[1.], &[nan], Some("[0]")),
        (&[0.], &[-0.], Some("[0]")),
        (&[-0.], &[-0.], None),
        (&[tiny], &[0.], Some("[0]")),
        (&[tiny], &[b(2)], Some("[0]")),
        (&[-tiny], &[tiny], Some("[0]")),
        (&[tiny], &[tiny], None),
        (&[inf], &[inf], None),
        (&[inf], &[-inf], Some("[0]")),
        (&[inf], &[f32::MAX], Some("[0]")),
        (&[1., 2., 3.], &[1., 2.], Some(".len")),
        (&[], &[], None),
        (&[nan, 1.], &[other_nan, 1.], None),
        (&[nan, 1.], &[other_nan, 2.], Some("[1]")),
    ];
    for (out, c, at) in rows {
        let reply = response(0, &Struct(vec![buffer(c.to_vec())]));
        let got = compare("C", &m, ty, false, &Struct(vec![buffer(out.to_vec())]), &reply, None);
        match at {
            None => got.unwrap(),
            Some(at) => assert!(got.unwrap_err().starts_with(&format!("left{at}")), "{out:?} {c:?}"),
        }
    }
}

/// The rows written from the text alone (M5-05 U1/t): the largest error, the
/// ratio in dB, and whether a finite sample became non-finite.
#[test]
fn the_table_of_the_statistics() {
    let mut m = Module::default();
    let ty = outputs(&mut m, Types::float(FloatKind::F32));
    let (nan, inf) = (f32::NAN, f32::INFINITY);
    let near = |a: Option<f64>, b: Option<f64>| match (a, b) {
        (Some(a), Some(b)) => (a - b).abs() < 1e-6,
        (a, b) => a == b,
    };
    type Row<'a> = (&'a [f32], &'a [f32], f64, Option<f64>);
    let rows: &[Row] = &[
        (&[1., 2., 3., 4.], &[1., 2., 3., 4.5], 0.5, Some(20.7918125)),
        (&[1.], &[f32::from_bits(0x3f80_0001)], 1.1920928955078125e-7, Some(138.4737980)),
        (&[1., nan, 3.], &[1., 5., 3.5], 0.5, Some(16.0205999)),
        (&[0., 0., 0.], &[0., 0., 0.], 0., None),
        (&[1., 2.], &[1., 2.], 0., None),
        (&[0.], &[-0.], 0., None),
        (&[nan, inf], &[nan, inf], 0., None),
        (&[], &[], 0., None),
        (&[0., 0.], &[0.25, 0.], 0.25, None),
        (&[nan], &[1.], 0., None),
        (&[inf], &[1.], 0., None),
        (&[inf], &[nan], 0., None),
    ];
    let run = |out: &[f32], c: &[f32], s: &mut Stats| {
        let reply = response(0, &Struct(vec![buffer(c.to_vec())]));
        compare("C", &m, ty, false, &Struct(vec![buffer(out.to_vec())]), &reply, Some(s))
    };
    for &(out, c, max, db) in rows {
        let mut s = Stats::default();
        run(out, c, &mut s).unwrap();
        assert!(s.max_error == max && near(s.db(), db) && !s.other, "{out:?} {c:?}: {} {:?}", s.max_error, s.db());
    }
    let mut s = Stats::default();
    run(&[3., 4.], &[3., 4.], &mut s).unwrap();
    run(&[0., 0.], &[0.5, -0.5], &mut s).unwrap();
    assert!(s.max_error == 0.5 && near(s.db(), Some(16.9897000)), "{:?}", s.db());
    for c in [nan, inf, -inf] {
        assert!(run(&[1.], &[c], &mut Stats::default()).unwrap_err().starts_with("left[0]"), "{c}");
    }
}

/// The rows of the events written from the text alone (M5-05 U1/t).
#[test]
fn the_table_of_the_events() {
    let mut m = Module::default();
    let t = m.tys.intern(TyKind::Tuple(Box::new([Types::U32, Types::float(FloatKind::F32)])));
    let ty = outputs(&mut m, t);
    let ev = |xs: &[(u32, f32)]| {
        let xs = xs.iter().map(|&(p, x)| Tuple(vec![U32(p), F32(x)])).collect();
        Struct(vec![Buf(slot(Array(ArrayData::Any(xs))))])
    };
    let two: &[(u32, f32)] = &[(1, 0.5), (3, -2.5)];
    type Row<'a> = (&'a [(u32, f32)], &'a [(u32, f32)], f64, Option<f64>, bool);
    let rows: &[Row] = &[
        (two, two, 0., None, false),
        (two, &[(1, 0.5)], 0., None, true),
        (two, &[(2, 0.5), (3, -2.5)], 0., None, true),
        (two, &[(1, 0.75), (3, -2.5)], 0.25, Some(20.1703334), false),
        (two, &[(1, 0.75), (4, -2.5)], 0.25, Some(6.0205999), true),
        (&[(1, 0.5)], &[(1, 0.5), (3, 9.)], 0., None, true),
    ];
    for &(out, c, max, db, other) in rows {
        let mut s = Stats::default();
        compare("C", &m, ty, true, &ev(out), &response(0, &ev(c)), Some(&mut s)).unwrap();
        let ratio = s.db().zip(db).map_or(s.db() == db, |(a, b)| (a - b).abs() < 1e-6);
        assert!(s.max_error == max && ratio && s.other == other, "{out:?} {c:?}: {} {:?}", s.max_error, s.db());
    }
    let nan = response(0, &ev(&[(1, f32::NAN)]));
    assert!(compare("C", &m, ty, true, &ev(&[(1, 0.5)]), &nan, Some(&mut Stats::default())).is_err());
}

#[test]
fn live_render_request_and_reply() {
    use crate::{Loaded, PackageInput, Purpose, analyze_loaded, lower_evaluated};
    use onsa_interp::Interp;
    use std::cell::Cell;
    let src = r#"flow gain(x: F32 at sample, g: F32 at param) -> F32 at sample { x * g }
test "gain" {
  let pair = (gain.Params { g: 2.0 }, [1.0, 0.0])
  let _ = gain.render(pair.0, pair.1, 8.0)
}"#;
    let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
    let a = analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    let m = lower_evaluated(&a, Purpose::Test).unwrap();
    let test = m.fns.iter().position(|f| f.test.is_some()).unwrap();
    let seen = Cell::new(false);
    let observe = |r: Rendered| {
        assert!(!seen.replace(true));
        assert_eq!(request(&m, &r), [0, 0, 0, 0, 0, 0, 0, 64, 2, 0, 0, 0, 0, 0, 128, 63, 0, 0, 0, 0, 0, 0, 0, 65]);
        let bytes = [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0];
        assert_eq!(response(0, r.out), bytes);
        let ty = m.fn_(m.flows[r.flow].fns.render.unwrap()).ret;
        compare("C", &m, ty, m.flows[r.flow].out_per_frame.is_some(), r.out, &bytes, None)
    };
    let mut it = Interp::new(&m);
    it.on_render(&observe);
    it.call(onsa_core::FnId(test as u32), vec![]).unwrap();
    assert!(seen.get());
}

#[test]
fn planar_indices_and_non_float_differences() {
    let mut m = Module::default();
    let b = m.tys.intern(TyKind::Buf(Types::U32));
    let a = m.tys.intern(TyKind::Array(b, 2));
    let ty = def(&mut m, TypeDefKind::Struct { fields: vec![("right".into(), a)] });
    let channel = |n| Buf(slot(Array(ArrayData::Any(vec![U32(n)]))));
    let out = Struct(vec![Array(ArrayData::Any(vec![channel(7), channel(8)]))]);
    let reply = [0, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 9, 0, 0, 0];
    assert_eq!(
        compare("C", &m, ty, false, &out, &reply, None).unwrap_err(),
        "right[1][0] is 8 in the interpreter and 9 in C"
    );
    let mut s = Stats::default();
    compare("C", &m, ty, false, &out, &reply, Some(&mut s)).unwrap();
    assert!(s.other);
}

#[test]
fn event_variant_sizes_do_not_shift_the_next_value() {
    let mut m = Module::default();
    let f = Types::float(FloatKind::F32);
    let ty = def(&mut m, TypeDefKind::Enum { variants: vec![("Off".into(), vec![]), ("On".into(), vec![f])] });
    let pair = m.tys.intern(TyKind::Tuple(Box::new([Types::U32, ty])));
    let output = outputs(&mut m, pair);
    let a = Tuple(vec![U32(0), Enum { tag: 0, fields: vec![] }]);
    let b = Tuple(vec![U32(1), Enum { tag: 1, fields: vec![F32(1.)] }]);
    let out = Struct(vec![Buf(slot(Array(ArrayData::Any(vec![a, b]))))]);
    let reply = [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 128, 127, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 64];
    let err = compare("C", &m, output, true, &out, &reply, None).unwrap_err();
    assert_eq!(err, "left[0].1.tag is 0 in the interpreter and 1 in C");
    let mut s = Stats::default();
    compare("C", &m, output, true, &out, &reply, Some(&mut s)).unwrap();
    assert_eq!((s.max_error, s.db(), s.other), (1., Some(0.), true));
}

/// The fields of another arm are not compared: the tag differs, no more.
#[test]
fn another_arm_is_only_another_value() {
    let mut m = Module::default();
    let f = Types::float(FloatKind::F32);
    let ty = def(&mut m, TypeDefKind::Enum { variants: vec![("A".into(), vec![f]), ("B".into(), vec![f])] });
    let output = outputs(&mut m, ty);
    let out = |tag, x| {
        let v = Enum { tag, fields: vec![F32(x)] };
        Struct(vec![Buf(slot(Array(ArrayData::Any(vec![v]))))])
    };
    let mut s = Stats::default();
    compare("C", &m, output, false, &out(0, 1.), &response(0, &out(1, f32::INFINITY)), Some(&mut s)).unwrap();
    assert_eq!((s.max_error, s.db(), s.other), (0., None, true));
}

#[test]
fn a_sum_past_f64_gives_no_ratio() {
    let mut m = Module::default();
    let ty = outputs(&mut m, Types::float(FloatKind::F64));
    let out = |x| Struct(vec![Buf(slot(Array(ArrayData::Any(vec![F64(x)]))))]);
    for (a, b) in [(1e200, 1.0000001e200), (f64::MAX, -f64::MAX), (1e-200, 2e-200)] {
        let mut s = Stats::default();
        compare("C", &m, ty, false, &out(a), &response(0, &out(b)), Some(&mut s)).unwrap();
        assert!(s.max_error > 0. && s.db().is_none(), "{a} {b}: {:?}", s.db());
    }
}

#[test]
fn zero_frames_and_f64_nan() {
    let mut m = Module::default();
    let ty = outputs(&mut m, Types::float(FloatKind::F64));
    let out = |xs| Struct(vec![Buf(slot(Array(ArrayData::Any(xs))))]);
    compare("C", &m, ty, false, &out(vec![]), &[0; 8], None).unwrap();
    let bytes = [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 240, 255];
    compare("C", &m, ty, false, &out(vec![F64(f64::NAN)]), &bytes, None).unwrap();
    let v = out(vec![F64(0.)]);
    let mut s = Stats::default();
    assert!(compare("C", &m, ty, false, &v, &bytes, Some(&mut s)).unwrap_err().contains("left[0]"));
    assert_eq!((s.max_error, s.db(), s.other), (0., None, false));
}

/// §11.6, §13.4, §15.5. Both FP modes, including the non-exported flows of wire.md §9 A–D.
#[test]
fn c_render_calls() {
    use crate::backends::c::{EXIT_PANIC, EXIT_SIGNAL, EXIT_TIMEOUT, TIMEOUT_SECONDS};
    use crate::{Loaded, PackageInput, Purpose, analyze_loaded, lower_evaluated};
    use onsa_backend_c::{EmitOptions, INTERNAL_HEADER_NAME, RUNTIME_HEADER_NAME, test_unit};
    use std::{
        cell::RefCell,
        fs,
        io::Write,
        process::{Command, Stdio},
    };
    let src = r#"
use std.math.{exp, exp2, log, log2, sin, cos, tan, tanh, pow, sqrt}
flow math32(x: F32 at sample) -> [F32; 11] at sample {
  [exp(x), exp2(x), log(x), log2(x), sin(x), cos(x), tan(x), tanh(x), pow(x, 3.0), pow(0.0, x), sqrt(x)]
}
flow math64(x: F64 at sample) -> [F64; 11] at sample {
  [exp(x), exp2(x), log(x), log2(x), sin(x), cos(x), tan(x), tanh(x), pow(x, 3.0), pow(0.0, x), sqrt(x)]
}
pub enum Shape { Circle(F32), Rect(F32, F32), Off }
pub struct Tap { delay: U32, gain: F32 }
pub struct Stereo { l: F32, r: F32 }
flow probe(x: F32 at sample, taps: [Tap; 2] at init, shape: Shape at init,
           mix: F32 at param, on: Bool at param, tag: Char at param) -> F32 at sample {
  let k = match shape {
    Shape.Circle(r) => r,
    Shape.Rect(w, h) => w * h,
    Shape.Off => 0.0,
  }
  let t = if tag == 'A' { 1.0 } else { 0.0 }
  if on { x * mix + k + taps[1].gain + t } else { x }
}
flow hold(m: U32 at event) -> U32 at sample { m }
flow echo_ev(m: U32 at event) -> U32 at event { Some(m) }
flow split(x: F32 at sample) -> Stereo at sample { Stereo { l: x, r: -x } }
flow widen(x: F32 at sample) -> [F32; 2] at sample { [x, x * 2.0] }
flow merge(a: U32 at event, b: U32 at event) -> U32 at sample { (a at sample) + b }
flow send(x: U32 at sample) -> Shape at event {
  if x == 0 { None } else { Some(Shape.Circle(F32.from(x))) }
}
flow big(x: F32 at sample, taps: [Tap; 2] at param) -> F32 at sample {
  delay~(x, 131072) + taps[0].gain
}
test "calls" {
  let taps = [Tap { delay: 1, gain: 0.5 }, Tap { delay: 2, gain: 0.25 }]
  let cfg = probe.Config { taps: taps, shape: Shape.Rect(2.0, 3.0) }
  let p = probe.render(cfg, probe.Params { mix: 0.5, on: true, tag: 'A' }, [1.0, 2.0], 48000.0)
  assert p.out[0] == 7.75 && p.out[1] == 8.25
  let _ = hold.render([hold.Event.m(1, 7), hold.Event.m(3, 9)], 5, 48000.0)
  let _ = echo_ev.render([echo_ev.Event.m(1, 7), echo_ev.Event.m(3, 9)], 5, 48000.0)
  let _ = split.render([2.0, 2.0], 48000.0)
  let _ = widen.render([2.0, 2.0], 48000.0)
  let _ = merge.render([merge.Event.a(0, 1), merge.Event.b(2, 10), merge.Event.a(3, 5)], 5, 48000.0)
  let _ = send.render([1, 0], 48000.0)
  let _ = big.render(big.Params { taps: taps }, [1.0], 48000.0)
  let _ = split.render(Buf.filled(0, 0.0), 48000.0)
  let _ = echo_ev.render([], 0, 48000.0)
  let _ = math32.render([0.5], 48000.0)
  let _ = math64.render([0.5], 48000.0)
}"#;
    let mut loaded = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
    let a = analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    let mut m = lower_evaluated(&a, Purpose::Test).unwrap();
    assert!(m.exports.flows.is_empty());
    let flows: Vec<_> = (0..m.flows.len()).rev().collect();
    assert_eq!(flows.len(), 10);
    let fp = onsa_core::reach::flow_fp(&m);
    let math = |name: &str| m.flows.iter().position(|f| f.name == name).unwrap();
    let (math32, math64) = (math("t.math32"), math("t.math64"));
    let only = test_unit::emit_soft(&m, &[math32], &fp, false).unwrap();
    assert!(only.source.contains("onsa__test_sinf(") && !only.source.contains("onsa__test_sin("));
    let dir = std::env::temp_dir().join(format!("onsa-wire-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    for ftz in [false, true] {
        let opts = EmitOptions {
            test_soft: true,
            fp_ftz: ftz,
            locate: Some(Box::new(|_| ("t.onsa".into(), 7))),
            ..Default::default()
        };
        let unit = test_unit::emit(&m, &flows, &opts).unwrap();
        assert!(unit.headers.is_empty() && unit.source.contains("__guarded"));
        assert!(unit.source.contains("onsa__test_expf(") && !unit.source.contains("onsa__test_sqrt"));
        let soft = test_unit::emit_soft(&m, &flows, &fp, ftz).unwrap();
        assert_eq!(soft.source.matches(" onsa__test_").count(), 18);
        assert!(!soft.source.contains("ONSA__FP_FTZ"));
        assert_eq!(soft.source.contains("FP_SUBNORMAL"), ftz);
        fs::write(dir.join("soft.c"), soft.source).unwrap();
        fs::write(dir.join("unit.c"), unit.source).unwrap();
        if !ftz {
            // Check the remaining host constants without raising signals or waiting for an alarm.
            let host = format!(
                r#"{}
_Static_assert(EXIT_SIGNAL == {EXIT_SIGNAL}, "signal exit");
_Static_assert(EXIT_TIMEOUT == {EXIT_TIMEOUT}, "timeout exit");
_Static_assert(TIMEOUT_SECONDS == {TIMEOUT_SECONDS}, "render timeout");
"#,
                test_unit::HOST
            );
            fs::write(dir.join("host.c"), host).unwrap();
            fs::write(dir.join(INTERNAL_HEADER_NAME), unit.internal_header).unwrap();
            fs::write(dir.join(RUNTIME_HEADER_NAME), unit.runtime_header).unwrap();
        }
        assert!(
            crate::build::cc()
                .current_dir(&dir)
                .args(crate::platform("host").unwrap().cflags)
                .args([
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-pedantic",
                    "-DONSA_PANIC_HANDLER=onsa__test_panic",
                    "unit.c",
                    "soft.c",
                    "host.c",
                    "-o",
                    "run",
                    "-lm"
                ])
                .status()
                .unwrap()
                .success()
        );
        let run = |input: &[u8], code| {
            let mut child = Command::new(dir.join("run")).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
            child.stdin.take().unwrap().write_all(input).unwrap();
            let output = child.wait_with_output().unwrap();
            assert_eq!(output.status.code(), Some(code), "{:?}", output.stdout);
            let mut input = output.stdout.as_slice();
            let mut replies = vec![];
            while !input.is_empty() {
                replies.extend(crate::backends::c::reply(&mut input).unwrap());
            }
            replies
        };
        // Snapshot the bytes while the interpreter still owns the Bufs. Close
        // stdin before checking replies so a short reply cannot hang the test.
        let calls = RefCell::new(vec![]);
        let observe = |r: Rendered| {
            let ty = m.fn_(m.flows[r.flow].fns.render.unwrap()).ret;
            calls.borrow_mut().push((
                request(&m, &r),
                ty,
                m.flows[r.flow].out_per_frame.is_some(),
                response(REPLY_OK, r.out),
            ));
            Ok(())
        };
        let mode = crate::platform("host").unwrap().fp_arch().fp_mode(ftz).unwrap();
        let mut it = onsa_interp::Interp::with_fp(&m, mode);
        it.on_render(&observe);
        let test = m.fns.iter().position(|f| f.test.is_some()).unwrap();
        it.call(onsa_core::FnId(test as u32), vec![]).unwrap();
        // Pass raw subnormals in the input buffers even under FTZ. log(x) and
        // pow(0,x) expose missed argument flushes. exp(-90/-710) and the negative
        // cube expose missed result flushes and the sign of zero.
        for (i, tiny, underflow, cube) in
            [(math32, f32::from_bits(1) as f64, -90., -1e-14), (math64, f64::from_bits(1), -710., -1e-105)]
        {
            let xs = [0.5, -1.25, 0., -0., f64::INFINITY, f64::NEG_INFINITY, f64::NAN, tiny, -tiny, underflow, cube];
            let a = if i == math32 {
                ArrayData::F32(xs.map(|x| x as f32).to_vec())
            } else {
                ArrayData::Any(xs.map(F64).to_vec())
            };
            let span = Span(SpanRef { root: slot(Array(a)), projs: vec![], start: 0, len: xs.len() as u32 });
            it.call(m.flows[i].fns.render.unwrap(), vec![span, F32(48000.)]).unwrap();
        }
        let calls = calls.borrow();
        assert_eq!(calls.len(), 14);
        assert_eq!(&calls[2].0[4..8], &[2, 0, 0, 0]);
        assert_eq!(&calls[6].0[4..8], &[2, 0, 0, 0]);
        let input: Vec<u8> = calls.iter().flat_map(|c| c.0.iter().copied()).collect();
        let replies = run(&input, 0);
        let mut rest = replies.as_slice();
        for (_, ty, events, bytes) in calls.iter() {
            let (one, next) = rest.split_at(bytes.len());
            let out = read(&m, *ty, &mut &bytes[4..]);
            compare("C", &m, *ty, *events, &out, one, None).unwrap();
            rest = next;
        }
        assert!(rest.is_empty());

        if ftz {
            continue;
        }
        let mut short = calls[2].0.clone();
        short[4..8].fill(0);
        let mut expected = REPLY_PANIC.to_le_bytes().to_vec();
        for text in ["event output too small", "t.onsa"] {
            expected.extend((text.len() as u32).to_le_bytes());
            expected.extend(text.as_bytes());
        }
        expected.extend(7u32.to_le_bytes());
        assert_eq!(run(&short, EXIT_PANIC), expected);
        assert!(run(&calls[0].0[..2], 4).is_empty());
        assert!(run(&calls[0].0[..7], 4).is_empty());
        assert!(run(&u32::MAX.to_le_bytes(), 4).is_empty());
        let mut invalid = calls[0].0.clone();
        invalid[4 + 28 + 4] = 2; // probe.Params.on
        assert!(run(&invalid, 4).is_empty());
    }
    fs::remove_dir_all(dir).unwrap();

    m.soft.clear();
    let err = std::panic::catch_unwind(|| test_unit::emit_soft(&m, &[math32], &fp, false)).unwrap_err();
    let bug = err.downcast::<onsa_diag::internal::InternalBug>().unwrap();
    assert_eq!(bug.span, Some(m.flows[math32].name_span));
    assert!(bug.message.contains("missing soft binding"));
}
