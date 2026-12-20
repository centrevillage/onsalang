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
    let exact = |bytes: &[u8]| compare(&m, ty, &out, bytes, None);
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
        compare(&m, ty, &Struct(vec![buffer(a)]), &response(0, &Struct(vec![buffer(b)])), Some(stats))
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
        assert!(compare(&m, ty, &out, &bytes, None).unwrap_err().contains("left"));
        let mut s = Stats::default();
        compare(&m, ty, &out, &bytes, Some(&mut s)).unwrap();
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
        let got = compare(&m, ty, &Struct(vec![buffer(out.to_vec())]), &reply, None);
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
        compare(&m, ty, &Struct(vec![buffer(out.to_vec())]), &reply, Some(s))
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
        compare(&m, ty, &ev(out), &response(0, &ev(c)), Some(&mut s)).unwrap();
        let ratio = s.db().zip(db).map_or(s.db() == db, |(a, b)| (a - b).abs() < 1e-6);
        assert!(s.max_error == max && ratio && s.other == other, "{out:?} {c:?}: {} {:?}", s.max_error, s.db());
    }
    let nan = response(0, &ev(&[(1, f32::NAN)]));
    assert!(compare(&m, ty, &ev(&[(1, 0.5)]), &nan, Some(&mut Stats::default())).is_err());
}

#[test]
fn live_render_request_and_reply() {
    use crate::{Loaded, PackageInput, Purpose, analyze_loaded, lower_evaluated};
    use onsa_interp::Interp;
    use std::cell::Cell;
    let src = r#"flow gain(x: F32 at sample, g: F32 at block) -> F32 at sample { x * g }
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
        assert_eq!(request(&r), [0, 0, 0, 0, 0, 0, 0, 64, 2, 0, 0, 0, 0, 0, 128, 63, 0, 0, 0, 0, 0, 0, 0, 65]);
        let bytes = [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0];
        assert_eq!(response(0, r.out), bytes);
        let ty = m.fn_(m.flows[r.flow].fns.render.unwrap()).ret;
        compare(&m, ty, r.out, &bytes, None)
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
    assert_eq!(compare(&m, ty, &out, &reply, None).unwrap_err(), "right[1][0] is 8 vs 9");
    let mut s = Stats::default();
    compare(&m, ty, &out, &reply, Some(&mut s)).unwrap();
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
    let err = compare(&m, output, &out, &reply, None).unwrap_err();
    assert_eq!(err, "left[0].1.tag is 0 vs 1");
    let mut s = Stats::default();
    compare(&m, output, &out, &reply, Some(&mut s)).unwrap();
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
    compare(&m, output, &out(0, 1.), &response(0, &out(1, f32::INFINITY)), Some(&mut s)).unwrap();
    assert_eq!((s.max_error, s.db(), s.other), (0., None, true));
}

#[test]
fn a_sum_past_f64_gives_no_ratio() {
    let mut m = Module::default();
    let ty = outputs(&mut m, Types::float(FloatKind::F64));
    let out = |x| Struct(vec![Buf(slot(Array(ArrayData::Any(vec![F64(x)]))))]);
    for (a, b) in [(1e200, 1.0000001e200), (f64::MAX, -f64::MAX), (1e-200, 2e-200)] {
        let mut s = Stats::default();
        compare(&m, ty, &out(a), &response(0, &out(b)), Some(&mut s)).unwrap();
        assert!(s.max_error > 0. && s.db().is_none(), "{a} {b}: {:?}", s.db());
    }
}

#[test]
fn zero_frames_and_f64_nan() {
    let mut m = Module::default();
    let ty = outputs(&mut m, Types::float(FloatKind::F64));
    let out = |xs| Struct(vec![Buf(slot(Array(ArrayData::Any(xs))))]);
    compare(&m, ty, &out(vec![]), &[0; 8], None).unwrap();
    let bytes = [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 240, 255];
    compare(&m, ty, &out(vec![F64(f64::NAN)]), &bytes, None).unwrap();
    let v = out(vec![F64(0.)]);
    let mut s = Stats::default();
    assert!(compare(&m, ty, &v, &bytes, Some(&mut s)).unwrap_err().contains("left[0]"));
    assert_eq!((s.max_error, s.db(), s.other), (0., None, false));
}
