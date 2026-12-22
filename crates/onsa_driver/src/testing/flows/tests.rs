//! Automatic checks of exports (§9.2, §11.6, §13.4, §18.1, §18.2).
use super::*;
use crate::backends::Backends;
use crate::{TestReport, TestRun, run_tests, testing::tests::lower};

pub(super) fn edit(opts: &TestOptions, start: u32, out: &Value, mut used: Value) -> Value {
    if start != 0
        && let Some(edit) = opts.edit_split
    {
        edit(out, &mut used);
    }
    used
}

fn run(src: &str, opts: TestOptions) -> TestReport {
    let (sources, m) = lower(&[("dsp.onsa", src)]);
    let result = run_tests(&sources, &m, &TestOptions { flows: true, ..opts }).unwrap();
    let TestRun::Ran(r) = result else { panic!("{result:?}") };
    r
}

#[test]
fn state_channels_events_and_skips() {
    let r = run(
        r#"pub struct Stereo { pair: [F32; 2], extra: F64 }
flow acc(x: F32 at sample) -> F32 at sample {
  let y: F32 = prev~(^y) + x
  y
}
@export pub flow bus(x: [F32; 2] at sample, y: F64 at sample,
  @param(min: 0.0, max: 2.0, default: 1.0) gain: F32 at param) -> Stereo at sample {
  let z = par~ i in 0 ..< 2 { acc~(x[i] * gain).when~(x[i] > 0.0) }
  Stereo { pair: z, extra: y }
}
@export pub flow echo(e: U32 at event) -> U32 at event { Some(e) }
@export pub flow hold(a: F32 at event, b: F32 at event) -> F32 at sample { (a at sample) + b }
@export pub flow slow(@param(min: 0.0, max: 1.0, default: 1.0) x: F32 at param) -> F32 at sample { acc~(x).down~(4) at sample }
@export pub flow skip_init(cfg: F32 at init) -> F32 at sample { cfg }
@export pub flow skip_sample(bits: U32 at sample) -> U32 at sample { bits }
@export pub flow stereo(x: [F32; 2] at sample) -> [F32; 2] at sample { x }
test "also" { let _ = echo.render([], 2, 48000.0) }"#,
        TestOptions { backends: Some(Backends::All), ..Default::default() },
    );
    assert_eq!(r.tests.len(), 1);
    assert_eq!(r.flows.len(), 7);
    assert!(r.tests[0].failure.is_none() && r.flows.iter().all(|f| f.failure.is_none()), "{r:?}");
    assert_eq!(r.compared, Some(6));
    for (i, parts) in [(3, ["init", "cfg"]), (4, ["sample", "bits"])] {
        assert_eq!(r.flows[i].status(), "skipped");
        assert!(parts.iter().all(|s| r.flows[i].reason.as_ref().unwrap().contains(s)));
    }
}

#[test]
fn nonfinite_panic_and_continue() {
    let src = r#"rt fn get(i: U32) -> F32 {
  let xs: [F32; 2] = [0.0, 1.0]
  xs[i]
}
pub struct Pair { x: [F64; 2] }
@export pub flow blow(x: F32 at sample) -> F32 at sample {
  let y: F32 = x + prev~(^y) * 1.0e30
  y
}
@export pub flow end(@param(min: 1.0, max: 2.0, default: 1.0) g: F64 at param,
  @param(default: true) on: Bool at param) -> Pair at sample {
  Pair { x: [g, if on && g >= 2.0 { F64.INFINITY } else { g }] }
}
@export pub flow event_bad(e: F32 at event) -> F32 at event { Some(1.0 / e) }
@export pub flow index(e: U32 at event) -> F32 at sample { get(e +| 1) }
@export pub flow last() -> F32 at sample { 0.0 }"#;
    let r = run(src, TestOptions::default());
    assert_eq!(r.flows.len(), 5);
    let failure = |i: usize| r.flows[i].failure.as_ref().unwrap();
    for (i, path, input) in [(0, "out[2]", "impulse"), (1, "x[1][0]", "g: 2.0"), (2, "out[0]", "Event.e")] {
        let f = failure(i);
        assert_eq!(f.origin.kind(), "assert");
        assert!(f.message.contains(path) && f.message.contains("inf"), "{f:?}");
        assert!(f.input.as_ref().unwrap().contains(input));
        assert!(f.calls.is_empty());
        assert_eq!(&src[f.span.start as usize..f.span.end as usize], r.flows[i].name);
    }
    assert!(failure(1).input.as_ref().unwrap().contains("on: true"));
    let f = failure(3);
    assert_eq!(f.origin.kind(), "panic");
    assert_eq!(&src[f.span.start as usize..f.span.end as usize], "xs[i]");
    let [at] = f.calls[..] else { panic!("{f:?}") };
    assert_eq!(&src[at.start as usize..at.end as usize], "get(e +| 1)");
    assert_eq!(r.flows[4].status(), "ok");
}

#[test]
fn signed_zero_in_second_call() {
    let r = run(
        "@export pub flow zero() -> F32 at sample { 0.0 }",
        TestOptions {
            edit_split: Some(|out, _| {
                let Value::Span(s) = out else { panic!() };
                let Value::Array(a) = &mut *s.root.borrow_mut() else { panic!() };
                a.set(s.start, Value::F32(-0.0), None);
            }),
            ..Default::default()
        },
    );
    let f = r.flows[0].failure.as_ref().unwrap();
    assert_eq!(f.message, "out[65] is 0.0 in one call and -0.0 in two");
    assert!(f.input.as_ref().unwrap().contains("65"));
}

#[test]
fn event_count_before_reading() {
    let r = run(
        "@export pub flow echo(e: U32 at event) -> U32 at event { Some(e) }",
        TestOptions {
            edit_split: Some(|out, used| {
                let Value::Span(s) = out else { panic!() };
                *used = Value::U32(s.len + 1);
            }),
            ..Default::default()
        },
    );
    let f = r.flows[0].failure.as_ref().unwrap();
    assert_eq!(f.origin.kind(), "assert");
    assert!(f.message.contains("capacity"), "{f:?}");
}

#[test]
fn both_c_builds_and_count_once() {
    let src = r#"use std.math.exp
@export pub flow curve(x: F32 at sample) -> F32 at sample { exp(x) }
test "manual" { let _ = curve.render([0.0], 48000.0) }"#;
    let opts = TestOptions { backends: Some(Backends::All), ..Default::default() };
    let r = run(src, opts.clone());
    assert_eq!((r.compared, r.stats.len()), (Some(2), 1));
    assert_eq!(r.flows[0].status(), "ok");
    for soft in [true, false] {
        let edit: fn(&std::path::Path, bool, &mut String) = if soft {
            |_, soft, src| {
                if soft {
                    inject(src, "9.0f")
                }
            }
        } else {
            |_, soft, src| {
                if !soft {
                    inject(src, "INFINITY")
                }
            }
        };
        let r = run(src, TestOptions { edit_c: Some(edit), ..opts.clone() });
        assert!(r.tests[0].failure.is_none());
        assert_eq!(r.compared, Some(2));
        let f = r.flows[0].failure.as_ref().unwrap();
        assert_eq!(f.backend.as_ref().unwrap().flow, "dsp.curve");
        assert!(f.message.contains("out[0]") && f.calls.is_empty(), "{f:?}");
        assert!(f.input.as_ref().unwrap().contains("impulse"));
    }
    fn inject(src: &mut String, value: &str) {
        let at = src.find("onsa__test_write(&(uint32_t){0}").unwrap();
        src.insert_str(at, &format!("if (a0.ptr[0] == 1.0f) out.ptr[0] = {value};\n"));
    }
}

#[test]
fn c_only_panic_and_normal_difference() {
    let r = run(
        r#"use std.math.exp
@export pub flow curve(x: F32 at sample) -> F32 at sample { exp(x) }
@export pub flow hits(x: F32 at sample) -> F32 at event { if x > 0.0 { Some(x) } else { None } }
test "manual" { let _ = curve.render([0.0], 48000.0) }"#,
        TestOptions {
            backends: Some(Backends::All),
            edit_c: Some(|_, soft, src| {
                let at = src.find("onsa__test_write(&(uint32_t){0}").unwrap();
                src.insert_str(
                    at,
                    if soft {
                        "if (a0.ptr[0] == 1.0f) onsa__test_panic(\"C only\", \"dsp.onsa\", 2);\n"
                    } else {
                        "if (a0.ptr[0] < 0.0f || a0.ptr[0] > 0.0f) out.ptr[0] += 0.5f;\n"
                    },
                );
            }),
            ..Default::default()
        },
    );
    let f = r.flows[0].failure.as_ref().unwrap();
    assert!(f.message.contains("C only (dsp.onsa:2)") && f.calls.is_empty(), "{f:?}");
    assert_eq!(f.backend.as_ref().unwrap().flow, "dsp.curve");
    assert_eq!(r.flows[1].status(), "ok");
    assert_eq!(r.compared, Some(3));
}

#[test]
fn normal_difference_is_shared_with_manual_renders() {
    let r = run(
        r#"@fp(relaxed)
@export pub flow gain(x: F32 at sample) -> F32 at sample { x }
test "manual" { let _ = gain.render([0.0], 48000.0) }"#,
        TestOptions {
            backends: Some(Backends::All),
            edit_c: Some(|_, soft, src| {
                assert!(!soft);
                let at = src.find("onsa__test_write(&(uint32_t){0}").unwrap();
                src.insert_str(at, "if (a0.ptr[0] == 1.0f) out.ptr[0] = 1.5f;\n");
            }),
            ..Default::default()
        },
    );
    assert_eq!((r.compared, r.stats.len()), (Some(2), 1));
    assert_eq!(r.stats["dsp.gain"].max_error, 0.5);
    assert_eq!(r.flows[0].status(), "ok");
}

#[test]
fn reproduce_stereo_impulse_and_identify_noise() {
    let src = r#"use std.array
@export pub flow pair(x: [F64; 2] at sample) -> F64 at sample { 1.0 / (1.0 - x[1]) }
@export pub flow neg(x: F32 at sample) -> F32 at sample { if x < 0.0 { F32.INFINITY } else { x } }"#;
    let r = run(src, TestOptions { seed: 3, ..Default::default() });
    let noise = r.flows[0].failure.as_ref().unwrap().input.as_ref().unwrap();
    assert!(noise.contains("dsp.neg --seed 3") && noise.contains("neg.render(noise, 48000.0)"));
    let f = r.flows[1].failure.as_ref().unwrap();
    let call = f.input.as_ref().unwrap().split_once("pair.render").unwrap().1;
    let test = format!(
        r#"{src}
test "copy" {{
  let o = pair.render{call}
  assert o.out[0] == F64.INFINITY
}}"#
    );
    let copied = run(&test, TestOptions { filter: Some("copy".into()), ..Default::default() });
    assert!(copied.tests[0].failure.is_none(), "{copied:?}");
}
