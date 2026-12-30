use super::core;
use crate::{ConstId, Outcome, reach::flow_fp, values::ValueNode};

const REACH: &str = r#"use std.math.{abs, cos, exp, floor, max, min, sin, sqrt}

const K: F32 = sin(0.5)

pub struct Holder {
  gain: F32,
  curve: rt fn(F32) -> F32,
}

rt fn decay(x: F32) -> F32 {
  exp(x)
}

rt fn plain(x: F32) -> F32 {
  x + 1.0
}

rt fn wrap[T: Float](x: T) -> T {
  exp(x)
}

rt fn apply(f: rt fn(F32) -> F32, x: F32) -> F32 {
  f.(x)
}

rt fn through_value(x: F32) -> F32 {
  apply(decay, x)
}

rt fn through_closure(x: F32) -> F32 {
  apply(fn(y) { sin(y) }, x)
}

rt fn formed_only(x: F32) -> F32 {
  let h = Holder { gain: 2.0, curve: decay }
  x * h.gain
}

pub flow in_process(x: F32 at sample) -> F32 at sample {
  sin(x)
}

pub flow in_a_branch(x: F32 at sample) -> F32 at sample {
  if x > 0.0 { sin(x) } else { x }
}

pub flow in_an_rt_fn(x: F32 at sample) -> F32 at sample {
  decay(x)
}

pub flow in_a_generic(x: F32 at sample) -> F32 at sample {
  wrap(x)
}

flow inner(x: F32 at sample) -> F32 at sample {
  cos(x)
}

pub flow in_an_instance(x: F32 at sample) -> F32 at sample {
  inner~(x)
}

pub flow in_init(x: F32 at sample, f0: F32 at init) -> F32 at sample {
  let w = sin(f0)
  x * w
}

pub flow in_block(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) g: F32 at param) -> F32 at sample {
  let c = exp(g)
  x * c
}

pub flow in_a_value(x: F32 at sample) -> F32 at sample {
  through_value(x)
}

pub flow in_a_closure(x: F32 at sample) -> F32 at sample {
  through_closure(x)
}

pub flow in_a_value_not_called(x: F32 at sample) -> F32 at sample {
  formed_only(x)
}

pub flow exact_ops(x: F32 at sample) -> F32 at sample {
  max(min(abs(floor(sqrt(x))), 4.0), 0.0)
}

pub flow unreached(x: F32 at sample) -> F32 at sample {
  plain(x)
}

pub flow reads_a_const(x: F32 at sample) -> F32 at sample {
  x + K
}
"#;

/// §13.4, §15.2. Reachability after evaluation, including function values (§6.1).
#[test]
fn the_flows_that_reach_a_transcendental() {
    // (flow, whether it reaches one, where the text says so)
    let rows: &[(&str, bool, &str)] = &[
        ("in_process", true, "`sin` in `process`"),
        ("in_a_branch", true, "`sin` in one arm of an `if` in `process`"),
        ("in_an_rt_fn", true, "`process` calls an `rt fn` that calls `exp`"),
        ("in_a_generic", true, "`process` calls a generic `rt fn` that calls `exp`"),
        ("in_an_instance", true, "the flow makes an instance of a flow that calls `cos`"),
        ("in_init", true, "`sin` of an `init` input: only the `init` stage reaches it (the unit is the flow)"),
        ("in_block", true, "`exp` of a `param` input: only the `param` stage reaches it"),
        ("in_a_value", true, "an `rt fn` passes a function value to one that calls it; `exp` is in the value"),
        ("in_a_closure", true, "an `rt fn` passes an anonymous function that calls `sin`"),
        ("in_a_value_not_called", true, "an `rt fn` makes a function value (a field) that nothing calls"),
        ("exact_ops", false, "`sqrt`, `floor`, `abs`, `min`, `max` only"),
        ("unreached", false, "`decay` (with `exp`) is in the module, and this flow does not reach it"),
        // §13.4 ("Core の到達解析") and §6.6 (S-1336): a transcendental in the initializer of a `const` that the flow reads does not count: the initializer is evaluated at build time, and the harness judges the module after it.
        ("reads_a_const", false, "reads `const K: F32 = sin(0.5)`: the initializer is evaluated at build time (§6.6)"),
    ];
    let mut m = core(REACH);
    // Core has no interpreter. Supply the evaluated value of K (§6.6).
    let i = m.consts.iter().position(|c| c.name == "t.K").unwrap();
    let mut values = std::mem::take(&mut m.values);
    let k = values.intern(&m, m.consts[i].ty, ValueNode::Scalar(0x3ef57744));
    m.values = values;
    m.settle(ConstId(i as u32), Outcome::Value(k));
    let fp = flow_fp(&m);
    for &(name, want, why) in rows {
        let i = m.flows.iter().position(|f| f.name == format!("t.{name}")).unwrap();
        assert_eq!(!fp[i].transcendentals.is_empty(), want, "{name}: {why}");
    }
}

#[test]
fn the_flows_that_reach_relaxed_code() {
    let m = core(
        r#"
@fp(relaxed)
rt fn loose(x: F32) -> F32 { x * x }
rt fn apply(f: rt fn(F32) -> F32, x: F32) -> F32 { f.(x) }
pub flow direct(x: F32 at sample) -> F32 at sample { loose(x) }
@fp(relaxed)
pub flow marked(x: F32 at sample) -> F32 at sample { x }
pub flow parent(x: F32 at sample) -> F32 at sample { marked~(x) }
rt fn pass(x: F32) -> F32 { apply(loose, x) }
pub flow indirect(x: F32 at sample) -> F32 at sample { pass(x) }
pub flow separate(x: F32 at sample) -> F32 at sample { x }
"#,
    );
    let fp = flow_fp(&m);
    for (name, want) in [("direct", true), ("marked", true), ("parent", true), ("indirect", true), ("separate", false)]
    {
        let i = m.flows.iter().position(|f| f.name == format!("t.{name}")).unwrap();
        assert_eq!(fp[i].relaxed, want, "{name}");
        assert!(m.flows[i].fns.generated().all(|f| m.fn_(f).fp_relaxed == (name == "marked")));
    }
}
