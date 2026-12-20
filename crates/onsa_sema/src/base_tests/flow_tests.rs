//! One extra module of std and its callers, shared by the plan and Core tests.
use onsa_diag::Code;

pub const FLOWS: &str = "pub struct Gain {
  level: F32 = 1.0,
}

@latency(samples: 2, seconds: 0.5)
pub flow gain(
  x: F32 at sample,
  @param(min: 0.0, max: 1.0, default: 0.5)
  level: F32 at block,
) -> F32 at sample {
  x * level
}

pub flow dup2(x: F32 at sample) -> F32 at (sample * 2) { [x, x] }
pub flow fold2(x: F32 at (sample * 2)) -> F32 at sample { (x[0] + x[1]) * 0.5 }
pub flow ticks() -> U32 at sample { sample_tick() }
pub flow forward(e: U32 at event) -> U32 at event { Some(e) }

pub flow leaf(x: F32 at sample) -> F32 at sample { x }
pub flow mid(x: F32 at sample) -> F32 at sample { leaf~(x) }
pub flow nested(p: F32 at block, q: F32 at init) -> F32 at sample { mid~(p) + mid~(q) }
pub flow slow(x: F32 at (sample / 4096)) -> F32 at sample { leaf~(x).down~(4096) at sample }

pub flow h(c: F32 at (sample / 1048576), x: F32 at sample) -> F32 at sample {
  x * (c at sample)
}

pub flow g(x: F32 at sample) -> F32 at sample {
  h~(0.5, x)
}

pub flow wg(x: F32 at sample) -> F32 at sample { g~(x) }
";

// Reuse every group, including the last one regardless of their order.
pub const REUSE: &str = "use std.trial.{mid, leaf, h}

pub flow f(p: F32 at block, q: F32 at init, x: F32 at sample) -> F32 at sample {
  mid~(p) + mid~(q) + leaf~(p) + leaf~(q) + h~(0.5, x)
}
";
pub const NEW_GROUP: &str =
    "use std.trial.{gain}\n\n@export\npub flow f(x: F32 at sample) -> F32 at sample { gain~(x, 0.5) }\n";
pub const TWICE: &str = "fn size() -> U32 { 3 }\nconst N: U32 = size()\npub fn f(x: [U32; N]) -> U32 { x[0] }\n";

pub const CASES: &[(&str, Option<Code>)] = &[
    ("", None),
    (REUSE, None),
    (NEW_GROUP, None),
    (
        "use std.trial.{dup2, fold2, mid}\n\npub flow f(x: F32 at sample) -> F32 at sample { fold2~(mid~(dup2~(x)).up~(2)) }\n",
        None,
    ),
    (
        "use std.trial.{ticks, forward}\n\npub flow f(e: U32 at event) -> U32 at sample { ticks~() + (forward~(e) at sample) }\n",
        None,
    ),
    (TWICE, None),
    ("impl I32 {\n  pub fn twice(self) -> I32 { self * 2 }\n}\n", Some(Code::E0307)),
    (
        "use std.trial.{slow}\n\npub flow f(k: F32 at block) -> F32 at sample { slow~(k).down~(8192) at sample }\n",
        Some(Code::E0808),
    ),
    (
        "use std.trial.{g}\n\npub flow f(k: F32 at block) -> F32 at sample {\n  let y = g~(k).down~(4096)\n  y at sample\n}\n",
        Some(Code::E0808),
    ),
];
