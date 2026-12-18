//! The `const`s of a named function value (W8-09 U2b, spec §6.6, §5.3): a `const` whose
//! initializer is one, one evaluated to one at build time, and the default of a field of a function
//! type, read and called. `check`, `test` and `build` take them (the C backend lowers them since
//! W8-09 U5a: the C of the `const`s follows the prototypes of the functions they name).

use crate::test_support::{Dir, run};

const MANIFEST: &str = "[package]\nname = \"demo\"\nedition = \"2026\"\n\n[export]\nprefix = \"fv_\"\n\n[targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nprovides = []\n";

const SRC: &str = "pub struct H {
  n: U32,
  f: fn(U32) -> U32 = inc,
}

fn inc(x: U32) -> U32 {
  x + 1
}

pub const F: fn(U32) -> U32 = inc

fn pick() -> fn(U32) -> U32 {
  inc
}

const G: fn(U32) -> U32 = pick()

@export
pub fn get(x: U32) -> U32 {
  let h = H { n: 1, ... }
  F.(x) + h.f.(x) + G.(x)
}

test \"the values of the consts are called\" {
  assert get(1) == 6
}
";

#[test]
fn consts_of_function_values_are_checked_run_and_built() {
    let d = Dir::bare("fn_value_consts");
    d.write("onsa.toml", MANIFEST);
    d.write("m.onsa", SRC);
    let out = run(d.root(), &["check", "."]);
    assert_eq!((out.code, out.stdout.as_str(), out.stderr.as_str()), (0, "", ""));
    let out = run(d.root(), &["test", "."]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("1 passed, 0 failed"), "{}", out.stdout);
    let out = run(d.root(), &["build", "--target", "host", "."]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let c = std::fs::read_to_string(d.root().join("target/host/fv_demo.c")).expect("the C source");
    let (protos, consts) =
        (c.find("ONSA__INLINE uint32_t m__inc(uint32_t x);"), c.find("static const onsa__P1_U32_U32"));
    assert!(protos.is_some() && protos < consts, "{c}");
}
