//! The `const`s of a named function value (W8-09 U2b, spec §6.6, §5.3): a `const` whose
//! initializer is one, one evaluated to one at build time, and the default of a field of a function
//! type, read and called. `check` and `test` take them; `build` stops at the C backend's E0200 of
//! function values (until W8-09 U5a), each at the initializer the user wrote (one evaluated, of
//! the value it was evaluated to) and none an internal error or one of a `const` initializer.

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
fn consts_of_function_values_are_checked_run_and_stopped_by_the_c_backend() {
    let d = Dir::bare("fn_value_consts");
    d.write("onsa.toml", MANIFEST);
    d.write("m.onsa", SRC);
    let out = run(d.root(), &["check", "."]);
    assert_eq!((out.code, out.stdout.as_str(), out.stderr.as_str()), (0, "", ""));
    let out = run(d.root(), &["test", "."]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("1 passed, 0 failed"), "{}", out.stdout);
    let out = run(d.root(), &["build", "--target", "host", "."]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let text = format!("{}{}", out.stdout, out.stderr);
    let heads: Vec<&str> = text.lines().filter(|l| l.contains(": error[")).collect();
    let fn_values = "error[E0200]: this version does not support function values";
    assert!(heads.iter().all(|l| l.contains(fn_values)), "{text}");
    for at in ["m.onsa:3:23:", "m.onsa:10:31:", "m.onsa:16:27:", "m.onsa:21:3:"] {
        assert!(heads.iter().any(|l| l.starts_with(at)), "{at}: {text}");
    }
}
