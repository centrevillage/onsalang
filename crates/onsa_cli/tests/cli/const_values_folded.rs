//! The definitions of the `const`s in the C that `onsa build` writes (W9-13 C1b, spec §6.6, S-918): the `const`s of the same type and the same evaluated value are one
//! definition (`static const`) of the C, and the `const`s that differ in the type or in the value are not (the values are the ones that the build evaluates; the C
//! of every value is run in tests/spec/c_runtime/c_const_values/equal.onsa).
//!
//! The package holds, each read by an exported function so that the C keeps it (the count is of the definitions that `onsa build` writes for the package):
//! - `A1`, `A2`, `A3` (`A1` by name), and the `TABLE` of the instances `Ring::[F32, 4]` and `Ring::[U8, 3]`, all the `[U32; 2]` of `[1, 2]`: one definition (a `const`
//!   of a generic `impl` is one for each instance, and these two have the same type and value as `A1`; the `const`s of two modules are in
//!   tests/spec/c_runtime/c_const_values/equal.onsa).
//! - `B1` (`[I32; 2]`) and `C1` (`[U8; 2]`) have the value `[1, 2]` at other types: two more.
//! - `Z1` and `Z2` (`[F32; 2]` of `[0.0, 1.0]`) are one, and `Z3` (`[-0.0, 1.0]`) is another, as `-0.0` is not `0.0` although they are equal (§3.4: the bits tell them apart): two.
//! - `N1` and `N2` hold a NaN made by `F32.NAN` and by `0.0 / 0.0` (a NaN is a NaN, §3.4: "どの NaN でも同じに振る舞う"): one.
//! - `P1` and `P2` (`Pt`) are one, and `V1` (`Vec2`, the same fields and values) is another type: two.
//! - `ROWS` (three equal rows) is a table of its own type; its rows are parts of it, and are not definitions that the count sees: one.
//!
//! The total is 9. (Before W9-13 C1b every `const` that is read has its own definition: 16.)

use crate::test_support::{Dir, run};

const MANIFEST: &str = "[package]\nname = \"demo\"\nedition = \"2026\"\n\n[export]\nprefix = \"fo_\"\n\n[targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nprovides = []\n";

const SRC: &str = "pub struct Pt {
  x: I32,
  y: I32,
}

pub struct Vec2 {
  x: I32,
  y: I32,
}

pub struct Ring[T, const N: U32] {
  a: [T; N],
}

impl[T, const N: U32] Ring[T, N] {
  pub const TABLE: [U32; 2] = [1, 2]
}

const A1: [U32; 2] = [1, 2]
const A2: [U32; 2] = [1, 2]
const A3: [U32; 2] = A1
const B1: [I32; 2] = [1, 2]
const C1: [U8; 2] = [1, 2]
const Z1: [F32; 2] = [0.0, 1.0]
const Z2: [F32; 2] = [0.0, 1.0]
const Z3: [F32; 2] = [-0.0, 1.0]
const N1: [F32; 2] = [F32.NAN, 1.0]
const N2: [F32; 2] = [0.0 / 0.0, 1.0]
const P1: Pt = Pt { x: 1, y: -2 }
const P2: Pt = Pt { x: 1, y: -2 }
const V1: Vec2 = Vec2 { x: 1, y: -2 }
const ROWS: [[U32; 2]; 3] = [[1, 2], [1, 2], [1, 2]]

@export
pub fn ints() -> I64 {
  let a = (A1[0] + A2[1] + A3[0]) as I64
  let b = (B1[1] as I64) + (C1[1] as I64)
  let c = ((P1.x + P2.y) as I64) + (V1.y as I64)
  let d = (ROWS[0][0] + ROWS[2][1]) as I64
  let e = (Ring::[F32, 4].TABLE[0] + Ring::[U8, 3].TABLE[1]) as I64
  a + b + c + d + e
}

@export
pub fn floats() -> F32 {
  Z1[0] + Z2[1] + Z3[0] + N1[1] + N2[1]
}
";

#[test]
fn consts_of_one_type_and_value_are_one_definition() {
    let d = Dir::bare("const_values_folded");
    d.write("onsa.toml", MANIFEST);
    d.write("m.onsa", SRC);
    let out = run(d.root(), &["build", "--target", "host", "."]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let c = std::fs::read_to_string(d.root().join("target/host/onsa_demo.c")).expect("the C source");
    let defs: Vec<&str> = c.lines().filter(|l| l.starts_with("static const ") && l.contains(" = ")).collect();
    assert_eq!(defs.len(), 9, "the definitions of the constants: {defs:#?}");
}
