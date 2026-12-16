//! The public constants whose initializers hold local bindings and a `par` (W9-11 E5, spec §6.6, §18.2, S-1177 (decision 4), S-1272): `onsa interface` writes the
//! declarations of the constants and no name that the compiler makes for the evaluation of an initializer (the names that start with `__` are the compiler's, §2.3),
//! and `onsa build` ends with 0 and the C holds the evaluated values as static data (`static const`), not as a function that the program calls to make them.
//!
//! The values are worked out by hand: `TABLE` is `[11, 22, 33]` (`base` is 10, the element `i` is `base + 11 * (i + 1) - 10`: 11, 22, 33), `TOTAL` is
//! 66 (the sum of the elements, by a `for` over a `var`).

use crate::test_support::{Dir, run};

const MANIFEST: &str = "[package]\nname = \"demo\"\nedition = \"2026\"\n\n[export]\nprefix = \"ci_\"\n\n[targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\nprovides = []\n";

const SRC: &str = "pub const TABLE: [U32; 3] = {
  let base: U32 = 10
  par i in 0 ..< 3 { base + 11 * (i + 1) - 10 }
}

pub const TOTAL: U32 = {
  var s: U32 = 0
  for i in 0 ..< 3 {
    s = s + TABLE[i]
  }
  s
}

@export
pub fn total() -> U32 {
  TABLE[0] + TOTAL
}
";

#[test]
fn interface_of_constants_with_local_bindings_names_nothing_the_compiler_made() {
    let d = Dir::bare("const_init_bindings_interface");
    d.write("onsa.toml", MANIFEST);
    d.write("m.onsa", SRC);
    let out = run(d.root(), &["interface", "m.onsa"]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("pub const TABLE: [U32; 3]"), "the declaration of TABLE: {}", out.stdout);
    assert!(out.stdout.contains("pub const TOTAL: U32"), "the declaration of TOTAL: {}", out.stdout);
    assert!(!out.stdout.contains("__"), "a name that the compiler made is written: {}", out.stdout);
}

#[test]
fn build_of_constants_with_local_bindings_has_static_data() {
    let d = Dir::bare("const_init_bindings_build");
    d.write("onsa.toml", MANIFEST);
    d.write("m.onsa", SRC);
    let out = run(d.root(), &["build", "--target", "host", "."]);
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    let c = std::fs::read_to_string(d.root().join("target/host/onsa_demo.c")).expect("the C source");
    let defs: Vec<&str> = c.lines().filter(|l| l.starts_with("static const ") && l.contains(" = ")).collect();
    assert!(
        defs.iter().any(|l| l.contains("22") && l.contains("33")),
        "the evaluated TABLE is a static const: {defs:#?}"
    );
    assert!(defs.iter().any(|l| l.contains("66")), "the evaluated TOTAL is a static const: {defs:#?}");
}
