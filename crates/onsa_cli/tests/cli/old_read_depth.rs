//! M11-02 U1 (R-656, §12.5, §3.5): the old value read before a write is read
//! from its place and not by a call, so the limit of the call depth is still
//! reached at the write (`put`, line 12), as without the rewrite (`leafy` is
//! rewritten: its `old` shares the storage of `a`).

use crate::test_support;

use test_support::*;

const SRC: &str = r#"rt fn put(m: [F32; 8], i: U32, x: F32) -> [F32; 8] {
  var n = m
  n[i] = x
  n
}
rt fn get(m: [F32; 8], i: U32) -> F32 {
  m[i]
}
fn leafy(k: U32, x: F32) -> F32 {
  var a = [x; 8]
  let old = a
  let b = put(old, 1, 10.0)
  let y = get(old, k)
  let z = get(old, k)
  a = b
  y + z + a[1]
}
fn rec(n: U32, k: U32, x: F32) -> F32 {
  if n == 0 {
    leafy(k, x)
  } else {
    rec(n - 1, k, x)
  }
}
test "at the depth limit" {
  assert rec(126, 1, 1.0) == 12.0
}
"#;

#[test]
fn the_depth_limit_is_reached_at_the_write() {
    let d = Dir::pkg("old_read_depth");
    d.write("m.onsa", SRC);
    let (out, doc) = test_json(d.root(), &[&d.arg()]);
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    let f = failure_of(record(&doc, "m", "at the depth limit"));
    assert_eq!(span_of(&f["span"]), span("m.onsa", 12, 11, 12, 28), "{f}");
}
