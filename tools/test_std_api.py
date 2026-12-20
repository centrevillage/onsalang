"""Self-tests of std_api.py (S-1449)."""
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import repo  # noqa: E402
import std_api  # noqa: E402
from selftest_support import TempRepo, quiet_out  # noqa: E402


class StdApi(TempRepo):
    def show(self, *names):
        with patch.object(std_api, "ROOT", self.repo.root):
            return quiet_out(std_api.main, names)

    def test_public(self):
        self.repo.write("std/a.onsa", """//! A
//! more
use b.c
/// hidden
priv const SECRET: U32 = 3
rt fn internal() { hidden }
/// Up
@latency(samples: 1)
pub flow up(
  x: F32 at sample,
) -> F32 at sample {
  if hidden { hidden } else { hidden }
}
pub struct S {
  /// X
  x: U32, // hidden
  /// hidden
  priv y: U32,
}
pub enum E {
  /// V
  V(S),
}
impl S {
  pub const N: U32 = 2
  priv fn secret() { hidden }
  /// Method
  pub rt fn get(self) -> U32 { hidden }
}
pub trait T {
  fn f(self)
  /// Default
  fn g(self) uses {Alloc} { hidden }
}
""")
        code, lines = self.show("a")
        self.assertEqual(code, 0)
        self.assertEqual(list(filter(None, lines)), [
            "//! A", "//! more", "/// Up", "@latency(samples: 1)", "pub flow up(", "  x: F32 at sample,",
            ") -> F32 at sample { … }", "pub struct S {", "  /// X", "  x: U32,", "}", "pub enum E {",
            "  /// V", "  V(S),", "}", "impl S {", "  pub const N: U32 = 2", "  /// Method",
            "  pub rt fn get(self) -> U32 { … }", "}", "pub trait T {", "  fn f(self)", "  /// Default",
            "  fn g(self) uses {Alloc} { … }", "}"])

    def test_names(self):
        self.repo.write("std/a.onsa", "//! A\n//! more\npub type T = U32\npub fn skip() { hidden }\n")
        self.repo.write("std/a/b.onsa", "//! B\npub target rt fn exp(x: F32) -> F32\n")
        self.assertEqual(self.show(), (0, ["a  A", "a.b  B"]))
        code, lines = self.show("a.T", "a.b")
        self.assertEqual(code, 0)
        self.assertEqual(list(filter(None, lines)), ["pub type T = U32", "//! B", "pub target rt fn exp(x: F32) -> F32"])
        code, errors = self.show("a.b.expp")
        self.assertEqual(code, 1)
        self.assertIn("a.b.exp", errors[0])

    def test_inline(self):
        self.repo.write("std/a.onsa", """pub struct S { x: U32, priv y: U32 }
impl S { pub fn get(self) -> U32 { hidden } }
pub trait T { fn f(self) -> Causes { hidden } }
pub target rt fn abs(x: F32) -> F32 else { hidden }
pub blocking effect Fs {}
""")
        self.assertEqual(self.show("a.get"), (0, ["impl S {", "  pub fn get(self) -> U32 { … }", "}"]))
        code, lines = self.show("a")
        self.assertEqual(code, 0)
        self.assertEqual(list(filter(None, lines)), [
            "pub struct S {", "  x: U32,", "}", "impl S {", "  pub fn get(self) -> U32 { … }", "}",
            "pub trait T {", "  fn f(self) -> Causes { … }", "}", "pub target rt fn abs(x: F32) -> F32 else { … }",
            "pub blocking effect Fs {}"])

    def test_unknown(self):
        for text in ("//! A\npub mystery X {}", "impl S {\n  pub mystery X\n}", "//! A\npub fn f() {"):
            with self.subTest(text=text):
                self.repo.write("std/a.onsa", text)
                code, errors = self.show("a")
                self.assertEqual(code, 2)
                self.assertIn("std/a.onsa:2", errors[0])

    def test_help(self):
        for name, c in std_api.COMMANDS.items():
            self.assertTrue(c.purpose and c.when and c.example and "t" in c.roles)
            self.assertLessEqual(set(c.roles), repo.ROLES.keys())
            self.assertIn(f"  例:   {c.example}", self.show("help", "--role", "t", name)[1])


if __name__ == "__main__":
    unittest.main()
