"""Self-tests of tools/notices.py (S-1508). Run alone with python3 -B tools/test_notices.py."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import notices  # noqa: E402
from selftest_support import quiet_out  # noqa: E402


class Notices(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "ws"
        self.output = self.root / "THIRD-PARTY-NOTICES.txt"
        self.write("Cargo.toml", '[workspace]\nresolver="2"\nmembers=["onsa_cli","onsa_web"]\n')
        self.write("LICENSE", "Onsa only")
        self.write("std/math/NOTICE", "math notice")
        self.write("runtime/third_party/clap/LICENSE", "CLAP license")
        self.write("tools/rust-library.txt", "Rust license")
        for name in ("shared", "win", "wasm", "test_only", "mac", "wrong_target"):
            self.package("../" + name, "[lib]\nproc-macro=true\n" if name == "mac" else "")
        self.write("../shared/LICENSE-MIT", "Shared ©\r\n  unchanged  \r\n")
        self.write("../shared/LICENSE-APACHE", "other choice")
        self.write("../win/license-mit", "Windows only")
        self.write("../wasm/LICENSE", "Web only")
        self.package("onsa_cli", """
[dependencies]
shared = { path = "../../shared" }
mac = { path = "../../mac" }
[target.'cfg(windows)'.dependencies]
win = { path = "../../win" }
[dev-dependencies]
test_only = { path = "../../test_only" }
""")
        self.package("onsa_web", """
[dependencies]
shared = { path = "../../shared" }
[target.wasm32-unknown-unknown.dependencies]
wasm = { path = "../../wasm" }
[target.'cfg(windows)'.dependencies]
wrong_target = { path = "../../wrong_target" }
""")
        subprocess.run(["cargo", "generate-lockfile", "--offline", "-q"], cwd=self.root, check=True)

    def write(self, rel, text):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode())

    def package(self, rel, deps):
        name = Path(rel).name
        self.write(rel + "/Cargo.toml", f'[package]\nname="{name}"\nversion="1.2.3"\nedition="2021"\n'
                   f'repository="https://example.org/{name}"\nlicense="MIT"\n{deps}')
        self.write(rel + "/src/lib.rs", "")

    def test_union_and_verbatim_text(self):
        self.assertEqual(notices.main([], self.root), 0)
        data = self.output.read_bytes()
        self.assertIn("Shared ©\r\n  unchanged  \r\n".encode(), data)
        for text in (b"Windows only", b"Web only", b"math notice", b"CLAP license", b"Rust license"):
            self.assertEqual(data.count(text), 1)
        self.assertEqual(data.count(b"https://example.org/"), 3)
        self.assertIn(b"shared 1.2.3 https://example.org/shared", data)
        self.assertIn(b"musl and Arm Optimized Routines std/math/NOTICE\n\nmath notice", data)
        self.assertIn(b"CLAP headers runtime/third_party/clap/LICENSE\n\nCLAP license", data)
        self.assertIn(b"Rust standard library tools/rust-library.txt\n\nRust license", data)
        self.assertLess(data.index(b"Web only"), data.index(b"Windows only"))
        for text in (b"other choice", b"Onsa only", str(self.root.parent).encode()):
            self.assertNotIn(text, data)
        self.assertEqual(notices.main(["--check"], self.root), 0)

    def test_check_reports_difference_without_writing(self):
        self.assertEqual(notices.main([], self.root), 0)
        old = self.output.read_bytes()
        self.write("std/math/NOTICE", "new line")
        code, lines = quiet_out(notices.main, ["--check"], self.root)
        self.assertEqual(code, 1)
        self.assertIn("-math notice", lines)
        self.assertIn("+new line", lines)
        self.assertEqual(self.output.read_bytes(), old)

    def test_missing_mit_text_stops_generation(self):
        (self.root / "../shared/LICENSE-MIT").unlink()
        code, lines = quiet_out(notices.main, [], self.root)
        self.assertEqual(code, 1)
        self.assertIn("shared", " ".join(lines))
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()
