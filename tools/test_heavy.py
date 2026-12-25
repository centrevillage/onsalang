"""Self-tests of tools/heavy.py with a fake cargo."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

CARGO = """#!{python}
import json, os, sys, time
from pathlib import Path

args = sys.argv[1:]
assert args[0] == "test"
if "--no-run" in args:
    assert args == ["test", "--workspace", "--no-run", "--message-format=json-render-diagnostics"]
    Path("built").touch()
    arts = [("a-1", ["lib"], True), ("b-2", ["test"], True), ("c-3", ["bin"], True), ("d-4", ["lib"], False)]
    for exe, kind, test in arts:
        if exe == "b-2" and os.getenv("GONE"):
            continue
        m = "/m2/Cargo.toml" if exe == "c-3" else "/m/Cargo.toml"  # a package with a bin and no lib
        print(json.dumps({{"reason": "compiler-artifact", "executable": "/t/deps/" + exe, "manifest_path": m,
                          "profile": {{"test": test}}, "target": {{"kind": kind, "name": exe[0]}}}}))
    print("not json")
    sys.exit(1 if os.getenv("FAIL") == "build" else 0)
assert Path("built").exists() and "--no-fail-fast" in args
assert args[args.index("--") + 1:][:2] == ["--ignored", "heavy_"]
if args[-1] == "--list":
    assert args[2:6] == ["--workspace", "--color", "never", "--"]
    if os.getenv("NONE"):
        sys.exit(0)
    print("     Running unittests src/lib.rs (target/debug/deps/a-1)\\nx::heavy_a: test")
    print("     Running tests/b.rs (target/debug/deps/b-2)\\ny::heavy_b: test\\ny::heavy_c: test")
    print("     Running unittests src/main.rs (target/debug/deps/c-3)\\nw::heavy_w: test\\n   Doc-tests a")
    print("z::heavy_d: test\\n" * int(os.getenv("MORE", "0")), end="")
    sys.exit(101 if os.getenv("LISTFAIL") else 0)
assert args[2] == "--manifest-path"
name = {{("/m/Cargo.toml", "--lib"): "a", ("/m/Cargo.toml", "--test"): "b", ("/m2/Cargo.toml", "--bin"): "c"}}.get(tuple(args[3:5]))
if name is None:
    sys.exit(101)
print("run " + name, flush=True)
Path(name).touch()
for _ in range(200):
    if all(Path(p).exists() for p in ("a", "b")) or os.getenv("GONE"):
        break
    time.sleep(.01)
else:
    sys.exit(2)
print(name + " end", file=sys.stderr)
ran = 0 if os.getenv("EMPTY") == name else {{"a": 1, "b": 2, "c": 1}}[name]
print("test result: ok.", ran, "passed; 0 failed;")
sys.exit(101 if os.getenv("FAIL") == name else 0)
"""


class Heavy(unittest.TestCase):
    def run_heavy(self, **env):
        with tempfile.TemporaryDirectory() as d:
            cargo = Path(d) / "cargo"
            cargo.write_text(CARGO.format(python=sys.executable))
            cargo.chmod(0o755)
            return subprocess.run([sys.executable, "-B", Path(__file__).resolve().with_name("heavy.py")],
                                  cwd=d, env={**os.environ, "PATH": d, **env}, text=True, capture_output=True)

    def test_side_by_side_the_most_tests_first(self):
        r = self.run_heavy()
        self.assertEqual(r.returncode, 0, r)
        self.assertIn("heavy: 4 tests ran, 4 are listed, in 3 binaries", r.stdout)
        self.assertLess(r.stdout.index("b end"), r.stdout.index("run a"))

    def test_failed_or_empty(self):
        for name in ("a", "b"):
            for key in ("EMPTY", "FAIL"):
                r = self.run_heavy(**{key: name})
                self.assertNotEqual(r.returncode, 0, r)
                self.assertIn("a end", r.stdout)
                self.assertIn("b end", r.stdout)
        r = self.run_heavy(MORE="1")  # a doctest: listed, never run
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("4 tests ran, 5 are listed", r.stdout)
        r = self.run_heavy(GONE="1")  # a binary of the list that the build does not name
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("2 tests ran, 4 are listed, in 2 binaries", r.stdout)
        r = self.run_heavy(NONE="1")  # nothing listed: nothing ran is a failure
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("FAIL heavy: no test binary", r.stdout)
        r = self.run_heavy(LISTFAIL="1")  # the list fails: its output and the cause
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("y::heavy_c: test", r.stdout)
        self.assertIn("FAIL heavy: the list of the tests failed (exit 101)", r.stdout)
        r = self.run_heavy(FAIL="build")
        self.assertNotEqual(r.returncode, 0)
        self.assertNotIn("run ", r.stdout)


if __name__ == "__main__":
    unittest.main()
