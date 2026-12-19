"""Self-tests of tools/heavy.py with a fake cargo."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

CARGO = """#!{python}
import os, sys, time
from pathlib import Path

args = sys.argv[1:]
assert args[0] == "test"
if "--no-run" in args:
    assert args == ["test", "--workspace", "--no-run"]
    Path("built").touch()
    sys.exit(1 if os.getenv("FAIL") == "build" else 0)
assert Path("built").exists() and "--no-fail-fast" in args
assert args[args.index("--") + 1:][:2] == ["--ignored", "heavy_"]
if args[-1] == "--list":
    print("x::heavy_a: test\\ny::twin_b::heavy_b: test\\nc::heavy_c: test\\n" + "z::heavy_d: test\\n" * int(os.getenv("MORE", "0")))
    sys.exit(0)
if "--test" in args:
    assert args[args.index("--test") + 1] == "flow_ref"
    name = "flow"
elif args[2:4] == ["-p", "onsa_cli"]:
    name = "cli"
else:
    assert args[2:5] == ["--workspace", "--exclude", "onsa_cli"] and args[-2:] == ["--skip", "twin_"]
    name = "rest"
print(name, flush=True)
Path(name).touch()
for _ in range(200):
    if all(Path(p).exists() for p in ("flow", "cli", "rest")):
        break
    time.sleep(.01)
else:
    sys.exit(2)
print(name + " end", file=sys.stderr)
ran = 0 if os.getenv("EMPTY") == name else 1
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

    def test_together_and_printed_in_order(self):
        r = self.run_heavy()
        self.assertEqual(r.returncode, 0, r)
        self.assertIn("3 tests ran, 3 are listed", r.stdout)
        self.assertLess(r.stdout.index("flow end"), r.stdout.index("cli"))
        self.assertLess(r.stdout.index("cli end"), r.stdout.index("rest"))

    def test_failed_or_empty(self):
        for name in ("flow", "cli", "rest"):
            for key in ("EMPTY", "FAIL"):
                r = self.run_heavy(**{key: name})
                self.assertNotEqual(r.returncode, 0, r)
                self.assertIn("flow end", r.stdout)
                self.assertIn("rest end", r.stdout)
        r = self.run_heavy(MORE="1")  # one that neither part runs
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("3 tests ran, 4 are listed", r.stdout)
        r = self.run_heavy(FAIL="build")
        self.assertNotEqual(r.returncode, 0)
        self.assertNotIn("flow", r.stdout)


if __name__ == "__main__":
    unittest.main()
