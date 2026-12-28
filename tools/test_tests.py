"""Self-tests of tools/tests.py with a fake cargo."""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from tests import TIMED  # noqa: E402

LIB = next(iter(TIMED))  # a binary with timed tests
CARGO = """#!{python}
import json, os, sys, time
from pathlib import Path

TIMED = json.loads({timed!r})
args = sys.argv[1:]
d = Path(os.environ["D"])
if "--no-run" in args:
    assert args == ["test", "--workspace", "--no-run", "--message-format=json-render-diagnostics"]
    arts = [(k.split()[0], ["lib"], True) for k in TIMED] + [("b", ["test"], True), ("c", ["bin"], True),
                                                         ("d", ["lib"], False)]
    for package, kind, test in arts:
        if not os.getenv("NONE") and os.getenv("GONE") != package:
            print(json.dumps({{"reason": "compiler-artifact", "executable": "/t/" + package,
                              "manifest_path": f"/w/{{package}}/Cargo.toml", "profile": {{"test": test}},
                              "target": {{"kind": kind, "name": package}}}}))
    print("not json")
    sys.exit(1 if os.getenv("FAIL") == "build" else 0)
assert args[:2] == ["test", "--no-fail-fast"]
if args[2:] == ["--workspace", "--doc"]:
    print("test result: ok. 2 passed; 0 failed;")
    sys.exit(101 if os.getenv("FAIL") == "doc" else 0)
if args[2] != "--manifest-path":  # a timed test of a package the build did not name, at the root of the workspace
    print("error: no library targets found")
    sys.exit(101)
name = Path(args[3]).parent.name
after = args[args.index("--") + 1:]
if after and not after[0].startswith("--"):  # a timed test alone, after every other binary
    assert len(after) == 1 and not list(d.glob("*.run")) and len(list(d.glob("*.done"))) == len(TIMED) + 2 - bool(os.getenv("GONE")), after
    print("alone " + after[0], flush=True)
    one = 0 if os.getenv("DROP") == after[0] else 1
    print(f"test result: ok. {{one}} passed; 0 failed;")
    sys.exit(0)
assert after == [a for t in TIMED.get(name + " --lib", ()) for a in ("--skip", t)], after
with open(d / "order", "a") as f:
    f.write(name + "\\n")
(d / (name + ".run")).touch()
time.sleep(.05)
(d / (name + ".run")).unlink()
(d / (name + ".done")).touch()
if os.getenv("EMPTY") != name:
    print("test result: ok.", 2 if name == "b" else 1, "passed; 0 failed;")
sys.exit(101 if os.getenv("FAIL") == name else 0)
"""
# tests.py on a made-up root, so the seconds go there.
RUN = """import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
import tests
vars(tests).update(ROOT=Path(sys.argv[2]), SECONDS=Path(sys.argv[2]) / "s.json", WORKERS=int(sys.argv[3]))
sys.exit(tests.main())
"""


class Tests(unittest.TestCase):
    def run_tests(self, workers=4, seconds=None, **env):
        with tempfile.TemporaryDirectory() as d:
            cargo = Path(d) / "cargo"
            cargo.write_text(CARGO.format(python=sys.executable, timed=json.dumps(TIMED)))
            cargo.chmod(0o755)
            if seconds is not None:
                (Path(d) / "s.json").write_text(json.dumps(seconds))
            r = subprocess.run([sys.executable, "-B", "-c", RUN, str(TOOLS), d, str(workers)], cwd=d, text=True,
                               capture_output=True, env={**os.environ, "PATH": d, "D": d, **env})
            order = (Path(d) / "order").read_text().split() if (Path(d) / "order").exists() else []
            kept = json.loads((Path(d) / "s.json").read_text()) if (Path(d) / "s.json").exists() else {}
            return r, order, kept

    def test_side_by_side_then_the_timed_alone_then_the_doc_tests(self):
        r, _, kept = self.run_tests()
        self.assertEqual(r.returncode, 0, r)
        timed = [t for ts in TIMED.values() for t in ts]
        ran = len(TIMED) + 2 + 1 + len(timed)
        self.assertIn(f"test: {ran} tests ran in {len(TIMED) + 2} binaries, 4 side by side; ok", r.stdout)
        last = max(r.stdout.index("=== " + n) for n in kept)
        for t in timed:
            self.assertLess(last, r.stdout.index("alone " + t))
        self.assertLess(r.stdout.index("alone " + timed[-1]), r.stdout.index("=== doc tests"))
        self.assertEqual(sorted(kept), sorted([*TIMED, "b --test b", "c --bin c"]))

    def test_the_longest_last_time_first_and_a_new_one_before_them(self):
        _, order, _ = self.run_tests(workers=1, seconds={k: 5.0 for k in TIMED} | {"b --test b": 1.0, "c --bin c": 9.0})
        self.assertEqual(order[0], "c")
        self.assertEqual(order[-1], "b")
        _, order, _ = self.run_tests(workers=1, seconds={k: 5.0 for k in [*TIMED][1:]} | {"b --test b": 1.0, "c --bin c": 9.0})
        self.assertEqual(order[:2], [LIB.split()[0], "c"])

    def test_a_failure_leaves_no_binary_out(self):
        every = sorted([k.split()[0] for k in TIMED] + ["b", "c"])
        for env, said in (({"FAIL": "b"}, "b --test b"), ({"EMPTY": "c"}, "c --bin c"), ({"FAIL": "doc"}, "doc tests"),
                          ({"DROP": TIMED[LIB][0]}, f"{LIB} {TIMED[LIB][0]} ([0] ran)")):
            r, order, _ = self.run_tests(**env)
            self.assertEqual(r.returncode, 1, (env, r))
            self.assertIn(f"FAIL: {said}", r.stdout)
            self.assertEqual(sorted(order), every, env)
        r, order, _ = self.run_tests(GONE=LIB.split()[0])  # a package of TIMED the build does not name
        self.assertEqual(r.returncode, 1)
        self.assertIn(f"{LIB} {TIMED[LIB][0]} ([] ran)", r.stdout.splitlines()[-1])
        r, order, _ = self.run_tests(FAIL="build")
        self.assertEqual((r.returncode, order), (1, []))
        r, order, _ = self.run_tests(NONE="1")
        self.assertEqual((r.returncode, order), (1, []))
        self.assertIn("FAIL test: the build named no test binary", r.stdout)


if __name__ == "__main__":
    unittest.main()
