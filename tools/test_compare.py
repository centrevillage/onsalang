#!/usr/bin/env python3
"""Self-tests of tools/compare.py (tools/selftest.py runs every self-test).

Alone: python3 -B tools/test_compare.py
"""
import argparse
import ast
import io
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import compare  # noqa: E402
import fuzz  # noqa: E402
import repo  # noqa: E402
from selftest_support import git_in, quiet_out  # noqa: E402


# A made-up `onsa` of `Compare`: what its spec says for the whole command (`check tests/a.onsa`), else for the case,
# else for "*"; it logs its name to `log` and its name and command to `calls`.
FAKE_DIAGS = """#!{exe}
import json, os, signal, sys
here, name = os.path.split(sys.argv[0])
with open(os.path.join(here, "log"), "a") as f:
    f.write(name + "\\n")
with open(os.path.join(here, "calls"), "a") as f:
    f.write(" ".join([name, *sys.argv[1:]]) + "\\n")
spec = json.load(open(os.path.join(here, "spec.json"))).get(name, {{}})
if "cwd" in spec and not os.path.samefile(".", spec["cwd"]):
    sys.exit("wrong working directory")
code, out, *more = spec.get(" ".join(sys.argv[1:]), spec.get(sys.argv[-1], spec.get("*", [0, {{"diagnostics": []}}])))
if code == "kill":
    os.kill(os.getpid(), signal.SIGKILL)
out = out if isinstance(out, str) or out is None else json.dumps(out)
if sys.argv[1:-1] == ["fmt"]:  # `fmt <file>` writes the file (None removes it), then prints more[0], leaves more[1]
    if out is None:
        os.remove(sys.argv[-1])
    else:
        open(sys.argv[-1], "w").write(out)
    sys.stdout.write(more[0] if more else "")
    if more[1:]:
        open(more[1], "w").close()
else:
    sys.stdout.write(out)
sys.exit(code)
"""


# A made-up `onsa` of `Compare.test_probe`: E0302 on each file of the package with `bad` (the one named `new`: with
# `new` too), as JSON with `--json`, else as text (`new` adds to the message); `kill` in main.onsa kills it.
FAKE_PROBE = """#!{exe}
import json, os, signal, sys
d, new = sys.argv[-1], os.path.basename(sys.argv[0]) == "new"
files = sorted(os.path.relpath(os.path.join(r, f), d) for r, _, fs in os.walk(d) for f in fs)
text = {{f: open(os.path.join(d, f)).read() for f in files}}
if "kill" in text.get("main.onsa", ""):
    os.kill(os.getpid(), signal.SIGKILL)
bad = [f for f in files if "bad" in text[f] or (new and "new" in text[f])]
if "--json" in sys.argv:
    print(json.dumps({{"diagnostics": [{{"code": "E0302", "span": {{"file": f, "line": 1, "col": 2}}}} for f in bad]}}))
else:
    print("\\n".join(f"{{d}}/{{f}}:1:2: error[E0302]: m" + " (new)" * new for f in bad) or " ".join(sys.argv[1:-1]))
sys.exit(1 if bad else 0)
"""

# A made-up `onsa build --target T --out O PKG` of `Compare.test_c`: [exit code, the C] of `build.json[its name][T]`
# (else [0, "int a;"]); on 0 it writes the C, an archive of other bytes each time and the out directory, and says so.
FAKE_BUILD = """#!{exe}
import json, os, sys
here, name = os.path.split(sys.argv[0])
target, out, pkg = sys.argv[3], sys.argv[5], sys.argv[6]
code, c = json.load(open(os.path.join(here, "build.json")))[name].get(target, [0, "int a;\\n"])
if code == 0:
    os.makedirs(out)
    open(os.path.join(out, "m.c"), "w").write(c)
    open(os.path.join(out, "m.a"), "wb").write(os.urandom(8))
    open(os.path.join(out, "onsa_build.json"), "w").write(json.dumps({{"out_dir": out, "cflags": ["-std=c11", "-O2"]}}))
print(f"built {{target}} in {{out}} from {{pkg}}" if code == 0 else "m.onsa:1:2: error[E0200]: m")
sys.exit(code)
"""

# A made-up `onsa_cases --phases --lower --rounds N PATH…` of `Compare.test_phases` (`phases_fakes`).
FAKE_PHASES = """#!{exe}
import json, os, sys
here, name = os.path.split(sys.argv[0])
with open(os.path.join(here, "calls"), "a") as f:
    f.write(" ".join([name, *sys.argv[1:]]) + "\\n")
spec, paths = json.load(open(os.path.join(here, "phases.json")))[name], sys.argv[5:]
if set(paths) & set(spec.get("fall", [])):
    sys.stderr.write("boom\\n")
    sys.exit(3)
for p in paths:
    outcome, us = spec.get(p, spec["*"]) if os.path.exists(p) else ["error", {{}}]
    print(json.dumps({{"outcome": outcome, "path": p, "phases_us": us, "total_us": sum(us.values())}}))
"""

# A made-up `clang … -c C -o O` of `Compare.test_c_frames`: it logs its arguments to `cc.log` and writes `O` and the
# `.su` beside it, a line for each line `fn <name> <bytes>` of the C, the bytes doubled at -O0; it fails on a line `bad`.
FAKE_CC = """#!{exe}
import os, sys
here = os.path.dirname(sys.argv[0])
open(os.path.join(here, "cc.log"), "a").write(" ".join(sys.argv[1:]) + "\\n")
c, o = sys.argv[sys.argv.index("-c") + 1], sys.argv[sys.argv.index("-o") + 1]
lines = open(c).read().split("\\n")
if "bad" in lines:
    sys.exit(print(f"{{c}}:1:1: error: bad", file=sys.stderr) or 1)
k = 2 if "-O0" in sys.argv else 1
fns = [x.split() for x in lines if x.startswith("fn ")]
open(o, "w").write("")
open(o[:-2] + ".su", "w").write("".join(f"{{c}}:1:1:{{n}}\\t{{int(b) * k}}\\tstatic\\n" for _, n, b in fns))
"""

CASES = """
=== a
pub fn f() {}
=== b

--- main.onsa
bad
--- sub/x.onsa
new
=== c
--- onsa.toml
[package]
name = "own"
=== d
bad
=== k
kill
"""


class Compare(unittest.TestCase):
    """tools/compare.py diags / speed / probe (X-9 U15, W4-03): the differences of the diagnostics, the cases of the
    fuzz's seeds, the order of the binaries turned round every other round, the cases of a file, and the help."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        for rel in ("a", "b", "c", "d", "fuzz/z", "p/x", "p/sub/y"):
            (self.root / "tests" / f"{rel}.onsa").parent.mkdir(parents=True, exist_ok=True)
            (self.root / "tests" / f"{rel}.onsa").write_text("pub fn f() {}\n")
        (self.root / "tests/p/onsa.toml").write_text("[package]\n")
        self.bin = self.root / "bin"
        self.bin.mkdir()

    def fakes(self, spec, *names):
        """Made-up `onsa`s in bin/: each prints what `spec[its name][the case]` says ([exit code or "kill", stdout]),
        or `spec[its name]["*"]`, or no diagnostics, and logs its name."""
        (self.bin / "spec.json").write_text(json.dumps(spec))
        for n in names:
            (self.bin / n).write_text(FAKE_DIAGS.format(exe=sys.executable))
            (self.bin / n).chmod(0o755)
        return [str(self.bin / n) for n in names]

    def diags(self, spec):
        before, after = self.fakes(spec, "before", "after")
        return quiet_out(compare.main, ["diags", before, after, "--root", str(self.root), "--jobs", "2"])

    def test_cases(self):
        # The fuzz's seeds (tests/fuzz goes), a package's files as its directory.
        self.assertEqual(compare.cases(self.root),
                         ["tests/a.onsa", "tests/b.onsa", "tests/c.onsa", "tests/d.onsa", "tests/p"])
        with mock.patch.object(fuzz, "seeds", return_value=[("tests/q.onsa", "")]) as seeds:
            self.assertEqual(compare.cases(self.root), ["tests/q.onsa"])
        seeds.assert_called_once_with(self.root)

    def test_diags(self):
        span = {"file": "f", "line": 1, "col": 2, "end_line": 1, "end_col": 3}

        def out(message="m", edits="x", notes=({"message": "opened here", "span": span},)):
            fix = {"title": "t", "edits": [{"span": span, "replace": edits}]}
            d = {"code": "E0001", "message": message, "span": span, "fixes": [fix], "notes": list(notes)}
            return [1, {"diagnostics": [d]}]

        same = {f"tests/{c}": out() for c in ("a.onsa", "b.onsa", "c.onsa", "d.onsa", "p")}
        self.assertEqual(self.diags({"before": same, "after": same}),
                         (0, ["5 cases, 0 differ, 0 fell in one binary only, 0 fell in both"]))
        after = {**same, "tests/b.onsa": out(message="n"), "tests/c.onsa": out(edits="y"), "tests/d.onsa": ["kill", ""],
                 "tests/p": out(notes=[{"message": "opened here"}])}  # the note's place only
        self.assertEqual(self.diags({"before": same, "after": after}), (1, [
            "tests/b.onsa", "  ~ E0001 f:1:2-1:3: message 'm' -> 'n'",
            "tests/c.onsa", "  ~ E0001 f:1:2-1:3: fix edits",
            "tests/d.onsa", "  before: 1 diagnostic(s)", "  after:  signal 9",
            "tests/p", "  ~ E0001 f:1:2-1:3: notes", "    - opened here f:1:2", "    + opened here (no place)",
            "5 cases, 4 differ, 1 fell in one binary only, 0 fell in both"]))  # fmt: skip
        # A fall on both sides is listed; when every case fell, nothing was compared, which is no pass.
        broken = {"*": [2, "no manifest"]}
        code, lines = self.diags({"before": broken, "after": broken})
        self.assertEqual((code, lines[:3], lines[-1]), (1, [
            "tests/a.onsa", "  before: not JSON (exit 2): no manifest", "  after:  not JSON (exit 2): no manifest"],
            "5 cases, 0 differ, 0 fell in one binary only, 5 fell in both"))  # fmt: skip

    def test_diags_inputs_classes(self):
        # The two extra copies of a diagnostic form one class despite different common diagnostics.
        p = self.root / "tests/p"
        x, y, z = map(str, (p / "x.onsa", p / "sub/y.onsa", self.root / "tests/a.onsa"))
        extra = {"code": "E0001", "message": "more"}

        def out(msg, n):
            return [1, {"diagnostics": [{"message": msg}] + [extra] * n}]

        bins = self.fakes({"b": {x: out("x", 0), y: out("y", 1), z: out("z", 0)},
                           "a": {x: out("x", 2), y: out("y", 3), z: [101, "boom"]}}, "b", "a")
        args = ["diags", *bins, "--jobs", "2", "--inputs", str(p), z]
        code, lines = quiet_out(compare.main, [*args, "--classes"])
        self.assertEqual((code, lines[:3]), (1, [z, "  before: 1 diagnostic(s)", "  after:  exit 101: boom"]))
        self.assertEqual(lines[4], f"class 1: 2 input(s), the first {y}")
        self.assertTrue(lines[5].startswith("  + ") and "E0001" in lines[5])
        self.assertEqual(lines[6:], [lines[5], "3 cases, 3 differ, 1 fell in one binary only, 0 fell in both"])
        self.assertEqual(quiet_out(compare.main, args)[1][0::3], [y, x, z, lines[-1]])

    def test_diags_class_places(self):
        paths = [str(self.root / "tests" / f"{n}.onsa") for n in "abc"]
        before = {"cwd": os.getcwd()}
        for path in paths:
            span = {"file": path, "line": 3, "col": 12, "end_line": 3, "end_col": 17}
            before[f"check --json {path}"] = [1, {"diagnostics": [{"code": "E0200", "span": span, "message": "m"}]}]
        bins = self.fakes({"b": before}, "b", "a")
        args = ["diags", *bins, "--root", str(self.root), "--jobs", "2", "--inputs", *paths]
        code, lines = quiet_out(compare.main, [*args, "--classes"])
        self.assertEqual((code, lines[1:]), (1, [
            f"class 1: 3 input(s), the first {paths[0]}; exit 1 -> 0",
            '  - ["E0200", "3:12-3:17", "m", [], "[]", "[]"]',
            "3 cases, 3 differ, 0 fell in one binary only, 0 fell in both"]))
        self.assertEqual(quiet_out(compare.main, args)[1][1], f"  - E0200 {paths[0]}:3:12-3:17 m")

    def test_diags_exit_only(self):
        self.assertEqual(self.diags({"after": {"*": [1, {"diagnostics": []}]}}),
                         (0, ["5 cases, 0 differ, 0 fell in one binary only, 0 fell in both"]))

    def test_test_results(self):
        # §18.1: the value, panic message, span, exit code and status each change on their own.
        span = {"file": "f", "line": 1, "col": 2, "end_line": 1, "end_col": 3}
        ok = {"module": "m", "name": "t", "status": "ok"}

        def out(kind="assert", **changes):
            f = {"kind": kind, "message": "m", "span": span, "calls": []}
            if kind == "assert":
                f.update(left="1", right="2")
            return [1, {"tests": [ok, dict(ok, name="u", status="failed", failure=f | changes)]}]

        (self.root / "examples").mkdir()
        (self.root / "examples/e.onsa").write_text("")
        same = {"cwd": str(self.root), "*": out(), "tests/b.onsa": out("panic"), "tests/d.onsa": [1, {"tests": []}],
                "examples/e.onsa": [0, {"tests": []}]}
        after = {**same, "tests/a.onsa": out(left="3"), "tests/b.onsa": out("panic", message="other"),
                 "tests/c.onsa": out(span=dict(span, col=1)), "tests/d.onsa": [0, {"tests": []}],
                 "tests/p": [1, {"tests": [ok, dict(ok, name="u")]}],
                 "examples/e.onsa": [0, {"tests": [], "diagnostics": [{"message": "ignored"}]}]}
        bins = self.fakes({"b": same, "a": after}, "b", "a")
        code, lines = quiet_out(compare.main, ["test", *bins, "--jobs", "2", "--root", str(self.root)])
        self.assertEqual((code, lines[-1]), (1, "6 cases, 5 differ, 0 fell in one binary only, 0 fell in both"))
        self.assertEqual([x for x in lines if x.startswith("tests/")], compare.cases(self.root))
        i = lines.index("tests/d.onsa")
        self.assertEqual(lines[i + 1:i + 3], ["  before: exit 1", "  after:  exit 0"])
        self.assertIn("b test --json tests/p", (self.bin / "calls").read_text().splitlines())

    def test_test_fields(self):
        span = {"file": "f", "line": 1, "col": 2, "end_line": 1, "end_col": 3}

        def out(module="m", kind="assert", span=span, **values):
            failure = dict(kind=kind, message="m", span=span, calls=[], **values)
            return [1, {"tests": [dict(module=module, name="t", status="failed", failure=failure)]}]

        before = {"*": out(), "tests/a.onsa": out(left="1", right="2")}
        after = {"tests/a.onsa": out(left="1", right="3"), "tests/b.onsa": out(span=dict(span, end_col=4)),
                 "tests/c.onsa": out(span=dict(span, file="g")), "tests/d.onsa": out(kind="panic"),
                 "tests/p": out(module="n")}
        bins = self.fakes({"b": before, "a": after}, "b", "a")
        code, lines = quiet_out(compare.main, ["test", *bins, "--root", str(self.root), "--jobs", "2"])
        self.assertEqual((code, lines[-1]), (1, "5 cases, 5 differ, 0 fell in one binary only, 0 fell in both"))

    def test_test_empty(self):
        # §18.2: exit 2 can have no stdout. Empty arrays count as results, an empty directory has no inputs.
        path = str(self.root / "tests/a.onsa")
        bad = [2, {"tests": [], "diagnostics": [{"code": "E1100"}]}]
        b, a, manifest = self.fakes({"b": {"*": [0, {"tests": []}]}, "a": {"*": [2, ""]},
                                     "manifest": {"*": bad}}, "b", "a", "manifest")
        run = lambda *xs: quiet_out(compare.main, ["test", *xs, "--jobs", "2", "--inputs", path])  # noqa: E731
        self.assertEqual(run(b, b), (0, ["1 cases, 0 differ, 0 fell in one binary only, 0 fell in both"]))
        self.assertEqual(run(b, a), (1, [path, "  before: exit 0", "  after:  exit 2",
                                        "1 cases, 1 differ, 0 fell in one binary only, 0 fell in both"]))
        self.assertEqual(run(a, a)[0], 1)
        self.assertEqual(run(manifest, manifest)[0], 0)
        for cmd in ("test", "diags"):
            self.assertEqual(quiet_out(compare.main, [cmd, b, a, "--inputs", str(self.bin)]),
                             (1, [f"{cmd}: no .onsa in {self.bin}"]))

    def test_test_classes_and_falls(self):
        # One run per binary and input even with three binaries. A fall never goes into a class.
        p = self.root / "tests/p"
        z = str(self.root / "tests/d.onsa")
        one = {"module": "m", "name": "t", "status": "ok"}
        empty = [0, {"tests": []}]
        bins = self.fakes({"b": {"*": empty}, "a": {"*": empty},
                           "c": {"*": [0, {"tests": [one]}], z: [101, "boom"]}}, "b", "a", "c")
        args = ["test", *bins, "--inputs", str(p), z, "--classes", "--jobs", "2"]
        code, lines = quiet_out(compare.main, args)
        self.assertEqual((code, lines[-1]), (1, "3 cases, 3 differ, 1 fell in one binary only, 0 fell in both"))
        self.assertIn("3 cases, 0 differ, 0 fell in one binary only, 0 fell in both", lines)
        self.assertIn("1:b -> 3:c", lines)
        self.assertIn("  after:  exit 101: boom", lines)
        self.assertIn(f"class 1: 2 input(s), the first {p / 'sub/y.onsa'}", lines)
        self.assertEqual(len((self.bin / "calls").read_text().splitlines()), 9)
        b, a, c = bins
        self.assertEqual(quiet_out(compare.main, ["test", b, c, a, "--inputs", str(p / "x.onsa")])[0], 1)
        broken = self.fakes({"x": {"*": [0, {}]}, "y": {"*": [0, {}]}}, "x", "y")
        self.assertEqual(quiet_out(compare.main, ["test", *broken, "--inputs", z])[0], 1)
        with mock.patch.object(compare, "TIMEOUT", 0):
            code, lines = quiet_out(compare.main, ["test", *bins[:2], "--inputs", z])
            self.assertEqual((code, lines[:2]), (1, [z, "  before: timeout (0 s)"]))
        with mock.patch.object(sys, "stderr", io.StringIO()), self.assertRaises(SystemExit) as e:
            compare.main(["test", bins[0]])
        self.assertEqual(e.exception.code, 2)

    def test_diags_notes(self):
        # W6-04 U17: below a pair whose notes differ, the notes of one side only (message and place, as `diagnostic`
        # compares them), counted as a multiset: (a) one added, (b) one removed, (c) one of two the same removed,
        # (d) the message and the notes differ.
        span, at2 = {"file": "f", "line": 1, "col": 2, "end_line": 1, "end_col": 3}, {"file": "f", "line": 2, "col": 1}
        n1, n2 = {"message": "opened here", "span": span}, {"message": "used after here", "span": at2}

        def out(*notes, message="m"):
            return [1, {"diagnostics": [{"code": "E0001", "message": message, "span": span, "notes": list(notes)}]}]

        before = {"tests/a.onsa": out(n1), "tests/b.onsa": out(n1), "tests/c.onsa": out(n1, n1), "tests/d.onsa": out(n1),
                  "tests/p": out(n1)}  # fmt: skip
        after = {**before, "tests/a.onsa": out(n1, n2), "tests/b.onsa": out(), "tests/c.onsa": out(n1),
                 "tests/d.onsa": out(n2, message="n")}  # fmt: skip
        self.assertEqual(self.diags({"before": before, "after": after}), (1, [
            "tests/a.onsa", "  ~ E0001 f:1:2-1:3: notes", "    + used after here f:2:1",
            "tests/b.onsa", "  ~ E0001 f:1:2-1:3: notes", "    - opened here f:1:2",
            "tests/c.onsa", "  ~ E0001 f:1:2-1:3: notes", "    - opened here f:1:2",
            "tests/d.onsa", "  ~ E0001 f:1:2-1:3: message 'm' -> 'n'; notes", "    - opened here f:1:2",
            "    + used after here f:2:1",
            "5 cases, 4 differ, 0 fell in one binary only, 0 fell in both"]))  # fmt: skip

    def test_fixes(self):
        # W6-04 U17: `--fix-contract` of each binary on each input, a process an input (a directory: its .onsa
        # files); the inputs sorted by the candidates and the contract before and after, those broken after, those
        # with fewer candidates whose candidates before held, and the falls.
        grid = self.root / "grid"
        (grid / "sub").mkdir(parents=True)
        for n in ("a", "b", "c", "d", "e", "sub/f"):
            (grid / f"{n}.onsa").write_text("")
        (grid / "note.txt").write_text("")
        path = lambda n: str(grid / f"{n}.onsa")  # noqa: E731

        def fc(n, k, *problems):  # what `--fix-contract <n>` prints: a line a problem, then the counts
            lines = [f"{path(n)}:1:2 E0020 fix1 `t`: {p}" for p in problems]
            last = f"fix-contract: 1 file(s), {k} candidate(s), {len(problems)} problem(s)"
            return [0 if k and not problems else 1, "\n".join([*lines, last]) + "\n"]

        none = {"*": [1, "fix-contract: 1 file(s), 0 candidate(s), 0 problem(s)\n"]}
        before, after = self.fakes({
            "before": {**none, path("a"): fc("a", 1, "x"), path("b"): fc("b", 1), path("c"): fc("c", 1),
                       path("d"): fc("d", 1, "y"), path("e"): fc("e", 2)},
            "after": {**none, path("a"): fc("a", 1), path("b"): fc("b", 1, "z"), path("e"): ["kill", ""]}},
            "before", "after")  # fmt: skip
        run = lambda *xs: quiet_out(compare.main, ["fixes", before, after, *xs, "--jobs", "2"])  # noqa: E731
        self.assertEqual(run(str(grid)), (1, [
            "6 inputs, 1 fell; candidates 4 -> 2, problems 2 -> 1",
            "candidates before -> after, before, after: inputs, the first",
            f"  0 -> 0, held, held: 1  {path('sub/f')}", f"  1 -> 0, broke, held: 1  {path('d')}",
            f"  1 -> 0, held, held: 1  {path('c')}", f"  1 -> 1, broke, held: 1  {path('a')}",
            f"  1 -> 1, held, broke: 1  {path('b')}",
            "broke after: 1", f"{path('b')} (before held, 1 -> 1)", f"  {path('b')}:1:2 E0020 fix1 `t`: z",
            "fewer candidates after, before held (a candidate that held lost?): 1", f"{path('c')} 1 -> 0",
            "fell: 1", path("e"), "  before: 2 candidate(s), 0 problem(s)", "  after:  signal 9"]))  # fmt: skip
        calls = sorted((self.bin / "calls").read_text().splitlines())
        self.assertEqual(calls, sorted(f"{b} --fix-contract {path(n)}" for b in ("before", "after")
                                       for n in ("a", "b", "c", "d", "e", "sub/f")))  # fmt: skip
        # No fall: a difference is no failure. No candidate on either side is no pass; nor is an internal error (a line
        # of the file with no place), an exit 2, or no line of the counts.
        self.assertEqual(run(path("a"), path("b"))[0], 0)
        (self.root / "none").mkdir()
        self.assertEqual(run(str(self.root / "none")), (1, [f"fixes: no .onsa in {self.root / 'none'}"]))
        self.assertEqual(run(path("sub/f")), (1, [
            "1 inputs, 0 fell; candidates 0 -> 0, problems 0 -> 0",
            "candidates before -> after, before, after: inputs, the first", f"  0 -> 0, held, held: 1  {path('sub/f')}",
            "broke after: 0", "fewer candidates after, before held (a candidate that held lost?): 0", "fell: 0",
            f"fixes: no candidate in {path('sub/f')}"]))  # fmt: skip
        before, after = self.fakes({"before": {"*": [1, f"{path('a')}: internal error: boom\nfix-contract: 1 file(s), "
                                                       "0 candidate(s), 1 problem(s)\n"]},
                                    "after": {"*": [2, "usage"]}}, "before", "after")  # fmt: skip
        self.assertEqual(run(path("a"))[1][-3:], [
            f"  before: exit 1: {path('a')}: internal error: boom", "  after:  exit 2: usage",
            f"fixes: no candidate in {path('a')}"])  # fmt: skip

    def test_loops(self):
        # W7-04 U1b: `--fix-loop --json --branches` of each binary on each input with each `--pick`, a process a run;
        # the inputs sorted by the pick and the stops before and after, those that ended well before and not after
        # (with the walks after), and the falls.
        grid = self.root / "grid"
        grid.mkdir()
        for n in ("a", "b", "c"):
            (grid / f"{n}.onsa").write_text("")
        path = lambda n: str(grid / f"{n}.onsa")  # noqa: E731
        step = {"code": "E0811", "line": 2, "col": 3, "candidate": 1, "of": 2, "title": "add `~`", "errors": None}

        def fl(n, *walks, **more):  # what `--fix-loop --json --branches --pick … <n>` prints
            stops = {s: [w["stop"] for w in walks].count(s) for s in {w["stop"] for w in walks}}
            return [0, [{"file": path(n), "stops": stops, "walks": list(walks), "internal": None, **more}]]

        nc, clean = {"stop": "no-candidate", "steps": []}, {"stop": "clean", "steps": [step]}
        cycle = {"stop": "cycle", "how": "undo", "back_to": 1, "steps": [step, step]}
        spec = {"before": {"*": fl("a", nc), f"--fix-loop --json --branches --pick last {path('b')}": fl("b", clean)},
                "after": {"*": fl("a", nc), f"--fix-loop --json --branches --pick last {path('b')}": fl("b", clean, cycle),
                          path("c"): fl("c", nc, internal="boom")}}  # fmt: skip
        before, after = self.fakes(spec, "before", "after")
        run = lambda *xs: quiet_out(compare.main, ["loops", before, after, *xs, "--jobs", "2"])  # noqa: E731
        self.assertEqual(run(str(grid)), (1, [
            "3 inputs, 1 fell; walks by stop, before -> after: clean 1 -> 1, cycle 0 -> 1, no-candidate 3 -> 3",
            "--pick, stops before -> after: inputs, the first", f"  first, no-candidate -> no-candidate: 2  {path('a')}",
            f"  last, clean -> clean+cycle: 1  {path('b')}", f"  last, no-candidate -> no-candidate: 1  {path('a')}",
            "worse after (before all clean or no-candidate): 1", f"{path('b')} (--pick last, clean -> clean+cycle)",
            "  cycle (undo 1) after 2 steps", *["    1. E0811 2:3 candidate 1/2 `add `~`` -> ? errors",
                                                 "    2. E0811 2:3 candidate 1/2 `add `~`` -> ? errors"],
            "fell: 1", path("c"), "  --pick first before: no-candidate", "  --pick first after:  internal: boom",
            "  --pick last before: no-candidate", "  --pick last after:  internal: boom"]))  # fmt: skip
        calls = sorted((self.bin / "calls").read_text().splitlines())
        self.assertEqual(calls, sorted(f"{b} --fix-loop --json --branches --pick {p} {path(n)}" for b in ("before", "after")
                                       for p in ("first", "last") for n in ("a", "b", "c")))  # fmt: skip
        # A difference is no failure; no input is no pass; an exit 2, no report of one file, or a kill is a fall.
        self.assertEqual(run(path("a"), path("b"))[0], 0)
        (self.root / "none").mkdir()
        self.assertEqual(run(str(self.root / "none")), (1, [f"loops: no .onsa in {self.root / 'none'}"]))
        before, after = self.fakes({"before": {"*": [2, "usage"]}, "after": {"*": [0, []], path("b"): ["kill", ""]}},
                                   "before", "after")  # fmt: skip
        empty = "exit 0: no report in the JSON (ValueError: not enough values to unpack (expected 1, got 0))"
        self.assertEqual(run(path("a"), path("b")), (1, [
            "2 inputs, 2 fell; walks by stop, before -> after: none", "--pick, stops before -> after: inputs, the first",
            "worse after (before all clean or no-candidate): 0", "fell: 2",
            *[x for n, last in (("a", empty), ("b", "signal 9")) for x in (path(n), *(
                f"  --pick {p} {s}" for p in ("first", "last") for s in ("before: exit 2: usage", f"after:  {last}")))]]))

    def test_fmt(self):
        # A file at a time (a package's files too), each run in its own directory; the tree is not written. The exit
        # code, the file written (gone is a fall), stdout and the names of the files left are compared.
        before, after = self.fakes({"before": {"*": [0, "x\n"]}, "after": {
            "*": [0, "x\n"], "tests/a.onsa": [0, "x\n", "", "x.tmp"], "tests/b.onsa": [0, "x\ny\n"],
            "tests/c.onsa": [0, "x\n", "hi"], "tests/d.onsa": ["kill", ""], "tests/p/sub/y.onsa": [0, None],
            "tests/p/x.onsa": [1, "x\n"]}}, "before", "after")  # fmt: skip
        run = lambda b, a: quiet_out(compare.main, ["fmt", b, a, "--root", str(self.root), "--jobs", "2"])  # noqa: E731
        self.assertEqual(run(before, before), (0, ["6 cases, 0 differ, 0 fell in one binary only, 0 fell in both"]))
        self.assertEqual(run(before, after), (1, [
            "tests/a.onsa", "  before: exit 0, 2 lines", "  after:  exit 0, 2 lines", "  files: +x.tmp",
            "tests/b.onsa", "  before: exit 0, 2 lines", "  after:  exit 0, 3 lines", "  line 2: '' -> 'y'",
            "tests/c.onsa", "  before: exit 0, 2 lines", "  after:  exit 0, 2 lines", "  stdout line 1: '' -> 'hi'",
            "tests/d.onsa", "  before: exit 0", "  after:  signal 9",
            "tests/p/sub/y.onsa", "  before: exit 0",
            "  after:  exit 0, the file not readable: No such file or directory",
            "tests/p/x.onsa", "  before: exit 0, 2 lines", "  after:  exit 1, 2 lines",
            "6 cases, 6 differ, 2 fell in one binary only, 0 fell in both"]))  # fmt: skip
        self.assertEqual((self.root / "tests/b.onsa").read_text(), "pub fn f() {}\n")
        # No file formatted to exit 0 on both sides is no pass.
        before, after = self.fakes({"before": {"*": [2, "x\n"]}, "after": {"*": [2, "x\n"]}}, "before", "after")
        self.assertEqual(run(before, after), (1, ["6 cases, 0 differ, 0 fell in one binary only, 0 fell in both",
                                                  "fmt: no case ran to exit 0 in both binaries"]))

    def test_core(self):
        # The cases of `diags` but tests/review-phase1 and tests/heavy, then examples (std is not taken); the exit
        # code tells.
        for rel in ("tests/review-phase1/r.onsa", "tests/heavy/h.onsa", "tests/spec/s.onsa", "std/s.onsa", "examples/e/m.onsa",
                    "examples/e/onsa.toml", "examples/f.onsa"):  # fmt: skip
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.root / rel).write_text("")
        want = ["tests/a.onsa", "tests/b.onsa", "tests/c.onsa", "tests/d.onsa", "tests/p", "tests/spec/s.onsa",
                "examples/e", "examples/f.onsa"]  # fmt: skip
        self.assertEqual(compare.core_cases(self.root), want)
        out = {c: [0, "a\nb\n"] for c in want}
        before, after = self.fakes({"before": out, "after": {**out, "examples/f.onsa": [0, "a\nc\n"]}}, "before", "after")
        argv = ["core", before, after, "--root", str(self.root)]
        self.assertEqual(quiet_out(compare.main, argv), (1, [
            "examples/f.onsa", "  before: exit 0, 3 lines", "  after:  exit 0, 3 lines", "  line 2: 'b' -> 'c'",
            "8 cases, 1 differ, 0 fell in one binary only, 0 fell in both"]))  # fmt: skip
        self.assertEqual(quiet_out(compare.main, ["core", before, before, "--root", str(self.root)])[0], 0)
        # The same output, but no input reached exit 0: nothing of the Core was compared, which is no pass.
        before, after = self.fakes({"before": {"*": [1, "error"]}, "after": {"*": [1, "error"]}}, "before", "after")
        self.assertEqual(quiet_out(compare.main, ["core", before, after, "--root", str(self.root)]), (1, [
            "8 cases, 0 differ, 0 fell in one binary only, 0 fell in both",
            "core: no case ran to exit 0 in both binaries"]))  # fmt: skip
        # No input at all names where the inputs come from.
        (self.root / "empty").mkdir()
        self.assertEqual(quiet_out(compare.main, ["core", before, after, "--root", str(self.root / "empty")]), (1, [
            f"core: no case in tests (but tests/review-phase1) and examples of {self.root / 'empty'}"]))

    def test_copies(self):
        packages = ["tasks/usability/flows/W01", "issues/R/R-656/branch", "issues/R/R-656/let_order",
                    "issues/R/R-664", "issues/R/R-667"]
        for rel in packages:
            d = self.root / rel
            d.mkdir(parents=True)
            for f in ("onsa.toml", "a.onsa", "b.onsa"):
                (d / f).write_text("")
        before, after = self.fakes({
            "before": {"*": [0, "x\ny\nx\n"]},
            "after": {"*": [0, "y\nx\nx\n"], "tests/a.onsa": [0, "x\nz\nz\n"],
                      "tests/b.onsa": [1, "diagnostic"], "tests/c.onsa": [101, "boom"]},
        }, "before", "after")
        args = ["copies", before, after, "--jobs", "2"]
        code, lines = quiet_out(compare.main, [*args, "--root", str(self.root)])
        self.assertEqual(code, 1)
        self.assertEqual(lines[:5], ["tests/a.onsa", "  - x", "  - y", "  + z", "  + z"])
        self.assertEqual(lines[-2:], ["10 cases, 3 differ, 1 fell in one binary only, 0 fell in both",
                                      "copies: +2 -2"])
        calls = (self.bin / "calls").read_text().splitlines()
        for rel in packages:
            self.assertIn(f"before dump --copies {rel}", calls)
        self.assertEqual(quiet_out(compare.main, [*args, "--inputs", str(self.root / "tests/a.onsa")]),
                         (0, ["1 cases, 0 differ, 0 fell in one binary only, 0 fell in both", "copies: +0 -0"]))

        package = self.root / packages[0]
        for inputs in ([str(package)], [str(package / f) for f in ("a.onsa", "b.onsa")]):
            self.assertEqual(quiet_out(compare.main, [*args, "--inputs", *inputs]),
                             (0, ["1 cases, 0 differ, 0 fell in one binary only, 0 fell in both", "copies: +0 -0"]))

    def test_core_sub_lines(self):
        """X-27 TU3: `--sub` rewrites the outputs of both binaries before they are compared, in the order given;
        `--lines` compares them as multisets of lines, their blanks around taken off, and shows the lines of one side
        only; together, the lines rewritten. The exit codes are as without them."""
        mark = "a\n  s.1 = x [known 3]\nb\n"
        moved = {"tests/a.onsa": [0, "a\n  s.1 = x [3]\nb\n"], "tests/c.onsa": [0, "b\ns.1 = x [known 3]\n    a\n"]}
        before, after, same, fell = self.fakes({
            "before": {"*": [0, mark], "tests/p": [0, "a\nb\nb\n"]},
            "after": {"*": [0, mark], **moved, "tests/b.onsa": [0, "a\n  s.1 = y [3]\nb\n"],
                      "tests/d.onsa": [0, "a\n  s.2 = x [known 3]\nb\n"], "tests/p": [0, "a\nb\n"]},
            "same": {"*": [0, mark], **moved, "tests/p": [0, "a\nb\nb\n"]},
            "fell": {"*": [0, mark], "tests/p": [0, "a\nb\nb\n"], "tests/a.onsa": ["kill", ""]}},
            "before", "after", "same", "fell")  # fmt: skip
        run = lambda a, *more: quiet_out(compare.main, ["core", before, a, "--root", str(self.root), *more])  # noqa: E731
        sub = ("--sub", r"\[known =[")
        self.assertEqual(run(after, *sub), (1, [
            "tests/b.onsa", "  before: exit 0, 4 lines", "  after:  exit 0, 4 lines",
            "  line 2: '  s.1 = x [3]' -> '  s.1 = y [3]'",
            "tests/c.onsa", "  before: exit 0, 4 lines", "  after:  exit 0, 4 lines", "  line 1: 'a' -> 'b'",
            "tests/d.onsa", "  before: exit 0, 4 lines", "  after:  exit 0, 4 lines",
            "  line 2: '  s.1 = x [3]' -> '  s.2 = x [3]'",
            "tests/p", "  before: exit 0, 4 lines", "  after:  exit 0, 3 lines", "  line 3: 'b' -> ''",
            "5 cases, 4 differ, 0 fell in one binary only, 0 fell in both"]))  # fmt: skip
        exits = ["  before: exit 0", "  after:  exit 0"]
        self.assertEqual(run(after, "--lines"), (1, [
            "tests/a.onsa", *exits, "  - s.1 = x [known 3]", "  + s.1 = x [3]",
            "tests/b.onsa", *exits, "  - s.1 = x [known 3]", "  + s.1 = y [3]",
            "tests/d.onsa", *exits, "  - s.1 = x [known 3]", "  + s.2 = x [known 3]",
            "tests/p", *exits, "  - b",
            "5 cases, 4 differ, 0 fell in one binary only, 0 fell in both"]))  # fmt: skip
        self.assertEqual(run(after, *sub, "--lines"), (1, [
            "tests/b.onsa", *exits, "  - s.1 = x [3]", "  + s.1 = y [3]",
            "tests/d.onsa", *exits, "  - s.1 = x [3]", "  + s.2 = x [3]",
            "tests/p", *exits, "  - b",
            "5 cases, 3 differ, 0 fell in one binary only, 0 fell in both"]))  # fmt: skip
        self.assertEqual(run(same, *sub, "--lines"), (0, ["5 cases, 0 differ, 0 fell in one binary only, 0 fell in both"]))
        self.assertEqual(run(same, "--sub", "known=", "--sub", r"\[ =[", "--lines")[0], 0)  # in the order given
        self.assertEqual(run(same, "--sub", r"\[ =[", "--sub", "known=", "--lines")[0], 1)
        self.assertEqual(run(fell, "--lines"), (1, ["tests/a.onsa", "  before: exit 0", "  after:  signal 9",
                                                    "5 cases, 1 differ, 1 fell in one binary only, 0 fell in both"]))

    def test_substitution(self):
        # X-27 TU3: split at the first `=` with no backslash before it; a `=` of the pattern is written `\=`. A pattern
        # or a replacement that does not read, or no `=`, is a usage error.
        pattern, replacement = compare.substitution(r"a\=(b)=<\1=>")
        self.assertEqual(pattern.sub(replacement, b"a=b ab"), b"<b=> ab")
        before, after = self.fakes({}, "before", "after")
        for bad in ("(=x", r"a=\2", "ab"):
            buf = io.StringIO()
            with self.subTest(bad=bad), mock.patch.object(sys, "stderr", buf), self.assertRaises(SystemExit) as e:
                compare.main(["core", before, after, "--sub", bad])
            self.assertEqual(e.exception.code, 2)
            self.assertIn("--sub", buf.getvalue())

    def test_core_inputs_classes(self):
        """X-31 F1: `--inputs` takes the files and the .onsa below the directories given in place of the inputs of
        `core`; `--classes` puts the inputs that differ in classes by the lines of one side only (after `--sub`, as
        `--lines` counts them) and the exit codes, the falls listed as before."""
        gen = self.root / "gen"
        for rel in ("g/g1.onsa", "g/g2.onsa", "g/g3.onsa", "g/g4.onsa", "g/g5.onsa", "g/no.txt", "g6.onsa"):
            (gen / rel).parent.mkdir(parents=True, exist_ok=True)
            (gen / rel).write_text("")
        g = {n: str(gen / "g" / f"g{n}.onsa") for n in range(1, 6)} | {6: str(gen / "g6.onsa")}
        one = "a\n  let _t1 = x\n  use _t1\n"
        before, after = self.fakes({
            "before": {"*": [0, one], g[2]: [0, "a\n  let _t5 = x\n  use _t5\n"]},
            "after": {"*": [0, one], g[1]: [0, "a\n  alias _t1 = x\n  use _t1\n"],
                      g[2]: [0, "  alias _t9 = x\na\n  use _t9\n"],  # another name, and moved
                      g[3]: [0, "  use _t1\na\n  let _t1 = x\n"], g[5]: [1, "error\n"], g[6]: ["kill", ""]}},
            "before", "after")  # fmt: skip
        run = lambda *more: quiet_out(compare.main, ["core", before, after, "--inputs", str(gen / "g"), g[6], *more])  # noqa: E731
        fell = [g[6], "  before: exit 0", "  after:  signal 9"]
        count = "6 cases, 5 differ, 1 fell in one binary only, 0 fell in both"
        self.assertEqual(run("--classes", "--sub", r"_t\d+=_t"), (1, [
            *fell, "3 classes of the inputs that differ and did not fall, by the lines of one side only",
            f"class 1: 2 input(s), the first {g[1]}", "  - let _t = x", "  + alias _t = x",
            f"class 2: 1 input(s), the first {g[3]}",
            "  (no line of one side only: the order of the lines or the blanks around them differ)",
            f"class 3: 1 input(s), the first {g[5]}; exit 0 -> 1", "  - a", "  - let _t = x", "  - use _t", "  + error",
            count]))  # fmt: skip
        code, lines = run("--classes")  # the names apart without --sub
        self.assertEqual([x for x in lines if x.startswith("class ")], [
            f"class 1: 1 input(s), the first {g[1]}", f"class 2: 1 input(s), the first {g[2]}",
            f"class 3: 1 input(s), the first {g[3]}", f"class 4: 1 input(s), the first {g[5]}; exit 0 -> 1"])
        code, lines = run("--classes", "--lines")  # the order alone is no difference with --lines
        self.assertEqual((code, lines[3], lines[-1]), (1, "3 classes of the inputs that differ and did not fall, by "
                                                          "the lines of one side only", count.replace("5 differ", "4 differ")))
        self.assertNotIn(f"class 3: 1 input(s), the first {g[3]}", lines)
        code, lines = run()  # without --classes, each listed
        self.assertEqual((code, lines[:2], lines[-1]), (1, [g[1], "  before: exit 0, 4 lines"], count))
        calls = (self.bin / "calls").read_text().splitlines()
        self.assertIn(f"before dump --core {g[1]}", calls)
        self.assertFalse(any("no.txt" in x for x in calls))
        with mock.patch.object(sys, "stderr", io.StringIO()), self.assertRaises(SystemExit) as e:
            compare.main(["core", before, after, "--inputs", str(gen / "none")])
        self.assertEqual(e.exception.code, 2)
        (gen / "empty").mkdir()
        self.assertEqual(quiet_out(compare.main, ["core", before, after, "--inputs", str(gen / "empty")]),
                         (1, [f"core: no .onsa in {gen / 'empty'}"]))

    def phases_fakes(self, spec, *names):
        """Made-up `onsa_cases` in bin/ for `phases`: a JSON line for each path after `--phases --lower --rounds N`,
        `spec[its name][the path]` or `["*"]` ([outcome, {phase: us}]), `error` for a path not found from the
        working directory; it exits 3 at once when a path is in `spec[its name]["fall"]`. It logs its arguments."""
        (self.bin / "phases.json").write_text(json.dumps(spec))
        for n in names:
            (self.bin / n).write_text(FAKE_PHASES.format(exe=sys.executable))
            (self.bin / n).chmod(0o755)
        return [str(self.bin / n) for n in names]

    def test_phases(self):
        # X-31 F5, F6: the inputs of `core` from ROOT, CHUNK at a time, the order of the binaries turned round a
        # chunk; the inputs every binary lowered summed per phase, the most of the last binary first
        b1, b2, b3 = self.phases_fakes({
            "b1": {"*": ["Lowered", {"syntax": 1000, "lower": 3000}], "tests/b.onsa": ["LowerDiagnostics", {"lower": 9}],
                   str(self.root / "gen/z.onsa"): ["Diagnostics", {}]},
            "b2": {"*": ["Lowered", {"syntax": 1000, "lower": 2000}], "tests/c.onsa": ["Diagnostics", {"lower": 9}]},
            "b3": {"*": ["Lowered", {"syntax": 1000, "lower": 2000}], "fall": ["tests/c.onsa"]}}, "b1", "b2", "b3")  # fmt: skip
        with mock.patch.object(compare, "ROOT", self.root), mock.patch.object(compare, "CHUNK", 2):
            code, lines = quiet_out(compare.main, ["phases", b1, b2])
            self.assertEqual((code, lines), (0, [
                "5 inputs, 3 lowered by every binary; the least of 1 round(s), the ms of each phase summed over them "
                "and its share",
                "1:b1", "2:b2", "phase       " + "1".rjust(18) + "2".rjust(18),  # the binaries, then a column each
                "lower".ljust(12) + " " * 8 + "9.0  75.0%" + " " * 8 + "6.0  66.7%",  # 10 places of ms, the share
                "syntax".ljust(12) + " " * 8 + "3.0  25.0%" + " " * 8 + "3.0  33.3%",
                "sum".ljust(12) + " " * 7 + "12.0 100.0%" + " " * 8 + "9.0 100.0%"]))  # fmt: skip
            chunks = ["tests/a.onsa tests/b.onsa", "tests/c.onsa tests/d.onsa", "tests/p"]
            self.assertEqual((self.bin / "calls").read_text().splitlines(), [
                f"{n} --phases --lower --rounds 1 {c}" for n, c in (("b1", chunks[0]), ("b2", chunks[0]),
                ("b2", chunks[1]), ("b1", chunks[1]), ("b1", chunks[2]), ("b2", chunks[2]))])  # fmt: skip
            # a run that exits other than 0 is named, its inputs not lowered by it, and fails
            code, lines = quiet_out(compare.main, ["phases", b3, "--rounds", "2"])
            self.assertEqual((code, lines[1]), (1, "5 inputs, 3 lowered by every binary; the least of 2 round(s), "
                                                   "the ms of each phase summed over them and its share"))
            self.assertRegex(lines[0], r"^phases: 1:b3 on the inputs 3 to 4: exit 3: guard: exit 3 peak \d+ MB [\d.]+ s boom$")
            self.assertEqual((self.bin / "calls").read_text().splitlines()[7], "b3 --phases --lower --rounds 2 tests/c.onsa "
                                                                             "tests/d.onsa")  # fmt: skip
        # --inputs from the working directory, --each a line of each binary for each input lowered by both
        gen = self.root / "gen"
        gen.mkdir()
        for n in ("x", "y", "z"):
            (gen / f"{n}.onsa").write_text("")
        code, lines = quiet_out(compare.main, ["phases", b1, b2, "--inputs", str(gen), "--each"])
        each = ["  1: sum 4.000 ms; lower 3.000, syntax 1.000", "  2: sum 3.000 ms; lower 2.000, syntax 1.000"]
        self.assertEqual((code, lines[0], lines[7:]), (0, "3 inputs, 2 lowered by every binary; the least of 1 round(s), "
                         "the ms of each phase summed over them and its share", [str(gen / "x.onsa"), *each,
                                                                                 str(gen / "y.onsa"), *each]))
        # none lowered by every binary (nothing summed is no pass), no input, and --rounds 0
        code, lines = quiet_out(compare.main, ["phases", b1, "--inputs", str(gen / "z.onsa")])
        self.assertEqual((code, lines[0], lines[-1]), (1, "1 inputs, 0 lowered by every binary; the least of 1 round(s), "
                         "the ms of each phase summed over them and its share", "phases: no input lowered by every binary"))
        (self.root / "empty").mkdir()
        self.assertEqual(quiet_out(compare.main, ["phases", b1, "--inputs", str(self.root / "empty")]),
                         (1, [f"phases: no .onsa in {self.root / 'empty'}"]))
        for bad in (["--inputs", str(gen / "none")], ["--rounds", "0"]):  # usage errors
            with self.subTest(bad=bad), mock.patch.object(sys, "stderr", io.StringIO()), \
                    self.assertRaises(SystemExit) as e:  # fmt: skip
                compare.main(["phases", b1, *bad])
            self.assertEqual(e.exception.code, 2)

    def test_graph(self):
        # W7-15 U1: `graph <flow> <file>` of each flow declared at the head of a line of each file of the inputs of
        # `core` (a package's files each; tests/review-phase1 and tests/fuzz are not taken), each name once.
        self.assertEqual(compare.FLOW_DECL.findall("pub flow a(x: F32)\nflow b\npriv flow c\npub(crate) flow d<T>\n"
                                                   "  flow e\npub\nflow f\npub fn flow g\n// flow h\nflows i\n"),
                         ["a", "b", "c", "d", "f"])  # fmt: skip
        for rel, text in (("tests/a.onsa", "pub flow one(x: F32) {}\npriv flow two\npub(crate) flow three\npub flow one\n"),
                          ("tests/p/x.onsa", "flow px\n"), ("tests/p/sub/y.onsa", "pub(super) flow py\n"),
                          ("tests/fuzz/z.onsa", "flow z\n"), ("tests/review-phase1/r.onsa", "flow r\n"),
                          ("examples/e.onsa", "flow e\n")):  # fmt: skip
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.root / rel).write_text(text)
        want = ["tests/a.onsa::one", "tests/a.onsa::two", "tests/a.onsa::three", "tests/p/sub/y.onsa::py",
                "tests/p/x.onsa::px", "examples/e.onsa::e"]  # fmt: skip
        self.assertEqual(list(map(str, compare.graph_units(self.root))), want)
        out = {"*": [0, "digraph {\na\n}\n"]}
        before, after = self.fakes({"before": out, "after": {**out, "graph two tests/a.onsa": [0, "digraph {\nb\n}\n"],
                                                             "graph py tests/p/sub/y.onsa": ["kill", ""]}},
                                   "before", "after")  # fmt: skip
        run = lambda b, a: quiet_out(compare.main, ["graph", b, a, "--root", str(self.root), "--jobs", "2"])  # noqa: E731
        self.assertEqual(run(before, before), (0, ["6 cases, 0 differ, 0 fell in one binary only, 0 fell in both"]))
        calls = (self.bin / "calls").read_text().splitlines()
        self.assertEqual(sorted(x.split(" ", 1)[1] for x in calls),  # the binary given twice: each flow twice
                         sorted([f"graph {u.name} {u.file}" for u in compare.graph_units(self.root)] * 2))
        self.assertEqual(run(before, after), (1, [
            "tests/a.onsa::two", "  before: exit 0, 4 lines", "  after:  exit 0, 4 lines", "  line 2: 'a' -> 'b'",
            "tests/p/sub/y.onsa::py", "  before: exit 0", "  after:  signal 9",
            "6 cases, 2 differ, 1 fell in one binary only, 0 fell in both"]))  # fmt: skip
        # The same output, but no flow reached exit 0: no graph was compared, which is no pass.
        before, after = self.fakes({"before": {"*": [1, "error"]}, "after": {"*": [1, "error"]}}, "before", "after")
        self.assertEqual(run(before, after), (1, ["6 cases, 0 differ, 0 fell in one binary only, 0 fell in both",
                                                  "graph: no case ran to exit 0 in both binaries"]))
        # No flow at all names where the flows come from.
        for rel in ("tests/a.onsa", "tests/p/x.onsa", "tests/p/sub/y.onsa", "examples/e.onsa"):
            (self.root / rel).write_text("pub fn f() {}\n")
        self.assertEqual(run(before, after), (1, [
            f"graph: no case in the flows of tests (but tests/review-phase1) and examples of {self.root}"]))

    def test_cst(self):
        # W5-13 U9b: `dump --cst --tree` of each seed file, tests/review-phase1 too (the syntax only); the exit code and
        # the output tell, and no file to exit 0 in both is no pass.
        (self.root / "tests/review-phase1").mkdir()
        (self.root / "tests/review-phase1/r.onsa").write_text("")
        want = ["tests/a.onsa", "tests/b.onsa", "tests/c.onsa", "tests/d.onsa", "tests/p/sub/y.onsa", "tests/p/x.onsa",
                "tests/review-phase1/r.onsa"]  # fmt: skip
        out = {c: [0, "SourceFile@0..1\n"] for c in want}
        before, after = self.fakes({"before": out, "after": {**out, "tests/p/x.onsa": [0, "SourceFile@0..2\n"]}},
                                   "before", "after")  # fmt: skip
        argv = ["cst", before, after, "--root", str(self.root)]
        self.assertEqual(quiet_out(compare.main, argv), (1, [
            "tests/p/x.onsa", "  before: exit 0, 2 lines", "  after:  exit 0, 2 lines",
            "  line 1: 'SourceFile@0..1' -> 'SourceFile@0..2'",
            "7 cases, 1 differ, 0 fell in one binary only, 0 fell in both"]))  # fmt: skip
        calls = (self.bin / "calls").read_text().splitlines()
        self.assertEqual(sorted(x.split()[-1] for x in calls if x.startswith("before ")), want)
        self.assertTrue(all(x.split()[1:4] == ["dump", "--cst", "--tree"] for x in calls), calls)
        self.assertEqual(quiet_out(compare.main, ["cst", before, before, "--root", str(self.root)])[0], 0)
        before, after = self.fakes({"before": {"*": [1, "x"]}, "after": {"*": [1, "x"]}}, "before", "after")
        self.assertEqual(quiet_out(compare.main, ["cst", before, after, "--root", str(self.root)]), (1, [
            "7 cases, 0 differ, 0 fell in one binary only, 0 fell in both",
            "cst: no case ran to exit 0 in both binaries"]))  # fmt: skip

    def c_root(self):
        """A repository of the inputs of `c` and made-up `onsa`s `before` and `after` (FAKE_BUILD) and list of
        `onsa_cases`: (the list, `run(before, after, *more)` of `compare.py c` on it)."""
        listed = [{"path": "tests/a.onsa", "manifest": '[package]\nname = "a"\n[targets.t1]\n[targets.t2]\n'},
                  {"path": "tests/b.onsa", "manifest": None}, {"path": "tests/c.onsa", "manifest": None},
                  {"path": "tests/d.onsa", "manifest": None}]  # fmt: skip
        (self.bin / "cases.json").write_text(json.dumps(listed))
        fake = (sys.executable, "-c", "import sys; sys.stdout.write(open(sys.argv[1]).read())", str(self.bin / "cases.json"))
        self.enterContext(mock.patch.object(compare, "CASES", fake))
        (self.root / "tests/review-phase1").mkdir()
        for rel in ("tests/a.onsa", "tests/fuzz/z.onsa", "tests/review-phase1/r.onsa"):
            (self.root / rel).write_text("// onsa.toml\n// [package]\n// name = \"a\"\n// [targets.t1]\n// [test]\n"
                                         "// mode = \"check\"\n// [targets.t2]\n\npub fn f() {}\n")  # fmt: skip
        (self.root / "tests/b.onsa").write_text("// onsa.toml\n// [test]\n// mode = \"check\"\n\npub fn f() {}\n")
        (self.root / "tests/p/onsa.toml").write_text("[package]\n[targets.host]\n")
        (self.root / "examples/e").mkdir(parents=True)
        (self.root / "examples/e/onsa.toml").write_text("[package]\n[targets.ex]\n")
        (self.root / "examples/e/m.onsa").write_text("pub fn f() {}\n")
        git_in(self.root, "init", "-q")
        git_in(self.root, "add", "-A")
        git_in(self.root, "commit", "-qm", "head")
        (self.root / "tests/a.onsa").write_text("pub fn f() {}\n")  # not in the HEAD
        for n in ("before", "after"):
            (self.bin / n).write_text(FAKE_BUILD.format(exe=sys.executable))
            (self.bin / n).chmod(0o755)

        def run(before, after, *more):
            return quiet_out(compare.main, ["c", str(self.bin / before), str(self.bin / after), "--root", str(self.root),
                                            *more])  # fmt: skip
        return listed, run

    def test_c(self):
        # Every target of the inputs of `core` as they are in the HEAD (tests/fuzz and tests/review-phase1 left out),
        # a fragment as a package of its own with the manifest `onsa_cases` lists (W5-13 U9b: here a made-up list);
        # the files written, an archive by its name alone, the out directory and the package named, the output and its
        # codes compared. A file the list does not have is an error.
        listed, run = self.c_root()
        with tempfile.TemporaryDirectory() as tmp:
            builds = compare.c_builds(self.root, tmp)
            self.assertEqual(list(map(str, builds)), ["tests/a.onsa [t1]", "tests/a.onsa [t2]", "tests/p [host]",
                                                      "examples/e [ex]"])  # fmt: skip
            self.assertEqual(sorted(p.name for p in builds[0].package.iterdir()), ["a.onsa", "onsa.toml"])
            self.assertEqual((builds[0].package / "onsa.toml").read_text(), '[package]\nname = "a"\n[targets.t1]\n'
                                                                           '[targets.t2]\n')  # fmt: skip
        (self.bin / "build.json").write_text(json.dumps({"before": {}, "after": {"t2": [0, "int b;\n"],
                                                                                 "host": [2, ""]}}))  # fmt: skip
        (self.bin / "cases.json").write_text(json.dumps(listed[:3]))
        self.assertEqual(run("before", "before"), (1, ["c: tests/d.onsa: not a case that `onsa_cases` lists (a file is "
                                                       "built with the manifest of its fragment)"]))  # fmt: skip
        (self.bin / "cases.json").write_text(json.dumps(listed))
        head = f"c: 4 builds of 3 inputs with targets in the HEAD of {self.root}"
        self.assertEqual(run("before", "before"), (0, [head, "4 cases, 0 differ, 0 fell in one binary only, 0 fell in "
                                                       "both"]))  # fmt: skip
        self.assertEqual(run("before", "after"), (1, [head,
            "tests/a.onsa [t2]", "  before: exit 0, 3 files", "  after:  exit 0, 3 files",
            "  m.c line 1: 'int a;' -> 'int b;'",
            "tests/p [host]", "  before: exit 0, 3 files", "  after:  exit 2, 0 files",
            "  output line 1: 'built host in <out> from <pkg>' -> 'm.onsa:1:2: error[E0200]: m'",
            "  codes: none -> E0200",
            "  files: -m.a -m.c -onsa_build.json",
            "4 cases, 2 differ, 0 fell in one binary only, 0 fell in both"]))  # fmt: skip
        # X-27 TU3: `--sub` rewrites the files written too, `--lines` names the file of a line.
        (self.bin / "build.json").write_text(json.dumps({"before": {"t1": [0, "x = 1;\nint a1;\n"]},
                                                         "after": {"t1": [0, "int a2;\n  x = 1;\n"]}}))  # fmt: skip
        sub = ("--sub", r"a\d=a")
        self.assertEqual(run("before", "after", *sub), (1, [head,
            "tests/a.onsa [t1]", "  before: exit 0, 3 files", "  after:  exit 0, 3 files", "  m.c line 1: 'x = 1;' -> 'int a;'",
            "4 cases, 1 differ, 0 fell in one binary only, 0 fell in both"]))  # fmt: skip
        self.assertEqual(run("before", "after", "--lines"), (1, [head,
            "tests/a.onsa [t1]", "  before: exit 0", "  after:  exit 0", "  m.c - int a1;", "  m.c + int a2;",
            "4 cases, 1 differ, 0 fell in one binary only, 0 fell in both"]))  # fmt: skip
        self.assertEqual(run("before", "after", *sub, "--lines"),
                         (0, [head, "4 cases, 0 differ, 0 fell in one binary only, 0 fell in both"]))

    def test_c_classes(self):
        # X-31 (206th session): the builds that differ put in classes by the lines of one side only of all their texts
        # together, after `--sub`; the names that differ alone (here by --sub) and the order make no other class.
        listed, run = self.c_root()
        (self.bin / "build.json").write_text(json.dumps({
            "before": {"t1": [0, "int a1;\nx = 1;\n"], "t2": [0, "int a7;\nx = 1;\n"]},
            "after": {"t1": [0, "y = 1;\nint a2;\n"], "t2": [0, "int a9;\ny = 1;\n"]}}))  # fmt: skip
        head, count = (f"c: 4 builds of 3 inputs with targets in the HEAD of {self.root}",
                       "4 cases, 2 differ, 0 fell in one binary only, 0 fell in both")
        classes = "classes of the inputs that differ and did not fall, by the lines of one side only"
        self.assertEqual(run("before", "after", "--classes", "--sub", r"a\d=a"), (1, [
            head, f"1 {classes}", "class 1: 2 input(s), the first tests/a.onsa [t1]", "  - x = 1;", "  + y = 1;",
            count]))  # fmt: skip
        code, lines = run("before", "after", "--classes")  # the names apart without --sub
        self.assertEqual((code, lines[1], lines[2], lines[-1]),
                         (1, f"2 {classes}", "class 1: 1 input(s), the first tests/a.onsa [t1]", count))

    def test_c_inputs(self):
        # X-31 (206th session): `--inputs` builds the files and directories given, new ones not in the HEAD too, in
        # place of the HEAD's: a file with a fragment as a package of its own, a package as one, named as given.
        listed, run = self.c_root()
        new = self.root / "new"
        (new / "pkg").mkdir(parents=True)
        (new / "n.onsa").write_text("pub fn f() {}\n")  # its manifest is the one of the list
        (new / "pkg/onsa.toml").write_text("[package]\n[targets.host]\n")
        (new / "pkg/m.onsa").write_text("pub fn f() {}\n")
        (self.bin / "cases.json").write_text(json.dumps([{"path": "tests/0/n.onsa", "manifest": listed[0]["manifest"]}]))
        (self.bin / "build.json").write_text(json.dumps({"before": {}, "after": {"t2": [0, "int b;\n"]}}))
        inputs = [str(new / "n.onsa"), str(new / "pkg")]
        self.assertEqual(run("before", "after", "--inputs", *inputs), (1, [
            "c: 3 builds of 2 inputs with targets in the inputs given",
            f"{new / 'n.onsa'} [t2]", "  before: exit 0, 3 files", "  after:  exit 0, 3 files",
            "  m.c line 1: 'int a;' -> 'int b;'", "3 cases, 1 differ, 0 fell in one binary only, 0 fell in both"]))
        (new / "none").mkdir()
        self.assertEqual(run("before", "after", "--inputs", str(new / "none")), (1, [f"c: no .onsa in {new / 'none'}"]))

    def test_c_frames(self):
        # X-31 (206th session): the C of the builds that differ and both built to exit 0, built again and compiled
        # as the gate's C items (the cflags of onsa_build.json but -O…, the WARNINGS of c.rs) at -O0 and -O2 with
        # -fstack-usage (here a made-up compiler): the sums, the functions larger, smaller and the same, each larger
        # one, and a build whose compile fails.
        listed, run = self.c_root()
        (self.bin / "cc").write_text(FAKE_CC.format(exe=sys.executable))
        (self.bin / "cc").chmod(0o755)
        self.enterContext(mock.patch.object(compare, "CC", str(self.bin / "cc")))
        (self.bin / "build.json").write_text(json.dumps({
            "before": {"t1": [0, "fn f 16\nfn g 8\n"], "t2": [0, "fn k 4\n"], "host": [0, "fn x 1\n"]},
            "after": {"t1": [0, "fn f 32\nfn h 8\n"], "t2": [0, "fn k 4\n"], "host": [0, "bad\nfn x 1\n"],
                      "ex": [1, ""]}}))  # fmt: skip
        warnings = compare.c_warnings()
        code, lines = run("before", "after", "--frames")
        self.assertEqual((code, lines[-10:-1]), (1, [
            "4 cases, 3 differ, 0 fell in one binary only, 0 fell in both",
            f"frames: 2 builds that differ, built to exit 0 by both; their C by {self.bin / 'cc'} with its cflags, "
            f"{' '.join(warnings)} and -fstack-usage, B a frame",
            "-O0: the sum 48 -> 80 (+32), 2 functions larger, 1 smaller, 0 the same",
            "  larger: tests/a.onsa [t1] m.c:f 32 -> 64", "  larger: tests/a.onsa [t1] m.c:h 0 -> 16",
            "-O2: the sum 24 -> 40 (+16), 2 functions larger, 1 smaller, 0 the same",
            "  larger: tests/a.onsa [t1] m.c:f 16 -> 32", "  larger: tests/a.onsa [t1] m.c:h 0 -> 8",
            "frames: tests/p [host] fell"]))  # fmt: skip
        self.assertTrue(lines[-1].startswith("  after: -O0 m.c: cc: exit 1: ") and "/m.c:1:1: error" in lines[-1],
                        lines[-1])  # the first line of its output, cut at 100 characters
        logged = (self.bin / "cc.log").read_text().splitlines()
        self.assertEqual(len(logged), 2 * 2 + 1 * 2 + 1)  # t1 both sides at both opts, host before both, after -O0
        for x in logged:
            self.assertTrue(x.startswith(f"-std=c11 {' '.join(warnings)} -O") and "-O2 -O" not in x, x)
            self.assertIn(" -fstack-usage -I ", x)
        (self.bin / "build.json").write_text(json.dumps({"before": {}, "after": {}}))
        self.assertEqual(run("before", "after", "--frames")[1][-4:], [
            "4 cases, 0 differ, 0 fell in one binary only, 0 fell in both",
            f"frames: 0 builds that differ, built to exit 0 by both; their C by {self.bin / 'cc'} with its cflags, "
            f"{' '.join(warnings)} and -fstack-usage, B a frame",
            "-O0: the sum 0 -> 0 (+0), 0 functions larger, 0 smaller, 0 the same",
            "-O2: the sum 0 -> 0 (+0), 0 functions larger, 0 smaller, 0 the same"])  # fmt: skip
        self.assertTrue(warnings and all(w.startswith("-W") or w == "-pedantic" for w in warnings), warnings)
        with mock.patch.object(compare.repo, "read", return_value="pub const CFLAGS: &[&str] = &[];\n"), \
                self.assertRaises(repo.RepoError):  # fmt: skip
            compare.c_warnings()

    def test_jobs_default(self):
        # X-31 (206th session): every `--jobs` defaults to half the cores (one JOBS), at least 1.
        self.assertEqual(compare.JOBS, max(1, (os.cpu_count() or 2) // 2))
        with_jobs = []
        for name, cmd in compare.COMMANDS.items():
            p = argparse.ArgumentParser()
            cmd.add_arguments(p)
            if any(a.dest == "jobs" for a in p._actions):
                with_jobs.append(name)
                self.assertEqual(p.get_default("jobs"), compare.JOBS, name)
        self.assertEqual(with_jobs, ["diags", "test", "fmt", "cst", "core", "copies", "graph", "c", "fixes", "loops"])

    def test_speed_turns_round(self):
        b1, b2 = self.fakes({}, "b1", "b2")
        log = self.bin / "log"

        def runs(*turns, per, chosen=0):  # the names the binaries logged: choosing the inputs of `core`, `check` of
            # each binary on each of `chosen` inputs, then `dump --core` of the first, then `per` runs of a binary in
            # its turn of a round
            want = ["b1", "b2"] * chosen + ["b1"] * chosen + [n for t in turns for n in [t] * per]
            got = log.read_text().split()
            log.unlink()
            return got, want

        unit = "minimum seconds, wall and cpu (user + sys of the children)"
        argv = ["speed", "long", "--rounds", "3", "--long", str(self.root / "tests"), b1, b2]
        code, lines = quiet_out(compare.main, argv)
        self.assertEqual((code, lines[0]), (0, f"4 long inputs, 3 rounds; {unit}"))
        self.assertEqual(*runs("b1", "b2", "b2", "b1", "b1", "b2", per=8))  # `check` and `fmt --check`, shown apart
        self.assertEqual([(x.split()[0], ast.literal_eval(x.split(" ", 1)[1]).keys()) for x in lines[1:3]],
                         [(n, {"check", "check cpu", "fmt", "fmt cpu"}) for n in ("1:b1", "2:b2")])
        # The five grown most in cpu, before -> after in the order of the arguments.
        self.assertEqual(lines[3], "the five grown most in cpu, 1:b1 -> 2:b2: input, command, cpu, wall")
        self.assertEqual(len(lines), 9)
        self.assertRegex(lines[4], r"^\w\.onsa (check|fmt) [\d.]+ -> [\d.]+ [\d.]+ -> [\d.]+$")
        core = "5 for core: 5 of 5 checked to 0 by every binary"
        with mock.patch.object(compare, "ROOT", self.root):  # 7 files `check` and `fmt --check`, 5 inputs `dump --core`
            code, lines = quiet_out(compare.main, ["speed", "all", "--rounds", "2", b1, b2])
            self.assertEqual((code, lines[0]), (0, f"7 files ({core}), 0 long inputs, 2 rounds; {unit}"))
            self.assertEqual(*runs("b1", "b2", "b2", "b1", per=19, chosen=5))
            code, lines = quiet_out(compare.main, argv[:1] + ["all", "--rounds", "2"] + argv[4:])
        self.assertEqual((code, lines[0]), (0, f"7 files ({core}), 4 long inputs, 2 rounds; {unit}"))
        self.assertEqual(*runs("b1", "b2", "b2", "b1", per=19 + 8, chosen=5))
        times = ast.literal_eval(lines[1].split(" ", 1)[1])
        kinds = ("check", "fmt", "core", "long", "long fmt")
        self.assertEqual(list(times), [f"{k}{s}" for k in kinds for s in ("", " cpu")])
        self.assertTrue(all(t > 0 for t in times.values()), times)  # the cpu of the children is counted

    def test_speed_names(self):
        # Two binaries of the same base name are told apart by the path past the directories they share, and the same
        # binary given twice by its place; each is measured on its own.
        for d in ("base/b5ddcf3", "debug"):
            (self.bin / d).mkdir(parents=True)
            (self.bin / d / "spec.json").write_text("{}")
            (self.bin / d / "onsa").write_text(FAKE_DIAGS.format(exe=sys.executable))
            (self.bin / d / "onsa").chmod(0o755)
        before, after = str(self.bin / "base/b5ddcf3/onsa"), str(self.bin / "debug/onsa")
        self.assertEqual(compare.labels([before, after]), ["1:base/b5ddcf3/onsa", "2:debug/onsa"])
        self.assertEqual(compare.labels([after, os.path.relpath(after)]), ["1:onsa", "2:onsa"])
        self.assertEqual(compare.labels([after]), ["1:onsa"])
        with mock.patch.object(compare, "ROOT", self.root):
            code, lines = quiet_out(compare.main, ["speed", "all", "--rounds", "1", after, after])
        self.assertEqual((code, [x.split()[0] for x in lines[1:]]), (0, ["1:onsa", "2:onsa"]))
        self.assertEqual((self.bin / "debug/log").read_text().split(), ["onsa"] * (5 * 2 + 19 * 2))  # one `check`

    def test_speed_core_lowers(self):
        # `core` times the inputs of `compare.py core` every binary checks to exit 0 and the first then lowers (exit
        # 0), chosen once before the rounds, a file a process (X-21 P-4): an input that one binary does not check to 0
        # gets no `dump --core` of any binary, so a binary before a fix does not lower an input the fixed one rejects.
        b1, b2 = self.fakes({"b1": {"check tests/p": [2, "no manifest"], "dump --core tests/a.onsa": [1, "error"]},
                             "b2": {"check tests/b.onsa": [1, {"diagnostics": []}]}}, "b1", "b2")  # fmt: skip
        with mock.patch.object(compare, "ROOT", self.root):
            code, lines = quiet_out(compare.main, ["speed", "all", "--rounds", "1", b1, b2])
        self.assertEqual((code, lines[0].split(";")[0]),
                         (0, "7 files (2 for core: 3 of 5 checked to 0 by every binary), 0 long inputs, 1 rounds"))
        calls = (self.bin / "calls").read_text().splitlines()
        self.assertEqual(calls[:12], [
            "b1 check tests/a.onsa", "b2 check tests/a.onsa", "b1 check tests/b.onsa", "b2 check tests/b.onsa",
            "b1 check tests/c.onsa", "b2 check tests/c.onsa", "b1 check tests/d.onsa", "b2 check tests/d.onsa",
            "b1 check tests/p",
            "b1 dump --core tests/a.onsa", "b1 dump --core tests/c.onsa", "b1 dump --core tests/d.onsa"])  # fmt: skip
        timed = [c.replace(f"{self.root}/", "") for c in calls[12:] if " dump " in c]
        self.assertEqual(timed, [f"{b} dump --core tests/{x}.onsa" for b in ("b1", "b2") for x in "cd"])
        self.assertEqual(len(calls), 12 + 16 * 2)  # a round: 7 files `check` and `fmt --check`, 2 `dump --core`

    def test_probe(self):
        old, new = (self.bin / n for n in ("old", "new"))
        for b in (old, new):
            b.write_text(FAKE_PROBE.format(exe=sys.executable))
            b.chmod(0o755)
        cases, out = self.root / "cases.txt", self.root / "out"
        cases.write_text(CASES)
        probe = lambda *argv: quiet_out(compare.main, ["probe", str(cases), "--out", str(out), *argv])  # noqa: E731
        self.assertEqual(probe(str(old), str(new)), (0, [
            "a: x0", "b:", "   1:old x1 E0302@main.onsa:1:2", "   2:new x1 E0302@main.onsa:1:2 E0302@sub/x.onsa:1:2",
            "c: x0", "d: x1 E0302@main.onsa:1:2", "k: signal 9"]))  # fmt: skip
        written = {p.relative_to(out).as_posix(): p.read_text() for p in out.rglob("*") if p.is_file()}
        self.assertEqual(written, {
            "a/onsa.toml": '[package]\nname = "a"\nedition = "2026"\n', "a/main.onsa": "pub fn f() {}\n",
            "b/onsa.toml": '[package]\nname = "b"\nedition = "2026"\n', "b/main.onsa": "bad\n", "b/sub/x.onsa": "new\n",
            "c/onsa.toml": '[package]\nname = "own"\n', "d/onsa.toml": '[package]\nname = "d"\nedition = "2026"\n',
            "d/main.onsa": "bad\n", "k/onsa.toml": '[package]\nname = "k"\nedition = "2026"\n',
            "k/main.onsa": "kill\n"})  # fmt: skip
        self.assertEqual(probe("--only", "d", "--cmd", "check", str(old), str(new)), (0, [
            "d:  (the same lines; the outputs differ: --full)", "   1:old x1 E0302@main.onsa:1:2",
            "   2:new x1 E0302@main.onsa:1:2"]))  # fmt: skip
        self.assertEqual(probe("--only", "a", "--cmd", "dump --core", str(old), str(new)), (0, ["a: x0 (1 lines)"]))
        self.assertEqual(probe("--only", "d", "--cmd", "check", "--full", str(old), str(new)), (0, [
            "##### d", "[1:old] x1", "main.onsa:1:2: error[E0302]: m", "[2:new] x1",
            "main.onsa:1:2: error[E0302]: m (new)"]))  # fmt: skip
        self.assertEqual(probe("--only", "a", "--full", str(old), str(new)), (0, [
            "##### a", "[all] x0", '{"diagnostics": []}']))  # fmt: skip
        self.assertEqual(probe("--only", "z", str(old)), (1, [f"probe: no case z in {cases}"]))
        for text, why in (("x\n=== a\n", "line 1: before the first `=== <name>`"),
                          ("=== a\n=== a\n", "line 2: 'a' is not a new name of a case"),
                          ("=== ../a\n", "line 1: '../a' is not a new name"),
                          ("=== a\n--- ../x.onsa\n", "line 2: '../x.onsa' is not a new path inside the case"),
                          ("=== a\nx\n--- main.onsa\n", "line 3: 'main.onsa' is not a new path"),
                          ("=== a\n--- /x.onsa\n", "line 2: '/x.onsa' is not a new path"), ("", "no case in")):  # fmt: skip
            with self.subTest(text=text):
                cases.write_text(text)
                code, lines = probe(str(old))
                self.assertEqual(code, 1)
                self.assertIn(why, lines[0])

    def test_run_c_parts(self):
        # The lines of `clang -fstack-usage` and of a bench's main; the benches are the directories with an onsa.toml.
        su = "/t/onsa_a.c:3:1:a_init\t272\tstatic\n/t/onsa_a.c:9:6:main__step\t48\tdynamic,bounded\nbroken line\n"
        self.assertEqual(compare.stack_frames(su), {"a_init": 272, "main__step": 48})
        self.assertEqual(compare.measured(b"33838000 fc48/21.6\n"), (33838000, "fc48/21.6"))
        for bad in (b"", b"12 a b", b"x1 v", b"-1 v"):
            with self.subTest(bad=bad):
                self.assertIsInstance(compare.measured(bad), str)
        for rel in ("b/onsa.toml", "a/onsa.toml", "c/main.c"):
            (self.root / "run" / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.root / "run" / rel).write_text("")
        self.assertEqual(compare.benches(self.root / "run"), ["a", "b"])
        self.assertEqual(compare.benches(self.root / "none"), [])

    def test_run_c_lines(self):
        # A row of the table: ms, ms, after / before; the values that differ between the sides or the rounds of one
        # side; the stack frames that differ (one side only as `-`); a fall names its side.
        same = (40_000_000, {"v"}, {"f": 16, "g": 32})
        self.assertEqual(compare.bench_lines("a", [same, (50_000_000, {"v"}, {"f": 16, "g": 32})]),
                         (False, ["a             40.000    50.000   1.250"]))
        lines = compare.bench_lines("a", [same, (20_000_000, {"w"}, {"f": 24, "h": 8})])
        self.assertEqual(lines, (True, ["a             40.000    20.000   0.500", "  value differs: before v, after w",
                                 "  stack f: 16 -> 24", "  stack g: 32 -> -", "  stack h: - -> 8"]))
        self.assertEqual(compare.bench_lines("a", [same, (40_000_000, {"v", "w"}, same[2])]),
                         (True, ["a             40.000    40.000   1.000", "  value differs: before v, after v w"]))
        self.assertEqual(compare.bench_lines("a", [same, "clang: exit 1: e"]),
                         (True, ["a          fell", "  after: clang: exit 1: e"]))

    def test_run_c(self):
        # The benches built once a binary, then run a process at a time, the order of the two turned round every other
        # round; the least time and the values kept; a value that differs or a fall exits 1, a time does not.
        for n in ("a", "b"):
            (self.root / "run" / n).mkdir(parents=True)
            (self.root / "run" / n / "onsa.toml").write_text("")
        b1, b2 = self.fakes({}, "b1", "b2")
        out = {}  # (the executable, its runs so far) -> stdout or a fall
        calls = []

        def built(binary, bench, tmp):
            return f"{Path(binary).name}-{bench.name}", {"f": 16}

        def ran(argv, cwd):
            calls.append(argv[0])
            got = out.get((argv[0], calls.count(argv[0])), out.get(argv[0], b"30000000 v\n"))
            return got

        def run(*more):
            with mock.patch.object(compare, "bench_exe", built), mock.patch.object(compare, "ran", ran):
                return quiet_out(compare.main, ["run-c", "--benches", str(self.root / "run"), *more, b1, b2])

        head = "run-c: 2 benches, 2 rounds of 5 runs; the least ms of a run: before, after, after / before"
        out[("b2-a", 2)] = b"20000000 v\n"
        code, lines = run("--rounds", "2")
        self.assertEqual((code, lines), (0, [head, "a             30.000    20.000   0.667", "b             30.000    30.000   1.000"]))
        self.assertEqual(calls, ["b1-a", "b2-a", "b1-b", "b2-b", "b2-a", "b1-a", "b2-b", "b1-b"])
        out.update({"b2-b": b"30000000 w\n", ("b1-a", 1): "b1-a: exit 3: init or process did not return 0"})
        calls.clear()
        code, lines = run("--rounds", "2")
        self.assertEqual((code, lines[1:]), (1, ["a          fell", "  before: b1-a: exit 3: init or process did not return 0",
                                                 "b             30.000    30.000   1.000", "  value differs: before v, after w"]))
        self.assertEqual(calls, ["b1-a", "b2-a", "b1-b", "b2-b", "b2-a", "b2-b", "b1-b"])  # a fallen side is not run again
        calls.clear()
        code, lines = run("--only", "b", "--rounds", "1")
        self.assertEqual((code, calls), (1, ["b1-b", "b2-b"]))
        with mock.patch.object(compare, "bench_exe", built):
            self.assertEqual(quiet_out(compare.main, ["run-c", "--benches", str(self.root / "none"), b1, b2]),
                             (1, [f"run-c: no bench in {self.root / 'none'}"]))
        for bad in (["--only", "c"], ["--rounds", "0"], ["--rounds", "101"]):  # usage errors
            buf = io.StringIO()
            with self.subTest(bad=bad), mock.patch.object(sys, "stderr", buf), self.assertRaises(SystemExit) as e:
                compare.main(["run-c", "--benches", str(self.root / "run"), *bad, b1, b2])
            self.assertEqual(e.exception.code, 2)

    def test_help(self):
        # rules/tools.md 9.4, as `Work.test_help`
        for name, c in compare.COMMANDS.items():
            with self.subTest(name=name):
                self.assertIsInstance(c, repo.Command)
                for text in (c.purpose, c.when, c.example):
                    self.assertTrue(text.strip() and "\n" not in text, text)
                self.assertTrue(c.roles)
                self.assertEqual([r for r in c.roles if r not in repo.ROLES], [])
                self.assertRegex(c.example, rf"^compare\.py {name}( |$)")
                code, lines = quiet_out(compare.main, ["help", name])
                self.assertEqual(code, 0)
                self.assertIn(f"  例:   {c.example}", lines)
        for role in repo.ROLES:
            with self.subTest(role=role):
                code, lines = quiet_out(compare.main, ["help", "--role", role])
                want = [n for n, c in compare.COMMANDS.items() if role in c.roles]
                self.assertEqual((code, [x.split()[0] for x in lines if not x.startswith(" ")]), (0, want or ["（役割"]))
        names = list(compare.COMMANDS)
        self.assertEqual(names, ["diags", "test", "fmt", "cst", "core", "copies", "graph", "c", "fixes", "loops", "speed", "phases", "run-c",
                                 "probe"])
        self.assertEqual([x.split()[0] for x in quiet_out(compare.main, ["help"])[1][: len(names)]], names)
        for argv, code in (([], 2), (["--help"], 0)):  # no command is a usage error; `--help` lists the commands
            buf = io.StringIO()
            with self.subTest(argv=argv), mock.patch.object(sys, "stdout", buf), mock.patch.object(sys, "stderr", buf), \
                    self.assertRaises(SystemExit) as e:  # fmt: skip
                compare.main(argv)
            self.assertEqual(e.exception.code, code)
            self.assertIn("{" + ",".join(names + ["help"]) + "}", buf.getvalue())


if __name__ == "__main__":
    unittest.main(verbosity=1)
