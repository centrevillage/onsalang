#!/usr/bin/env python3
"""Self-tests of tools/watch.py and tools/watch.c (tools/selftest.py runs every self-test).

Each test runs the real watch on a made-up main tree and root (a temporary directory) with a limit of 64 MB and a
round of 50 ms that reads the processes each round (but where it says), and children that take 100 to 200 MB.

Alone: python3 -B tools/test_watch.py
"""
import contextlib
import io
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import watch  # noqa: E402

PY = sys.executable
ALLOC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(int argc, char **argv) {
    size_t n = (size_t)atoi(argv[1]) << 20;
    char *p = malloc(n);
    memset(p, 1, n);
    fclose(fopen(argv[2], "w"));
    sleep(30);
    return p[n - 1] == 0;
}
"""
GROW = "import sys, time; b = b'x' * (int(sys.argv[1]) << 20); open(sys.argv[2], 'w').close(); time.sleep(30)"


class Watch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        base = Path(os.path.realpath(cls.tmp.name))  # the paths the kernel gives are resolved (/private/var/…)
        # `out` begins with the name of the root: a root is a whole name of the path, not its first letters
        cls.main, cls.root, cls.out = base / "main", base / "root", base / "root-out"
        for d in (cls.main, cls.root, cls.out):
            d.mkdir()
        cls.exe = watch.build(cls.main, ("-Werror",))
        (cls.out / "alloc.c").write_text(ALLOC)
        subprocess.run(["cc", "-O2", "-o", str(cls.out / "alloc"), str(cls.out / "alloc.c")], check=True)
        (cls.root / "alloc").write_bytes((cls.out / "alloc").read_bytes())
        (cls.root / "alloc").chmod(0o755)
        (cls.root / "grow.py").write_text(GROW)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def setUp(self):
        for f in ("lock", "log"):
            (watch.place(self.main) / f).unlink(missing_ok=True)
        for f in self.out.glob("ready*"):  # a test before made these: a child would seem to have its memory at once
            f.unlink()
        self.n = 0

    def child(self, argv, cwd, may_end=False):
        """Start `argv` (its last argument is a file it makes once its memory is taken) and wait for it; with
        `may_end`, for it to end too (a watch that runs may stop it while it takes its memory, before the file)."""
        self.n += 1
        ready = self.out / f"ready{self.n}"
        p = subprocess.Popen([*argv, str(ready)], cwd=cwd)
        self.addCleanup(lambda: (p.kill(), p.wait()))
        end = time.time() + 10
        while not ready.exists() and p.poll() is None and time.time() < end:
            time.sleep(0.01)
        self.assertTrue(ready.exists() or may_end and p.poll() is not None, argv)
        return p

    def watch(self, **kw):
        p = watch.spawn(self.exe, self.main, **{"level": 101, "interval_ms": 50, "at": [str(self.root)], **kw})
        self.addCleanup(lambda: (p.kill(), p.wait()))
        self.assertEqual(watch.wait_for(self.main, True), p.pid)
        return p

    def stopped(self, p):
        """Whether `p` ends by SIGKILL within 5 seconds."""
        try:
            return p.wait(timeout=5) == -9
        except subprocess.TimeoutExpired:
            return False

    def log(self):
        return (watch.place(self.main) / "log").read_text()

    def test_a_process_of_a_root_over_the_limit_is_stopped(self):
        self.watch(limit_gb=1 / 16)
        p = self.child([PY, "-c", GROW, "160"], self.root, may_end=True)  # Python, by its working directory
        self.assertTrue(self.stopped(p), self.log())
        self.assertRegex(self.log(), rf"killed pid {p.pid} 0\.[12] GB \(over 64 MB\) exe \S+ cwd {self.root} args ")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(watch.main(["status", "--main", str(self.main)]), 0)
        self.assertIn("1 stop(s)", out.getvalue())

    def test_an_argument_or_the_executable_under_a_root_is_of_the_roots(self):
        self.watch(limit_gb=1 / 16)
        by_arg = self.child([PY, str(self.root / "grow.py"), "160"], self.out, may_end=True)
        by_exe = self.child([str(self.root / "alloc"), "160"], self.out, may_end=True)
        self.assertTrue(self.stopped(by_arg), self.log())
        self.assertTrue(self.stopped(by_exe), self.log())

    def test_the_processes_out_of_the_roots_are_left(self):
        self.watch(limit_gb=1 / 16)
        python_out = self.child([PY, "-c", GROW, "160"], self.out)
        other_in = self.child([str(self.out / "alloc"), "160"], self.root)  # not Python: its directory does not count
        time.sleep(0.3)
        self.assertIsNone(python_out.poll())
        self.assertIsNone(other_in.poll())
        self.assertNotIn("killed", self.log())

    def test_at_critical_pressure_the_largest_goes_first(self):
        small = self.child([str(self.root / "alloc"), "100"], self.out)
        large = self.child([str(self.root / "alloc"), "200"], self.out)
        self.watch(limit_gb=100, floor_gb=1 / 16, critical=1)  # pressure 1 (normal) counts as critical here
        self.assertTrue(self.stopped(large), self.log())
        self.assertTrue(self.stopped(small), self.log())
        kills = [x for x in self.log().splitlines() if " killed " in x]
        self.assertIn(f"pid {large.pid} ", kills[0])
        self.assertIn("(the largest over 64 MB at pressure ", kills[0])

    def test_while_much_is_free_the_processes_are_read_every_few_rounds(self):
        self.watch(limit_gb=1 / 16, level=0, every=10000)  # read in the first round, before the child is there
        p = self.child([str(self.root / "alloc"), "160"], self.out)
        time.sleep(0.3)
        self.assertIsNone(p.poll(), self.log())
        p.kill()
        p.wait()
        for f in ("lock", "log"):
            (watch.place(self.main) / f).unlink()
        self.watch(limit_gb=1 / 16, level=0, every=6)
        p = self.child([str(self.root / "alloc"), "160"], self.out, may_end=True)
        self.assertTrue(self.stopped(p), self.log())

    def test_one_watch_holds_the_lock_and_stop_ends_it(self):
        first = self.watch()
        second = watch.spawn(self.exe, self.main, at=[str(self.root)])
        self.assertEqual(second.wait(timeout=5), 0)
        self.assertEqual(watch.running(self.main), first.pid)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(watch.main(["stop", "--main", str(self.main)]), 0)
        self.assertEqual(first.wait(timeout=5), -15)
        self.assertIsNone(watch.running(self.main))

    def test_the_main_tree_of_a_worktree(self):
        tree = self.out / "wt"
        tree.mkdir(exist_ok=True)
        (tree / ".git").write_text(f"gitdir: {self.main}/.git/worktrees/wt\n")
        self.assertEqual(watch.main_of(tree), self.main)
        self.assertEqual(watch.main_of(self.main), self.main)


if __name__ == "__main__":
    unittest.main()
