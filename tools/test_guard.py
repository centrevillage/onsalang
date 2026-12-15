#!/usr/bin/env python3
"""Self-tests of tools/guard.py (tools/selftest.py runs every self-test).

Alone: python3 -B tools/test_guard.py
"""
import io
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import guard  # noqa: E402
from selftest_support import quiet_out  # noqa: E402

PY = sys.executable


def alive(pid):
    """Whether `pid` is a process still (not reaped, or reaped late by init: a short wait)."""
    for _ in range(40):
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return False
        time.sleep(0.05)
    return True


class Guard(unittest.TestCase):
    """tools/guard.py run: the limits hold on the children of the command too (the grandchild of `sh -c`, as
    `/usr/bin/time -l onsa …` is), and nothing of the group is left when it ends."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.pidfile = Path(self.tmp.name) / "pid"

    def grandchild(self, body, background=False):
        """`sh -c` (the child) running Python (the grandchild) that writes its pid, then `body`. In the
        background the child ends once the pid is written, leaving the grandchild behind."""
        script = f"import os; open({str(self.pidfile)!r}, 'w').write(str(os.getpid())); {body}"
        then = f" & while [ ! -s {self.pidfile} ]; do sleep 0.01; done" if background else "; true"
        return ["sh", "-c", f"{PY} -c \"{script}\"{then}"]

    def run_guard(self, command, gb, seconds):
        out, err = io.StringIO(), io.StringIO()
        code, peak, why = guard.guard(command, gb, seconds, out=out, err=err)
        return code, peak, why, out.getvalue()

    def test_ps_only_falls_back_once(self):
        with mock.patch.object(guard, "use_ps", True), mock.patch.object(guard.subprocess, "run") as ps:
            ps.return_value.returncode = 0
            ps.return_value.stdout = " 7 100\n8 300\n7 22\n"
            self.assertEqual(guard.group_rss_kb(7), 122)
            ps.side_effect = PermissionError()
            with mock.patch.object(guard, "os_rss_kb", side_effect=[72, 90]):
                self.assertEqual(guard.group_rss_kb(7), 72)
                self.assertEqual(guard.group_rss_kb(7), 90)
            self.assertEqual(ps.call_count, 2)

    def test_failed_or_empty_ps_uses_os(self):
        for code, out in [(1, "7 100\n"), (0, "")]:
            with mock.patch.object(guard, "use_ps", True), mock.patch.object(guard.subprocess, "run") as ps:
                ps.return_value.returncode, ps.return_value.stdout = code, out
                with mock.patch.object(guard, "os_rss_kb", return_value=72):
                    self.assertEqual(guard.group_rss_kb(7), 72)
                self.assertFalse(guard.use_ps)

    def test_ps_and_os_rss_of_one_child(self):
        script = "import sys; b = bytearray(32 << 20); print('ready', flush=True); sys.stdin.read()"
        with subprocess.Popen([PY, "-c", script], start_new_session=True,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
            self.assertEqual(child.stdout.readline(), b"ready\n")
            try:
                with mock.patch.object(guard, "use_ps", True):
                    ps = guard.group_rss_kb(child.pid)
                    if not guard.use_ps:
                        self.skipTest("ps unavailable")
                    rss = guard.os_rss_kb(child.pid)
            except (OSError, AttributeError) as error:
                self.skipTest(str(error))
            self.assertGreater(ps, 0)
            self.assertAlmostEqual(rss, ps, delta=max(ps * 0.1, 10 * 1024))

    def test_unreadable_memory_stops_the_command(self):
        with mock.patch.object(guard, "use_ps", False), mock.patch.object(
            guard, "os_rss_kb", side_effect=PermissionError("denied")
        ):
            code, lines = quiet_out(guard.main, ["run", "1", "10", "--", "sleep", "10"])
        self.assertEqual(code, 2)
        self.assertEqual(len(lines), 1)
        self.assertIn("denied", lines[0])

    def test_proc_group_and_resident_pages(self):
        root = Path(self.tmp.name)
        for pid, group, pages in [(1, 7, 50), (2, 8, 91), (3, 7, 11)]:
            entry = root / str(pid)
            entry.mkdir()
            (entry / "stat").write_text(f"{pid} (a ) b) S 1 {group} 1 0")
            (entry / "statm").write_text(f"321 {pages} 7")
        (root / "4").mkdir()  # exited during the scan
        self.assertEqual(guard.proc_rss_kb(7, root), 61 * os.sysconf("SC_PAGE_SIZE") // 1024)

    def test_memory_of_a_grandchild_stops_the_group(self):
        code, peak, why, out = self.run_guard(
            self.grandchild("b = b'x' * (160 << 20); import time; time.sleep(30)"), 0.06, 20)
        self.assertEqual(why, "killed (memory)", out)
        self.assertGreater(peak, 60 * 1024)
        self.assertFalse(alive(int(self.pidfile.read_text())))

    def test_time_stops_the_group(self):
        code, peak, why, out = self.run_guard(self.grandchild("import time; time.sleep(30)"), 1, 0.4)
        self.assertEqual(why, "killed (time)", out)
        self.assertEqual(code, -9)
        self.assertFalse(alive(int(self.pidfile.read_text())))

    def test_a_command_that_ends_prints_its_output_and_the_last_line(self):
        code, peak, why, out = self.run_guard(["sh", "-c", "echo hi"], 1, 10)
        self.assertEqual((code, why), (0, ""))
        self.assertTrue(out.startswith("hi\n"), out)
        self.assertRegex(out.splitlines()[-1], r"^guard: exit 0 peak \d+ MB [0-9.]+ s$")

    def test_what_the_command_leaves_behind_is_killed(self):
        code, peak, why, out = self.run_guard(self.grandchild("import time; time.sleep(30)", background=True), 1, 10)
        self.assertEqual((code, why), (0, ""))
        self.assertFalse(alive(int(self.pidfile.read_text())))

    def test_the_command_line_takes_the_command_after_the_dashes(self):
        out = io.StringIO()
        real, sys.stdout = sys.stdout, out
        try:
            code = guard.main(["run", "1", "10", "--", "sh", "-c", "echo there"])
        finally:
            sys.stdout = real
        self.assertEqual(code, 0)
        self.assertIn("there\n", out.getvalue())
        self.assertIn("guard: exit 0", out.getvalue())

    def main_of(self, *argv):
        out = io.StringIO()
        real, sys.stdout = sys.stdout, out
        try:
            code = guard.main(["run", *argv])
        finally:
            sys.stdout = real
        return code, out.getvalue()

    def test_its_exit_is_the_exit_of_the_command(self):
        code, out = self.main_of("1", "10", "--", "sh", "-c", "exit 3")
        self.assertEqual(code, 3)
        self.assertIn("guard: exit 3", out)

    def test_its_exit_is_137_when_it_stops_the_command(self):
        code, out = self.main_of("1", "0.4", "--", "sh", "-c", "sleep 30")
        self.assertEqual(code, 137)
        self.assertIn("killed (time)", out)

    def test_a_long_output_is_printed_whole(self):
        code, out = self.main_of("1", "10", "--", PY, "-c", "print('x' * 10000)")
        self.assertEqual(code, 0)
        self.assertIn("x" * 10000 + "\n", out)


if __name__ == "__main__":
    unittest.main()
