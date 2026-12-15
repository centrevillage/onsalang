#!/usr/bin/env python3
"""Run a command under a limit of memory and of time on all of its processes (rules/common.md 3).

Its command is `run` (COMMANDS, rules/tools.md 9.1); `guard.py help` shows it.
`run <max_gb> <max_seconds> -- <command>…` starts the command in a process group of its own (a session of its
own, as tools/bg.py does) and every 0.05 s sums the resident memory of every process of the group (`ps -A -o
pgid=,rss=`: the `ps` of macOS selects no group), so a command wrapped in another (`/usr/bin/time -l onsa …`,
`sh -c …`) is measured whole, its children with it. Past max_gb or max_seconds it sends SIGKILL to the group
(SIGKILL makes no crash report, rules/common.md 3.1); when the command ends, it kills what is left of the group.
Where `ps` fails or returns no output, guard reads the resident memory from the OS (libproc on macOS, /proc on Linux).
It prints the whole output of the command (a long one goes to a file with `> file`), then a last line
`guard: exit <code> peak <MB> MB <seconds> s`, with `killed (memory)` or `killed (time)` when it stopped it
(the code is then -9). Its own exit is the code of the command, or 128 + 9 when it stopped it (as a shell
gives a command killed by SIGKILL), so `&&` and `$?` see the command. A limit of the system (setrlimit) is
not used: macOS does not hold
the resident memory to it, and an allocation that fails aborts with a crash report.
"""
import errno
import functools
import os
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import repo  # noqa: E402

POLL = 0.05  # seconds between two looks at the group
use_ps = True


def proc_rss_kb(pgid, root):
    pages = 0
    for entry in root.iterdir():
        if not entry.name.isdigit():
            continue
        try:
            # The parenthesized command can contain spaces and ')' itself.
            fields = (entry / "stat").read_bytes().rsplit(b")", 1)[1].split()
            if int(fields[2]) == pgid:  # state, ppid, pgrp
                pages += int((entry / "statm").read_bytes().split()[1])
        except (FileNotFoundError, ProcessLookupError):
            continue  # exited during the scan
    return pages * os.sysconf("SC_PAGE_SIZE") // 1024


@functools.cache
def libproc():
    import ctypes
    return ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)


def os_rss_kb(pgid):
    if sys.platform == "linux":
        return proc_rss_kb(pgid, Path("/proc"))
    if sys.platform != "darwin":
        raise OSError(f"no RSS reader for {sys.platform}")
    import ctypes as c

    lib = libproc()
    size = 64
    while True:
        pids = (c.c_int * size)()
        c.set_errno(0)
        count = lib.proc_listpgrppids(pgid, pids, c.sizeof(pids))
        if count < 0 or (count == 0 and c.get_errno()):
            raise OSError(c.get_errno(), "proc_listpgrppids")
        if count < size:
            break
        size *= 2
    # sys/resource.h: rusage_info_v0 is a 16-byte UUID and ten uint64_t fields.
    info = (c.c_uint64 * 12)()
    total = 0
    for pid in pids[:count]:
        if lib.proc_pid_rusage(pid, 0, info) == 0:
            total += info[8]  # ri_resident_size in bytes
        elif c.get_errno() != errno.ESRCH:
            raise OSError(c.get_errno(), f"proc_pid_rusage({pid})")
    return total // 1024


def group_rss_kb(pgid):
    """The resident memory in KB of all the processes of the group `pgid`."""
    global use_ps
    if not use_ps:
        return os_rss_kb(pgid)
    try:
        ps = subprocess.run(["ps", "-A", "-o", "pgid=,rss="], capture_output=True, text=True)
    except OSError:
        ps = None
    if ps is None or ps.returncode or not ps.stdout.strip():
        use_ps = False
        return os_rss_kb(pgid)
    total = 0
    for line in ps.stdout.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == str(pgid) and parts[1].isdigit():
            total += int(parts[1])
    return total


def kill_group(pgid):
    """SIGKILL to the group `pgid` (never `killpg(0)`, the group of this process); a group that is gone is fine."""
    if pgid > 1:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass


def guard(command, max_gb, max_seconds, out=None, err=None):
    """Run `command` under the limits; print its output and the last line (to `out` and `err`, by default the
    streams of now); return (its code, the peak in KB, why it was killed or "")."""
    out, err = out or sys.stdout, err or sys.stderr
    with tempfile.TemporaryFile() as o, tempfile.TemporaryFile() as e:
        start, peak, why = time.time(), 0, ""
        p = subprocess.Popen(command, stdout=o, stderr=e, start_new_session=True)
        while p.poll() is None:
            try:
                peak = max(peak, group_rss_kb(p.pid))
            except (OSError, AttributeError, IndexError, ValueError) as error:
                kill_group(p.pid)
                p.wait()
                print(f"guard: cannot read RSS of group {p.pid}: {error}", file=err)
                return 2, peak, ""
            if peak > max_gb * 1024 * 1024:
                why = " killed (memory)"
            elif time.time() - start > max_seconds:
                why = " killed (time)"
            if why:
                kill_group(p.pid)
                p.wait()
                break
            time.sleep(POLL)
        kill_group(p.pid)  # what the command left behind (a child sent to the background)
        for f, stream in ((o, out), (e, err)):
            f.seek(0)
            stream.write(f.read().decode("utf-8", "replace"))
        print(f"guard: exit {p.returncode} peak {peak // 1024} MB {time.time() - start:.2f} s{why}", file=out)
        return p.returncode, peak, why.strip()


def run_args(p):
    p.add_argument("max_gb", type=float, help="the limit of the resident memory of all the processes, in GB")
    p.add_argument("max_seconds", type=float, help="the limit of the time, in seconds")
    p.add_argument("command", nargs="+", help="the command, after `--`")


def run(args):
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        print("guard: no command after `--`", file=sys.stderr)
        return 2
    code, _, _ = guard(command, args.max_gb, args.max_seconds)
    return exit_code(code)


def exit_code(code):
    """The exit of `run` for the code `code` of the command: the code, or 128 + the signal that ended it
    (-9, SIGKILL, is 137)."""
    return code if code >= 0 else 128 - code


C = repo.Command  # (add_arguments, run, roles, purpose, when, example); the help is `help` (repo.parse_command)
COMMANDS = {
    "run": C(run_args, run, tuple(repo.ROLES),
             "命令を、全てのプロセス（子と孫）の常駐メモリの合計と時間の上限の下で回し、超えたらグループごと SIGKILL で止める。測れないときは組を止め、終了 2 と一行",
             "大きさで増える入力（長い式、深い入れ子、多数の形）を onsa や台本に渡すとき（`rules/common.md` 3.2、全ての役割）。`/usr/bin/time -l` で測るときは、その外側に置く",
             "guard.py run 2 120 -- /usr/bin/time -l target/debug/onsa check big.onsa"),
}  # fmt: skip


def main(argv=None) -> int:
    args = repo.parse_command("guard.py", __doc__.split("\n")[0], COMMANDS, argv)
    return args.run_(args)


if __name__ == "__main__":
    sys.exit(main())
