#!/usr/bin/env python3
"""The watch of the memory of this machine (X-30, rules/common.md 3.2): it kills the processes that grow too large.
One resident process stops by SIGKILL the processes started from the repository or the scratchpads that grow too
large, so that the machine does not run out of memory (2026-11-30: a test of a mutant grew past 37 GB, and the
machine stopped).

Its commands are `start`, `status` and `stop` (COMMANDS, rules/tools.md 9.1); `watch.py help` shows them.
The resident part is tools/watch.c, built by `start` with `cc -O2` to target/watch/watch of the main tree when it
is missing or older than its source. Every INTERVAL_MS it reads the free memory of the system and its pressure
(two calls), and, while less than LEVEL % is free (or at warn) each round, else every EVERY rounds, the footprint
(the resident and the compressed memory) of each process of this user; it stops a process of the roots (the main tree with its worktrees under
`.claude/worktrees/`, and /private/tmp/claude-<uid>, the scratchpads) that is over LIMIT_GB, and, while the
memory pressure of the system is critical, the largest one of the roots over FLOOR_GB. A process is of the roots
by its executable (a test binary, onsa), or, for Python, a compiler or a linker, by its working directory or an
argument; the processes of the user's own applications are never stopped. It calls no other program and
allocates nothing in its loop: about 1 MB (X-30 has the CPU it takes). Each stop is a line of
target/watch/log. The hooks start it at the start of a session and before a Bash when it is not running, and say
the new lines of the log after a Bash (tools/hooks/claude_hook.py).
"""
import fcntl
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import repo  # noqa: E402

LIMIT_GB = 4.0  # a process over this is stopped (the largest of the work, 2026-11-30: rustc 0.46, heavy onsa 0.26)
FLOOR_GB = 1.0  # while the pressure is critical, the largest process over this is stopped
CRITICAL = 4  # kern.memorystatus_vm_pressure_level: 1 normal, 2 warn, 4 critical
INTERVAL_MS = 1000  # a round: the free memory and the pressure are read (two calls of sysctl)
LEVEL, EVERY = 50, 10  # the processes are read each round under 50 % free (or at warn), else every 10 rounds
SOURCE = TOOLS / "watch.c"
SHOWN = 5  # the lines of the log `status` shows


class Fail(Exception):
    pass


def main_of(tree):
    """The main tree of the work tree `tree`: the tree itself, or the main tree of a worktree (its `.git` file
    names `<main>/.git/worktrees/<name>`); without git, so that a hook can call it before each Bash."""
    tree = Path(tree)
    git = tree / ".git"
    if git.is_file():
        line = git.read_text(encoding="utf-8").strip()
        if line.startswith("gitdir: "):
            d = Path(line[len("gitdir: "):])
            return (d if d.is_absolute() else (tree / d).resolve()).parent.parent.parent
    return tree


def place(main):
    """The directory of the watch of `main`: its executable, lock and log."""
    return Path(main) / "target" / "watch"


def roots(main):
    """The roots of `main`: the main tree (its worktrees are under it) and the scratchpads of this user."""
    return [os.path.realpath(main), os.path.realpath(f"/private/tmp/claude-{os.getuid()}")]


def running(main):
    """The pid of the watch of `main` that runs (it holds the lock), or None."""
    try:
        fd = os.open(place(main) / "lock", os.O_RDONLY)
    except FileNotFoundError:
        return None
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            text = os.read(fd, 32).decode("ascii", "replace").strip()
            return int(text) if text.isdigit() else -1
        fcntl.flock(fd, fcntl.LOCK_UN)
        return None
    finally:
        os.close(fd)


def build(main, flags=()):
    """The executable of the watch of `main`, built from SOURCE when it is missing or older."""
    d = place(main)
    exe = d / "watch"
    if exe.exists() and exe.stat().st_mtime >= SOURCE.stat().st_mtime and not flags:
        return exe
    d.mkdir(parents=True, exist_ok=True)
    tmp = d / f"watch.{os.getpid()}"
    r = subprocess.run(["cc", "-O2", "-Wall", "-Wextra", *flags, "-o", str(tmp), str(SOURCE)],
                       capture_output=True, text=True, timeout=120)  # fmt: skip
    if r.returncode != 0:
        tmp.unlink(missing_ok=True)
        raise Fail(f"cc: exit {r.returncode}: {r.stderr.strip()[:300]}")
    os.replace(tmp, exe)
    return exe


def spawn(exe, main, limit_gb=LIMIT_GB, floor_gb=FLOOR_GB, critical=CRITICAL, level=LEVEL, every=EVERY,
          interval_ms=INTERVAL_MS, at=None):
    """Start `exe` for `main` (its roots, or `at`) in a session of its own, with no stream of this process; its
    Popen (a second one exits 0 at once)."""
    d = place(main)
    d.mkdir(parents=True, exist_ok=True)
    args = [str(exe), str(d / "lock"), str(d / "log"), str(int(limit_gb * 1024)), str(int(floor_gb * 1024)),
            str(critical), str(level), str(every), str(interval_ms), *(at or roots(main))]  # fmt: skip
    return subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                            start_new_session=True, close_fds=True, cwd="/")  # fmt: skip


def ensure(main):
    """Start the watch of `main` when it is not running (the hooks, before each Bash); its pid, or None when
    it was started now (it takes the lock a moment after)."""
    pid = running(main)
    if pid:
        return pid
    spawn(build(main), main)
    return None


def wait_for(main, up, seconds=3.0):
    """The pid when the watch of `main` is running (`up`) or None when it is not, after `seconds` at most."""
    end = time.time() + seconds
    while True:
        pid = running(main)
        if bool(pid) == up or time.time() > end:
            return pid
        time.sleep(0.02)


def stops(main):
    """The lines of the log of `main` that say a stop."""
    log = place(main) / "log"
    lines = log.read_text(encoding="utf-8", errors="replace").splitlines() if log.exists() else []
    return [x for x in lines if " killed pid " in x or " could not kill pid " in x]


def common(p):
    p.add_argument("--main", type=Path, default=None, help="the main tree (default: the one of this tool)")


def the_main(args):
    return args.main or main_of(TOOLS.parent)


def cmd_start(args):
    main = the_main(args)
    pid = running(main)
    if not pid:
        try:
            ensure(main)
        except Fail as e:
            print(f"watch: cannot start: {e}", file=sys.stderr)
            return 1
        pid = wait_for(main, True)
        if not pid:
            print(f"watch: started, but it does not hold {place(main) / 'lock'}", file=sys.stderr)
            return 1
    print(f"watch: running pid {pid}")
    return 0


def cmd_status(args):
    main = the_main(args)
    pid = running(main)
    print(f"watch: running pid {pid}" if pid else "watch: not running")
    print(f"limits: over {LIMIT_GB:g} GB; at critical pressure the largest over {FLOOR_GB:g} GB; a round of "
          f"{INTERVAL_MS} ms, reading the processes each round under {LEVEL} % free, else every {EVERY}; "
          f"roots {' '.join(roots(main))}")  # fmt: skip
    done = stops(main)
    print(f"log {place(main) / 'log'}: {len(done)} stop(s)")
    for line in done[-SHOWN:]:
        print("  " + line)
    return 0 if pid else 1


def cmd_stop(args):
    main = the_main(args)
    pid = running(main)
    if not pid or pid < 0:
        print("watch: not running")
        return 0
    os.kill(pid, signal.SIGTERM)
    if wait_for(main, False):
        print(f"watch: pid {pid} still holds the lock", file=sys.stderr)
        return 1
    print(f"watch: stopped pid {pid}")
    return 0


C = repo.Command  # (add_arguments, run, roles, purpose, when, example); the help is `help` (repo.parse_command)
COMMANDS = {
    "start": C(lambda p: None, cmd_start, ("parent",),
               "見張りを動かす（動いていなければ tools/watch.c をビルドして起動する）",
               "hook がセッションの始めと各 Bash の前に行うので、普段は要らない。止めた後に戻すとき",
               "watch.py start"),
    "status": C(lambda p: None, cmd_status, tuple(repo.ROLES),
                "見張りが動いているか、上限の値、止めたプロセスの最後の行を出す（動いていなければ終了コード 1）",
                "hook が「見張りがプロセスを止めた」と知らせたとき、自分の命令が SIGKILL で終わったとき",
                "watch.py status"),
    "stop": C(lambda p: None, cmd_stop, ("parent",),
              "見張りを止める（次の Bash の前に hook がまた起動する）",
              "見張りのソースを直して入れ替えるとき",
              "watch.py stop && watch.py start"),
}  # fmt: skip


def main(argv=None) -> int:
    args = repo.parse_command("watch.py", __doc__.split("\n")[0], COMMANDS, argv, common)
    return args.run_(args)


if __name__ == "__main__":
    sys.exit(main())
