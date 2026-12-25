"""Run every ignored heavy test once, the test binaries that have one WORKERS side by side (those with the most heavy
tests first) and then each test of TIMED alone, then compare how many ran with the list.

The binaries come from the build (`--message-format=json`); those with a heavy test, from the list (the lines
`Running … (<binary>)` of `cargo test --list`). A heavy test of a doctest is listed but never run: the count says so.
"""
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

COUNTS = re.compile(rb"(?m)^test result: \w+\. (\d+) passed; (\d+) failed;")
RUNNING = re.compile(rb"^\s+Running .*\((.+)\)$")
TESTS = ["--", "--ignored", "heavy_"]
# The heavy tests that assert on a time: each runs alone after the binaries side by side, which would slow it past its
# bound (X-36). One the list does not show is a failure, so a rename cannot leave it side by side unseen.
TIMED = ("heavy_the_lowering_of_a_flow_is_linear_in_its_state", "heavy_a_read_of_an_element_does_not_copy_the_constant")
WORKERS = 4


def run(args):
    return subprocess.run(["cargo", "test", "--no-fail-fast", *args],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def targets(stdout):
    """The cargo arguments of each test binary of the build, by its file name."""
    out = {}
    for line in stdout.splitlines():
        m = json.loads(line) if line.startswith(b"{") else {}
        if m.get("reason") == "compiler-artifact" and m.get("executable") and m["profile"]["test"]:
            kind, name = m["target"]["kind"], m["target"]["name"]
            pick = ["--test", name] if "test" in kind else ["--bin", name] if "bin" in kind else ["--lib"]
            out[Path(m["executable"]).name] = ["--manifest-path", m["manifest_path"], *pick]
    return out


def with_heavy(listed):
    """Of each binary the list shows a test of, its file name (None: a doctest) and the names of its tests, the most
    tests first."""
    tests, at = {}, None
    for line in listed.splitlines():
        m = RUNNING.match(line)
        if m or line.lstrip().startswith(b"Doc-tests "):
            at = Path(m[1].decode()).name if m else None
        elif line.endswith(b": test"):
            tests.setdefault(at, []).append(line[:-len(b": test")].decode())
    return sorted(tests.items(), key=lambda t: -len(t[1]))


def timed(test):
    return test.rsplit("::", 1)[-1] in TIMED


def main():
    built = subprocess.run(["cargo", "test", "--workspace", "--no-run", "--message-format=json-render-diagnostics"],
                           stdout=subprocess.PIPE)
    if built.returncode:
        return 1
    listed = run(["--workspace", "--color", "never", *TESTS, "--list"])  # `Running` read plain
    if listed.returncode:
        sys.stdout.buffer.write(listed.stdout)
        print(f"FAIL heavy: the list of the tests failed (exit {listed.returncode})", flush=True)
        return 1
    wanted = len(re.findall(rb"(?m): test$", listed.stdout))
    known = targets(built.stdout)
    tests = with_heavy(listed.stdout)
    jobs = [(known[n], names) for n, names in tests if n in known]
    failed, ran = not jobs, 0
    if not jobs:
        print("FAIL heavy: no test binary of the build has a heavy test in the list", flush=True)
    missing = sorted(set(TIMED) - {x.rsplit("::", 1)[-1] for _, names in tests for x in names})
    if missing:
        print(f"FAIL heavy: TIMED names tests the list does not show: {', '.join(missing)}", flush=True)
        failed = True
    skip = [a for x in TIMED for a in ("--skip", x)]
    group = [[*j, *TESTS, *skip] for j, names in jobs if not all(map(timed, names))]
    alone = [[*j, "--", "--ignored", "--exact", x] for j, names in jobs for x in names if timed(x)]

    def took(r):
        nonlocal failed, ran
        sys.stdout.buffer.write(r.stdout)
        if r.returncode or not re.search(rb"(?m)^test result: ok\. [1-9]\d* passed;", r.stdout):
            failed = True
        ran += sum(int(p) + int(f) for p, f in COUNTS.findall(r.stdout))

    with ThreadPoolExecutor(WORKERS) as ex:
        for r in ex.map(run, group):
            took(r)
    for a in alone:
        took(run(a))
    sys.stdout.flush()
    print(f"heavy: {ran} tests ran, {wanted} are listed, in {len(jobs)} binaries", flush=True)
    if ran != wanted:
        print("FAIL heavy: a test ran twice or never (a doctest, or a binary the build did not name)")
        failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
