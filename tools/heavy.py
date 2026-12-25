"""Run every ignored heavy test once, the test binaries that have one WORKERS side by side (those with the most heavy
tests first), then compare how many ran with the list.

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
WORKERS = 4  # more slows the timed tests too much (onsa_core's heavy_the_lowering_of_a_flow_is_linear_in_its_state)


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
    """The file names of the binaries the list shows a test of, the most tests first (None: a doctest)."""
    counts, at = {}, None
    for line in listed.splitlines():
        m = RUNNING.match(line)
        if m or line.lstrip().startswith(b"Doc-tests "):
            at = Path(m[1].decode()).name if m else None
        elif line.endswith(b": test"):
            counts[at] = counts.get(at, 0) + 1
    return sorted(counts, key=lambda n: -counts[n])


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
    jobs = [known[n] for n in with_heavy(listed.stdout) if n in known]
    failed, ran = not jobs, 0
    if not jobs:
        print("FAIL heavy: no test binary of the build has a heavy test in the list", flush=True)
    with ThreadPoolExecutor(WORKERS) as ex:
        for r in ex.map(run, [[*j, *TESTS] for j in jobs]):
            sys.stdout.buffer.write(r.stdout)
            if r.returncode or not re.search(rb"(?m)^test result: ok\. [1-9]\d* passed;", r.stdout):
                failed = True
            ran += sum(int(p) + int(f) for p, f in COUNTS.findall(r.stdout))
    sys.stdout.flush()
    print(f"heavy: {ran} tests ran, {wanted} are listed, in {len(jobs)} binaries", flush=True)
    if ran != wanted:
        print("FAIL heavy: a test ran twice or never (a doctest, or a binary the build did not name)")
        failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
