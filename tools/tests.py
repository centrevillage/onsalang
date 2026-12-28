#!/usr/bin/env python3
"""The gate item `test`: `cargo test --workspace --no-fail-fast` with the test binaries WORKERS side by side.

`cargo test` runs the binaries one after another, so the time of the item is the sum of the longest test of each
binary (X-38): a binary with one long test keeps the other cores idle. Here the build names every test binary
(`--message-format=json`), and the binaries run WORKERS at a time, those that took the longest in the last run
first (target/gate/test_seconds.json); a new one first of all. Then the doc tests (`cargo test --doc`).
The output of a binary is printed whole when it ends, under the line `=== <package> <target>  <seconds>`.
Every binary the build names runs once, and one that says no `test result:` fails: none is left out unseen.
"""
import json
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SECONDS = ROOT / "target" / "gate" / "test_seconds.json"
WORKERS = 4
# The tests that assert on a time, by package: each runs alone after the binaries side by side, which would slow it past
# its bound (as TIMED of tools/heavy.py, X-36). One that does not run is a failure, so a rename cannot leave it unseen.
TIMED = {
    "onsa_core --lib": ("the_normalization_is_linear_in_a_wide_literal", "the_normalization_is_linear_in_a_chain_of_fields",
                        "the_verifier_is_linear_in_views"),
    "onsa_sema --lib": ("a_change_leaves_the_bindings_out_of_scope_as_they_are", "a_chain_of_two_sources_does_not_grow"),
    "onsa_syntax --lib": ("a_long_run_of_comment_lines_is_read_in_linear_time",
                          "the_tables_of_the_spaces_and_of_the_lists_agree_with_every_canonical_file"),
}
RESULT = re.compile(rb"(?m)^test result: (\w+)\. (\d+) passed; (\d+) failed;")


def binaries(stdout):
    """{name: the cargo arguments} of the test binaries of the build."""
    out = {}
    for line in stdout.splitlines():
        m = json.loads(line) if line.startswith(b"{") else {}
        if m.get("reason") == "compiler-artifact" and m.get("executable") and m["profile"]["test"]:
            kind, target = m["target"]["kind"], m["target"]["name"]
            pick = ["--test", target] if "test" in kind else ["--bin", target] if "bin" in kind else ["--lib"]
            package = Path(m["manifest_path"]).parent.name
            out[" ".join([package, *pick])] = ["--manifest-path", m["manifest_path"], *pick]
    return out


def last_seconds():
    try:
        return json.loads(SECONDS.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def run(args):
    t0 = time.monotonic()
    r = subprocess.run(["cargo", "test", "--no-fail-fast", *args], cwd=ROOT,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return r, time.monotonic() - t0


def main():
    built = subprocess.run(["cargo", "test", "--workspace", "--no-run", "--message-format=json-render-diagnostics"],
                           cwd=ROOT, stdout=subprocess.PIPE)
    if built.returncode:
        return 1
    jobs, last = binaries(built.stdout), last_seconds()
    if not jobs:
        print("FAIL test: the build named no test binary", flush=True)
        return 1
    order = sorted(jobs, key=lambda n: -last.get(n, float("inf")))
    seconds, failed, ran = {}, [], 0
    side = {n: [*args, "--", *(a for t in TIMED.get(n, ()) for a in ("--skip", t))] for n, args in jobs.items()}
    with ThreadPoolExecutor(WORKERS) as ex:
        todo = {ex.submit(run, side[n]): n for n in order}
        for f in as_completed(todo):
            n, (r, t) = todo[f], f.result()
            seconds[n] = round(t, 1)
            print(f"=== {n}  {t:.1f}s", flush=True)
            sys.stdout.buffer.write(r.stdout)
            sys.stdout.flush()
            said = RESULT.findall(r.stdout)
            ran += sum(int(p) + int(q) for _, p, q in said)
            if r.returncode or not said:
                failed.append(n)
    for n, tests in TIMED.items():
        for test in tests:
            r, t = run([*jobs.get(n, ["--lib"]), "--", test])  # by its name, in the module it is in
            sys.stdout.buffer.write(r.stdout)
            one = [int(p) + int(q) for _, p, q in RESULT.findall(r.stdout)]
            ran += sum(one)
            if r.returncode or one != [1]:
                failed.append(f"{n} {test} ({one} ran)")
    r, t = run(["--workspace", "--doc"])
    print(f"=== doc tests  {t:.1f}s", flush=True)
    sys.stdout.buffer.write(r.stdout)
    if r.returncode:
        failed.append("doc tests")
    SECONDS.parent.mkdir(parents=True, exist_ok=True)
    SECONDS.write_text(json.dumps(seconds, indent=1, sort_keys=True), encoding="utf-8")
    print(f"test: {ran} tests ran in {len(jobs)} binaries, {WORKERS} side by side; "
          + (f"FAIL: {', '.join(sorted(failed))}" if failed else "ok"), flush=True)
    return int(bool(failed))


if __name__ == "__main__":
    sys.exit(main())
