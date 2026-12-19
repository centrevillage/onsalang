"""Run every ignored heavy test once: those of flow_ref, of onsa_cli and the rest side by side (cargo runs the binaries of
one command in turn), then compare how many ran with the list.

The heavy tests of flow_ref are in `twin_*` modules, and no other heavy test has `twin_` in its name: one that breaks
this runs twice or never, and the count says so.
"""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

COUNTS = re.compile(rb"(?m)^test result: \w+\. (\d+) passed; (\d+) failed;")


def run(args):
    return subprocess.run(["cargo", "test", "--no-fail-fast", *args],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def main():
    if subprocess.run(["cargo", "test", "--workspace", "--no-run"]).returncode:
        return 1
    tests = ["--", "--ignored", "heavy_"]
    flow = ["-p", "onsa_tests", "--test", "flow_ref", *tests]
    cli = ["-p", "onsa_cli", *tests]
    rest = ["--workspace", "--exclude", "onsa_cli", *tests, "--skip", "twin_"]
    failed, ran = False, 0
    with ThreadPoolExecutor(4) as ex:
        listed = ex.submit(run, ["--workspace", *tests, "--list"])
        for r in ex.map(run, (flow, cli, rest)):
            sys.stdout.buffer.write(r.stdout)
            if r.returncode or not re.search(rb"(?m)^test result: ok\. [1-9]\d* passed;", r.stdout):
                failed = True
            ran += sum(int(p) + int(f) for p, f in COUNTS.findall(r.stdout))
    wanted = len(re.findall(rb"(?m): test$", listed.result().stdout))
    sys.stdout.flush()
    print(f"heavy: {ran} tests ran, {wanted} are listed", flush=True)
    if listed.result().returncode or ran != wanted:
        print("FAIL heavy: a test ran twice or never (the split of this tool: its docstring)")
        failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
