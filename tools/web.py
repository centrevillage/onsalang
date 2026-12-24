"""Build the web compiler, check its requests, then compare with the local compiler (M7-01)."""
import os
import subprocess
import sys

import fuzz
import repo


def main():
    root = repo.ROOT
    scripts = root / "crates/onsa_tests/tests/web"
    os.environ["CARGO_BUILD_JOBS"] = "4"
    if subprocess.run(["cargo", "web"], cwd=root).returncode:
        return 1
    target = fuzz.target_directory(root)
    if target is None:
        print("web: cannot find the target directory (cargo metadata)", file=sys.stderr)
        return 1
    wasm = target / "wasm32-unknown-unknown/web/onsa_web.wasm"
    # Below the 984 KiB that an engine gives a request, so that the watch on deep sources comes first (M7-01 U3).
    small = ["--no-liftoff", "--stack-size=900"]
    if subprocess.run(["node", *small, scripts / "web.mjs", wasm], cwd=root).returncode:
        return 1
    if not fuzz.build(root):
        return 1
    if subprocess.run(["node", scripts / "same.mjs", wasm, target / "debug/onsa"], cwd=root).returncode:
        return 1
    return subprocess.run(["node", scripts / "chrome.mjs", wasm], cwd=root).returncode


if __name__ == "__main__":
    sys.exit(main())
