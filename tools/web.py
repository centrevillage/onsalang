"""Build the web compiler, check its requests, then compare with the local compiler (M7-01)."""
import argparse
import os
import subprocess
import sys
from pathlib import Path

import fuzz
import repo


def main(argv=None):
    argparse.ArgumentParser(description=(
        "cargo web で Web 版をビルドし、絶対経路の混入を調べ、Node で要求の検査と手元のコンパイラとの比較を行い、"
        "Chrome で動作を確かめる（全体で約 1 分）。"
    )).parse_args(argv)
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
    # Setting both RUSTC and RUSTC_WRAPPER can bypass the remapping script (R-663).
    data = wasm.read_bytes()
    homes = [Path(os.environ[k]) for k in ("CARGO_HOME", "RUSTUP_HOME") if os.environ.get(k)]
    for path in (root, Path.home(), *homes):
        path = root / path
        if os.fsencode(path) in data or os.fsencode(path.resolve()) in data:
            print(f"web: absolute path in {wasm}: {path}", file=sys.stderr)
            return 1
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
