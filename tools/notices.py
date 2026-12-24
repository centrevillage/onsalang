#!/usr/bin/env python3
"""Write THIRD-PARTY-NOTICES.txt for the CLI and web compiler (S-1508).

Run python3 -B tools/notices.py after changing dependencies or the fixed
notices. With --check, show differences and exit 1 instead of writing.
"""
import argparse
import difflib
import json
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import repo  # noqa: E402

OUTPUT = "THIRD-PARTY-NOTICES.txt"
FIXED = {
    "std/math/NOTICE": "musl and Arm Optimized Routines",
    "runtime/third_party/clap/LICENSE": "CLAP headers",
    "tools/rust-library.txt": "Rust standard library",
}
TARGETS = (("onsa_cli", "all"), ("onsa_web", "wasm32-unknown-unknown"))


def cargo(root, *args):
    return subprocess.check_output(["cargo", *args, "--offline", "--locked"], cwd=root, encoding="utf-8")


def dependencies(root):
    """Resolve each name and version from cargo tree to one package in cargo metadata."""
    meta = json.loads(cargo(root, "metadata", "--format-version", "1"))
    packages = {}
    for p in meta["packages"]:
        key = (p["name"], p["version"])
        packages.setdefault(key, []).append(p)
    linked = {}
    for member, target in TARGETS:
        tree = cargo(root, "tree", "-p", member, "--target", target, "-e", "normal,no-proc-macro", "--prefix", "none")
        external = {}
        for line in tree.splitlines():
            name, version, *_ = line.split()
            key = (name, version.removeprefix("v"))
            matches = packages.get(key, [])
            if len(matches) != 1:
                raise ValueError(f"{line}: expected one package in cargo metadata, found {len(matches)}")
            package = matches[0]
            if package["id"] not in meta["workspace_members"]:
                external[key] = package
        if not external:
            raise ValueError(f"{member}: no external dependencies found")
        linked.update(external)
    return [linked[key] for key in sorted(linked)]


def crate_notice(package):
    name, version, url = package["name"], package["version"], package["repository"]
    if not url:
        raise ValueError(f"{name} {version}: missing repository")
    # The linked crates all offer MIT. Stop for review if this changes.
    terms = package["license"] or ""
    if "MIT" not in terms.replace("/", " OR ").split(" OR "):
        raise ValueError(f"{name} {version}: check license {terms!r}")
    folder = Path(package["manifest_path"]).parent
    for filename in ("LICENSE-MIT", "license-mit", "LICENSE"):
        path = folder / filename
        if path.is_file():
            return f"{name} {version} {url}\n\n".encode() + read_notice(path)
    raise ValueError(f"{folder}: missing MIT license file")


def read_notice(path):
    data = path.read_bytes()
    if not data.strip():
        raise ValueError(f"{path}: empty notice")
    return data


def generate(root):
    sections = [f"{name} {rel}\n\n".encode() + read_notice(root / rel) for rel, name in FIXED.items()]
    sections.extend(crate_notice(p) for p in dependencies(root))
    return b"\n\n".join(sections)


def main(argv=None, root=repo.ROOT):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    try:
        data = generate(root)
        path = root / OUTPUT
        if not args.check:
            path.write_bytes(data)
            return 0
        old = path.read_bytes()
        if old != data:
            for line in difflib.unified_diff(old.decode().splitlines(keepends=True), data.decode().splitlines(keepends=True),
                                             fromfile=OUTPUT, tofile=OUTPUT + " (regenerated)"):
                print(line, end="" if line.endswith("\n") else "\n\\ No newline at end of file\n")
            return 1
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"notices: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
