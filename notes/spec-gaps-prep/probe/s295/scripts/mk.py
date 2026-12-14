import sys, os, re, subprocess, pathlib
O = "/home/user/onsalang/target/release/onsa"
out = pathlib.Path(sys.argv[1])
files = [l.strip() for l in open(sys.argv[2]) if l.strip()]
ok = fail = 0
for f in files:
    lines = open(f).read().split("\n")
    if not lines or lines[0].strip() != "// onsa.toml":
        continue
    toml = []
    for l in lines[1:]:
        if not l.startswith("//"):
            break
        toml.append(l[3:] if l.startswith("// ") else l[2:])
    text = "\n".join(toml)
    # drop [test] tables
    text = re.sub(r"(?ms)^\[\[?test[^\n]*\n(?:(?!^\[).*\n?)*", "", text)
    if "[package]" not in text:
        continue
    targets = re.findall(r"^\[targets\.([a-z0-9_]+)\]\n((?:(?!^\[).*\n?)*)", text, re.M)
    name = pathlib.Path(f).stem
    d = out / name
    (d / "src").mkdir(parents=True, exist_ok=True)
    (d / "onsa.toml").write_text(text)
    (d / "src" / "main.onsa").write_text(open(f).read())
    for t, body in targets:
        if ('lang = "c"' in body or 'kind = "staticlib"' in body) and 'kind = "source"' in body or ('kind = "staticlib"' in body and '"host"' in body):
            r = subprocess.run([O, "build", "--target", t, "--out", str(d / "out" / t)], cwd=d, capture_output=True, timeout=120)
            if r.returncode == 0:
                ok += 1
            else:
                fail += 1
print("built", ok, "failed", fail)
