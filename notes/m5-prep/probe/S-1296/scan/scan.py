import os, subprocess, sys, re, collections, json
BIN = "/tmp/s1296target/release/onsa"
root = "/home/user/onsalang"
files = [l.strip() for l in open("/tmp/s1296_files.txt") if l.strip()]
def pkg_root(path):
    d = os.path.dirname(os.path.join(root, path))
    while d.startswith(root + "/tests") or d.startswith(root + "/examples"):
        if os.path.exists(os.path.join(d, "onsa.toml")):
            return d
        d = os.path.dirname(d)
    return None
results = []   # (file, line, type, status)
seen = set()
for f in files:
    full = os.path.join(root, f)
    src = open(full, encoding="utf-8").read()
    data = src.encode("utf-8")
    pr = pkg_root(f)
    target = pr if pr else full
    if (target, f) in seen: continue
    seen.add((target, f))
    p = subprocess.run([BIN, "check", target], capture_output=True, text=True, cwd=root)
    found = []
    for line in p.stderr.splitlines():
        if line.startswith("S1296Z\t"):
            _, fid, s, e, ty = line.split("\t")
            s, e = int(s), int(e)
            seg = data[s:e].decode("utf-8", "replace") if e <= len(data) else ""
            if "zeroed" in seg:
                ln = data[:s].count(b"\n") + 1
                found.append((ln, ty))
    # count zeroed occurrences (code, not in comments) in the file
    occ = []
    for i, l in enumerate(src.splitlines(), 1):
        code = l.split("//")[0]
        if re.search(r"\bzeroed\b", code):
            occ.append(i)
    errs = len(re.findall(r"error\[E\d+\]", p.stderr))
    results.append({"file": f, "found": sorted(set(found)), "occ": occ, "errors": errs, "pkg": bool(pr)})
json.dump(results, open("/tmp/s1296_scan.json", "w"), indent=0)
