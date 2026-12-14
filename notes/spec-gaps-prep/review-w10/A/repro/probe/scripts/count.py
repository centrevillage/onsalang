import re, sys, os, collections
root = sys.argv[1]
files = []
for d in ["std", "examples", "spec"]:
    for dp, dn, fn in os.walk(os.path.join(root, d)):
        for f in fn:
            if f.endswith(".onsa"): files.append(os.path.join(dp, f))
texts = []
for f in files:
    texts.append(open(f, encoding="utf-8").read())
# spec code blocks
for dp, dn, fn in os.walk(os.path.join(root, "spec")):
    for f in fn:
        if f.endswith(".md"):
            t = open(os.path.join(dp, f), encoding="utf-8").read()
            texts += re.findall(r"```onsa\n(.*?)```", t, re.S)
decl = re.compile(r"\b(fn|flow)\s+([A-Za-z_][A-Za-z0-9_]*)(?:\[[^\]]*\])?\s*\(", re.S)
def params(t, i):
    depth = 0; j = i; buf = ""
    while j < len(t):
        c = t[j]
        if c in "([{": depth += 1
        if c in ")]}":
            if depth == 0: break
            depth -= 1
        buf += c; j += 1
    return buf
hist = collections.Counter(); same = collections.Counter(); kinds = collections.Counter()
big = []
for t in texts:
    for m in decl.finditer(t):
        p = params(t, m.end())
        p = re.sub(r"//[^\n]*", "", p)
        p = re.sub(r"@\w+\([^)]*\)", "", p)
        parts = []
        depth = 0; cur = ""
        for c in p:
            if c in "([{": depth += 1
            if c in ")]}": depth -= 1
            if c == "," and depth == 0: parts.append(cur); cur = ""
            else: cur += c
        if cur.strip(): parts.append(cur)
        parts = [x.strip() for x in parts if x.strip() and x.strip() not in ("self", "inout self", "move self")]
        n = len(parts)
        types = []
        for x in parts:
            if ":" in x:
                ty = x.split(":", 1)[1].strip()
                types.append(re.sub(r"\s+", " ", ty))
        hist[(m.group(1), min(n, 8))] += 1
        c = collections.Counter(types)
        mx = max(c.values()) if c else 0
        if mx >= 2: same[(m.group(1), min(n, 8))] += 1
        if n >= 6: big.append((m.group(1), m.group(2), n))
for k in sorted(hist): print(k, hist[k], "same-type>=2:", same[k])
print("n>=6:", len(big)); print(big[:40])
