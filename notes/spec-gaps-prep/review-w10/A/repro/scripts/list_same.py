import re, sys, os, collections
root = sys.argv[1]
srcs = []
for d in ["std", "examples", "spec"]:
    for dp, dn, fn in os.walk(os.path.join(root, d)):
        for f in fn:
            p = os.path.join(dp, f)
            if f.endswith(".onsa"):
                srcs.append((os.path.relpath(p, root), open(p, encoding="utf-8").read()))
            elif f.endswith(".md") and d == "spec":
                t = open(p, encoding="utf-8").read()
                for k, b in enumerate(re.findall(r"```onsa\n(.*?)```", t, re.S)):
                    srcs.append((os.path.relpath(p, root) + "#" + str(k), b))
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
rows = []
for name, t in srcs:
    for m in decl.finditer(t):
        p = params(t, m.end())
        p = re.sub(r"//[^\n]*", "", p)
        p = re.sub(r"@\w+\([^)]*\)", "", p)
        parts = []; depth = 0; cur = ""
        for c in p:
            if c in "([{": depth += 1
            if c in ")]}": depth -= 1
            if c == "," and depth == 0: parts.append(cur); cur = ""
            else: cur += c
        if cur.strip(): parts.append(cur)
        parts = [re.sub(r"\s+", " ", x.strip()) for x in parts if x.strip() and x.strip() not in ("self", "inout self", "move self")]
        types = [x.split(":", 1)[1].strip() for x in parts if ":" in x]
        c = collections.Counter(types)
        mx = max(c.values()) if c else 0
        if len(parts) >= 2:
            rows.append((m.group(1), m.group(2), len(parts), mx, name, ", ".join(parts)))
src_kind = collections.Counter()
for r in sorted(rows):
    if r[3] >= 2:
        top = r[4].split("/")[0]
        src_kind[(r[0], top)] += 1
        print(f"{r[0]:4} {r[1]:18} n={r[2]} same={r[3]} {r[4]:38} ({r[5][:110]})")
print(src_kind)
print("total >=2:", collections.Counter((r[0]) for r in rows))
