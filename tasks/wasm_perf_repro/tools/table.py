"""raw/<頭>.<版>.<周>.txt を読み、版ごとに全ての周の最小（ns/フレーム）と周の間の揺れを出す。
   table.py <raw> <基準> <版>...   版は raw のファイル名の頭（例 chrome.onsa）"""
import sys, glob, re, statistics as st, math
raw, base, *vs = sys.argv[1:]
def load(v):
    d = {}
    for f in glob.glob(f"{raw}/{v}.*.txt"):
        if not re.fullmatch(re.escape(v) + r"\.\d+\.txt", f.split("/")[-1]): continue
        for l in open(f):
            n, h, a, m = l.split(); d.setdefault(n, []).append(float(a))
    return d
D = {v: load(v) for v in [base, *vs]}
names = [n for n in D[base]]
print("| flow | " + " | ".join([base + " ns"] + vs) + " |"); print("|---" * (len(vs) + 2) + "|")
R = {v: [] for v in vs}
for n in names:
    b = min(D[base][n]); row = [f"{b:.2f}"]
    for v in vs:
        if n in D[v]: r = min(D[v][n]) / b; R[v].append(r); row.append(f"{r:.2f}")
        else: row.append("-")
    print(f"| {n} | " + " | ".join(row) + " |")
q = lambda x, p: sorted(x)[min(len(x) - 1, int(p * len(x)))]
for lab, f in [("幾何平均", lambda x: math.exp(st.mean(map(math.log, x)))), ("中央値", st.median), ("9割の点", lambda x: q(x, .9))]:
    print(f"| **{lab}** |  | " + " | ".join(f"{f(R[v]):.2f}" for v in vs) + " |")
for v in D:
    s = [max(x) / min(x) for x in D[v].values() if len(x) > 1]
    if s: print(f"揺れ {v}: 周の最大/最小 中央値 {st.median(s):.3f} 9割 {q(s,.9):.3f}")
