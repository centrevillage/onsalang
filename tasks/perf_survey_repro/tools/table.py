"""bench/run.sh の出力から、例と版ごとの「生成 / 手書き（比）」の表を作る（各周の中央値の中央値）。
   python3 -B tools/table.py <run.sh の出力> [例,例,...]"""
import collections, statistics as st, sys
T = collections.defaultdict(lambda: ([], []))
ok, vs, ks = {}, [], []
for line in open(sys.argv[1]):
    r, v, b, k, g, h, m = line.split()[:7]
    T[(v, b, k)][0].append(float(g)); T[(v, b, k)][1].append(float(h))
    ok[(v, b, k)] = ok.get((v, b, k), True) and m == "same"
    vs.append(v) if v not in vs else None
    ks.append(k) if k not in ks else None
if len(sys.argv) > 2:
    ks = [k for k in sys.argv[2].split(",") if k in ks]
bins = ["bench.gcc-13.O2", "bench.gcc-13.O3", "bench.clang-18.O2", "bench.clang-18.O3"]
print("| 例 | 版 | " + " | ".join(b[6:] for b in bins) + " |")
print("|---|---|" + "---|" * len(bins))
for k in ks:
    for v in vs:
        if not any((v, b, k) in T for b in bins):
            continue
        cells = []
        for b in bins:
            if (v, b, k) not in T:
                cells.append(""); continue
            g, h = st.median(T[(v, b, k)][0]), st.median(T[(v, b, k)][1])
            cells.append(f"{g:.2f} / {h:.2f} ({g / h:.2f})" + ("" if ok[(v, b, k)] else " DIFF"))
        print(f"| {k} | {v} | " + " | ".join(cells) + " |")