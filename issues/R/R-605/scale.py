# R-605 の再現: 一つの `const` の配列に N 個の定数を並べたパッケージを作り、`onsa check` の壁時計を測る。
# python3 issues/R/R-605/scale.py <onsa> <種類> [--split K] N...
#   種類: neg（負の F32）、pos（正の F32）、mixed（正負が交互の F32）、negint（負の I32）、posint（正の I32）
#   --split K: 同じ N 個を K 個の配列に分ける
import os, subprocess, sys, tempfile, time

onsa, kind, rest = sys.argv[1], sys.argv[2], sys.argv[3:]
split = 1
if rest[:1] == ["--split"]:
    split, rest = int(rest[1]), rest[2:]


def value(i):
    v = 0.25 + (i % 1000) / 1000.0
    k = i % 1000 + 1
    return {
        "neg": f"-{v:.6f}",
        "pos": f"{v:.6f}",
        "mixed": f"-{v:.6f}" if i % 2 else f"{v:.6f}",
        "negint": f"-{k}",
        "posint": f"{k}",
    }[kind]


ty = "I32" if kind.endswith("int") else "F32"
for n in map(int, rest):
    m = n // split
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "onsa.toml"), "w") as f:
            f.write('[package]\nname = "c"\nedition = "2026"\n')
        with open(os.path.join(d, "main.onsa"), "w") as f:
            for j in range(split):
                vals = [value(i) for i in range(m)]
                rows = [", ".join(vals[i : i + 8]) for i in range(0, m, 8)]
                f.write(f"pub const T{j}: [{ty}; {m}] = [\n  " + ",\n  ".join(rows) + "\n]\n")
        ts = []
        for _ in range(3):
            t = time.time()
            r = subprocess.run([onsa, "check"], cwd=d, capture_output=True, text=True, timeout=300)
            ts.append(time.time() - t)
        print(kind, n, f"split={split}", r.returncode, "%.3fs" % sorted(ts)[1], flush=True)
