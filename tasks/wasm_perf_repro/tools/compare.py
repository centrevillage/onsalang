"""版どうしを同じ器で交互に測り、C との比と、版の間で動いた例を出す。先に setup.sh。
   compare.py <周の数> <名前=.wasm の場所>...   初めの版が基準。周ごとに順を混ぜ、負荷が 3 を超える間は待つ。
   --noinl  Node の自動の展開を切った測りも並べる（同じ .wasm の他の関数に速さが依るかを見る）
   --jsc    WebKit の jsc でも測る（PATH に無ければ macOS の決まった場所）
   出力の全てのハッシュが C と合わなければ 1 で終わる。値は ns/フレームの、周の最小の中央値。"""
import math, os, random, shutil, statistics as st, subprocess, sys, time

K = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
O = os.environ.get("OUT") or K + "/out"
JSC = shutil.which("jsc") or "/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc"
flags = {a for a in sys.argv[1:] if a.startswith("--")}
rounds, *vs = [a for a in sys.argv[1:] if a not in flags] or [""]
vs = [v.split("=", 1) for v in vs]
if not vs or not rounds.isdigit() or flags - {"--noinl", "--jsc"} or any(len(v) != 2 for v in vs):
    sys.exit(__doc__)

bench = sorted(f for f in os.listdir(O + "/bin") if f.startswith("bench.") and f.endswith(".soft"))[0]
runs = {"C": [f"{O}/bin/{bench}", O + "/cases.bin", "128", "5"]}
engines = ["node"] + [f[2:] for f in ("--noinl", "--jsc") if f in flags]
for name, d in vs:
    d = os.path.abspath(d)
    for e in engines:
        runs[f"{e}:{name}"] = (
            [JSC, K + "/tools/core.js", K + "/tools/jsc.js", "--", O, d, "128", "5"] if e == "jsc"
            else ["node", *(["--no-wasm-inlining"] if e == "noinl" else []), K + "/tools/node.js", O, d, "128", "5"])

ns, bits = {r: {} for r in runs}, {}
for k in range(int(rounds)):
    order = list(runs)
    random.shuffle(order)
    for r in order:
        while os.getloadavg()[0] > 3:
            time.sleep(5)
        for line in subprocess.run(runs[r], check=True, capture_output=True, text=True).stdout.splitlines():
            flow, h, low, _ = line.split()
            ns[r].setdefault(flow, []).append(float(low))
            bits.setdefault(flow, set()).add(h)
    print(f"round {k}", file=sys.stderr)

flows = list(ns["C"])
bad = [f for f in flows if len(bits[f]) != 1 or any(f not in ns[r] for r in runs)]
mid = {r: {f: st.median(ns[r][f]) for f in flows if f in ns[r]} for r in runs}
if bad:
    sys.exit(f"出力が違うか、欠けた例: {' '.join(bad)}")
print("| flow | " + " | ".join(runs) + " |\n|" + "---|" * (len(runs) + 1))
for f in flows:
    print(f"| {f} | " + " | ".join(f"{mid[r][f]:.2f}" for r in runs) + " |")
mean = lambda a, b: math.exp(st.mean(math.log(mid[a][f] / mid[b][f]) for f in flows))
print("| **C との比（幾何平均）** | " + " | ".join(f"{mean(r, 'C'):.3f}" for r in runs) + " |\n")

def moved(a, b):
    for word, hit in (("遅い", lambda x: x > 1.05), ("速い", lambda x: x < 0.95)):
        xs = sorted((f for f in flows if hit(mid[b][f] / mid[a][f])), key=lambda f: mid[b][f] / mid[a][f])
        print(f"- {a} より {b} が 5 % を超えて{word}: " + (", ".join(f"{f} {mid[a][f]:.2f} → {mid[b][f]:.2f}" for f in xs) or "無し"))

for e in engines:
    for name, _ in vs[1:]:
        moved(f"{e}:{vs[0][0]}", f"{e}:{name}")
if "noinl" in engines:
    for name, _ in vs:
        moved(f"node:{name}", f"noinl:{name}")
