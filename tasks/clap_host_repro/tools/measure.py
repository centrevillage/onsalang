"""表を測る。usage: measure.py <OUT> <density|reaper|flags|entry|ftz> [周回の数]
density と reaper の moved は、動かすつまみの数（先頭から）。shaper と shaper_ev の 1 は音量だけで、表は変わらない。
一つの欄は、周回ごとに版を順に回した最小の時間（ns/サンプル）の、周回の間の中央値。出力のビットが版か周回で違えば行の末尾に書く（ftz は比べない）。"""
import subprocess, sys, statistics as st
base, table = sys.argv[1:3]
out = base + "/host"
rounds = int(sys.argv[3]) if len(sys.argv) > 3 else 3
def host(v, p, block, every, moved, mode="-", secs="0.2", reps="61"):
    r = subprocess.run([f"{out}/host", f"{out}/{v}.clap", f"hb.{p}", str(block), str(every), str(moved), mode, secs, reps], capture_output=True, text=True, check=True).stdout.split()
    return float(r[0]), r[3]
def direct(v, p, frames, params, mode):
    r = subprocess.run([f"{out}/direct_{v}", p, str(frames), params, mode, "1", "15"], capture_output=True, text=True, check=True).stdout.split()
    return float(r[0]), r[3]
def host_dir(d, p, block, mode):
    return float(subprocess.run([f"{out}/host", f"{base}/{d}/gen.clap", f"hb.{p}", str(block), "0", "0", mode, "0.2", "61"], capture_output=True, text=True, check=True).stdout.split()[0])
def cells(rows, cols, run, head):
    print(head + "\t" + "\t".join(map(str, cols)))
    acc = {}
    for _ in range(rounds):
        for r in rows:
            for c in cols:
                acc.setdefault((r, c), []).append(run(r, c))
    for r in rows:
        hs = {x[1] for c in cols for x in acc[r, c]}
        print("\t".join(map(str, r)) + "\t" + "\t".join("%.2f" % st.median(x[0] for x in acc[r, c]) for c in cols) + ("" if len(hs) == 1 else "\tHASHES DIFFER"))
if table == "density":
    rows = [(p, m, e) for p, m in (("lp1", 1), ("gain", 1), ("eq", 1), ("eq", 12), ("synth", 1), ("synth", 8), ("verb", 1), ("shaper", 1), ("shaper", 2)) for e in (0, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1)]
    cells(rows, ["gen", "bare", "each"], lambda r, v: host(v, r[0], 512, r[2], r[1]), "plugin\tmoved\tevery")
elif table == "flags":
    rows = [(p, b, e, m) for p in ("lp1", "gain", "eq", "synth", "verb") for b, e in ((32, 0), (64, 0), (128, 0), (512, 0), (512, 64), (512, 32)) for m in ("-", "c")]
    cells(rows, ["gen", "noflag"], lambda r, v: host(v, r[0], r[1], r[2], 1, r[3]), "plugin\tblock\tevery\tmode")
elif table == "entry":
    rows = [(p, k, q, m) for p in ("lp1", "gain", "eq") for k in (1, 2, 4, 8, 16, 64) for q in ("null", "same") for m in ("-", "c")]
    cells(rows, ["gen", "noflag", "nojmp", "bare"], lambda r, v: direct(v, *r), "plugin\tframes\tparams\tmode")
elif table == "reaper":
    rows = [(p, m, b, k) for p, m in (("lp1", 1), ("gain", 1), ("eq", 1), ("eq", 12), ("synth", 1), ("synth", 8), ("verb", 1), ("verb", 5), ("shaper", 1), ("shaper", 2), ("shaper_ev", 1), ("shaper_ev", 2)) for b in (64, 128, 512) for k in ("none", "moving")]
    cells(rows, ["gen", "bare", "each"], lambda r, v: host(v, r[0], r[2], int(r[3] == "moving"), r[1], "r"), "plugin\tmoved\tblock\tautomation")
elif table == "ftz":
    rows = [(p, b, s) for p in ("lp1", "eq", "verb") for b in (64, 512) for s in ("-", "s")]
    cells(rows, ["host", "ftz"], lambda r, v: (host_dir(v, r[0], r[1], r[2]), ""), "plugin\tblock\tmode")
