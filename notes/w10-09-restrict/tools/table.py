"""Summarize a run: raw.txt (timings) and icount.txt (instructions in bench_tract) as markdown tables.
usage: table.py <out dir>"""
import sys, statistics, collections, pathlib
out = pathlib.Path(sys.argv[1])
d = collections.defaultdict(list)
for line in open(out / "raw.txt"):
    r, name, k, v = line.split()
    if k != "checksum":
        d[(name, k)].append(float(v))
ic = {l.split()[0]: int(l.split()[1]) for l in open(out / "icount.txt")}
VS = ["A", "B", "B2", "C", "D", "D2"]
ROWS = [(cc, o, i) for cc in ("gcc-13", "clang-18") for o in ("O2", "O3") for i in ("inline", "noinline")]
def table(title, cell):
    print(f"\n#### {title}\n")
    print("| compiler | opt | tract_step | " + " | ".join(VS) + " |")
    print("|---|---|---|" + "---|" * len(VS))
    for cc, o, i in ROWS:
        print(f"| {cc} | -{o} | {i} | " + " | ".join(cell(f"{cc}.{o}.{i}.{v}") for v in VS) + " |")
table("管の部分の命令数（1 サンプルあたり、callgrind、決定的）", lambda n: f"{ic[n] / 20000:.0f}")
table("管の部分の時間の最小（ns/サンプル、全ての回の最小）", lambda n: f"{min(d[(n, 'tract_min')]):.0f}")
table("管の部分の時間の中央値（ns/サンプル、各回の中央値の中央値）", lambda n: f"{statistics.median(d[(n, 'tract')]):.0f}")
table("声全体の時間の中央値（ns/サンプル、sing_kl_process を 64 フレームずつ）", lambda n: f"{statistics.median(d[(n, 'voice')]):.0f}")
