#!/usr/bin/env python3
"""生成した C を組み、公開の入口（init・reset・process）ごとに、一番深い道のスタックを出す。
使い方: python3 -I stack.py <prefix> <host の出力の場所> [<mcu の出力の場所>]
数え方: コンパイラの -fstack-usage が関数ごとに出すバイト数を、目的コードの呼び出しをたどって足し、
一番大きい道を取る。libc（memcpy など）の中と、割り込みの分は数えない。"""
import glob, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
prefix, host = sys.argv[1], sys.argv[2]
mcu = sys.argv[3] if len(sys.argv) > 3 else None
STUB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "stub")
T = ["--target=thumbv7em-none-eabihf", "-mcpu=cortex-m7", "-mfpu=fpv5-sp-d16", "-mfloat-abi=hard", "-ffreestanding", "-DONSA_NO_TLS", "-isystem", STUB]
CONFIGS = [("gcc x64 -O2", ["gcc-13", "-O2"], host), ("clang x64 -O2", ["clang-18", "-O2"], host)]
if mcu:
    CONFIGS += [("clang M7 -O2", ["clang-18", "-O2"] + T, mcu), ("clang M7 -Os", ["clang-18", "-Os"] + T, mcu)]
if os.environ.get("ONLY"):
    CONFIGS = [c for c in CONFIGS if os.environ["ONLY"] in c[0]]

def one(cfg):
    name, cc, d = cfg
    w = tempfile.mkdtemp()
    frames, calls = {}, {}
    for c in sorted(glob.glob(os.path.abspath(d) + "/*.c")):
        o = os.path.join(w, os.path.basename(c)[:-2] + ".o")
        r = subprocess.run([*cc, "-std=c11", "-ffp-contract=off", "-fno-fast-math", "-w", "-fstack-usage", "-I", os.path.abspath(d), "-c", c, "-o", o], cwd=w, capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"{name}: {r.stderr[:2000]}")
        for line in open(o[:-2] + ".su"):
            where, size, _ = line.rstrip("\n").split("\t")
            f = where.split(":")[-1].split(".")[0]  # .isra・.constprop の写しは元の名にまとめる
            frames[f] = max(frames.get(f, 0), int(size))
        out = subprocess.run(["llvm-objdump-18", "-dr", "--no-show-raw-insn", o], capture_output=True, text=True).stdout
        at = None
        for line in out.splitlines():
            if m := re.match(r"[0-9a-f]+ <(.+)>:$", line):
                at = m[1]; calls.setdefault(at, set())
            elif at:
                for m in re.finditer(r"<([A-Za-z_][\w.]*)(?:\+0x[0-9a-f]+)?>|R_\w+\s+([A-Za-z_][\w.]*)", line):
                    g = m[1] or m[2]
                    if g != at: calls[at].add(g)
    memo = {}
    def depth(f, seen=()):
        if f in memo: return memo[f]
        if f in seen: return (0, ())
        best = max((depth(g, seen + (f,)) for g in calls.get(f, ()) if g in calls), default=(0, ()))
        memo[f] = (frames.get(f.split(".")[0], 0) + best[0], (f,) + best[1])
        return memo[f]
    return name, {f: depth(f) for f in frames if f.startswith(prefix)}

with ThreadPoolExecutor(4) as ex:
    cols = list(ex.map(one, CONFIGS))
rows = sorted({f for _, d in cols for f in d if re.search(r"_(init|reset|process)$", f) or os.environ.get("ALL")})
print("| 入口 | " + " | ".join(n for n, _ in cols) + " |\n|---|" + "---:|" * len(cols))
least = int(os.environ.get("LEAST", "0"))
for f in rows:
    v = [d.get(f, (0, ()))[0] for _, d in cols]
    if max(v) >= least:
        print(f"| `{f}` | " + " | ".join(f"{x:,}" for x in v) + " |")
