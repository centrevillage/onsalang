"""python3 kick.py <onsa>: the largest step between two samples of a kick started again at 32 places of the grid,
and its largest difference from the first kick (slid by 0 to 31 samples, the least of them)."""

import ctypes as C
import pathlib
import subprocess
import sys
import tempfile

LEN, WINDOW = 1100, 256
HERE = pathlib.Path(__file__).parent


def run(lib, flow, at):
    buf = C.create_string_buffer(1 << 14)
    state = C.c_void_p((C.addressof(buf) + 63) & ~63)
    getattr(lib, f"b_{flow}_init")(state, None, C.c_float(48000.0))
    out, hits = (C.c_float * LEN)(), (C.c_bool * LEN)(*[i == at for i in range(LEN)])
    assert getattr(lib, f"b_{flow}_process")(state, hits, out, LEN) == 0
    return list(out)


def step(v):
    return max(abs(a - b) for a, b in zip(v[1:], v))


def far(v, first):
    slid = lambda a, b: max(abs(x - y) for x, y in zip(a[:WINDOW], b))
    return min(min(slid(v[k:], first), slid(v, first[k:])) for k in range(32))


with tempfile.TemporaryDirectory() as tmp:
    subprocess.run([sys.argv[1], "build", "--target", "host", HERE, "--out", tmp], check=True, stdout=subprocess.DEVNULL)
    subprocess.run(["gcc", "-w", "-O2", "-std=c11", "-shared", "-fPIC", "-o", f"{tmp}/l.so", f"{tmp}/b_b.c", "-lm"], check=True)
    lib = C.CDLL(f"{tmp}/l.so")
    print("flow  step   (first)  far from the first")
    for flow in ("v0", "v1", "v2"):
        first = run(lib, flow, -1)
        kicks = [run(lib, flow, at)[at : at + WINDOW + 32] for at in range(704, 736)]
        steps, fars = max(step(v[:WINDOW]) for v in kicks), max(far(v, first) for v in kicks)
        print(f"{flow}    {steps:.3f}  ({step(first[:WINDOW]):.3f})  {fars:.3f}")
