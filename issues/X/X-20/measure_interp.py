"""measure_interp.py: the time of the interpreter (`onsa test`) on the inputs of interp/ (X-20, W9-11 E3c).

  measure_interp.py [--rounds N] BIN [BIN2...]

BIN is an `onsa` (release). The binaries run in turn, the order turned round from round to round. A line
gives the seconds of an input, the least of N rounds (default 5) less the least of `empty.onsa` (the process
and the check of std), and the ratio of each other binary to the first; the last line, the geometric mean of
the ratios. With two binaries it takes about 30 seconds. Not part of the gate.
"""
import argparse
import math
import subprocess
import time
from pathlib import Path

INPUTS = Path(__file__).resolve().parent / "interp"


def seconds(binary, path):
    start = time.perf_counter()
    subprocess.run([binary, "test", path], stdout=subprocess.DEVNULL, check=True)
    return time.perf_counter() - start


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--rounds", type=int, default=5)
    ap.add_argument("binaries", nargs="+", metavar="BIN")
    args = ap.parse_args()
    paths = sorted(INPUTS.glob("*.onsa"))
    order = list(enumerate(args.binaries))
    least = {}
    for r in range(args.rounds):
        for p in paths:
            for i, b in order if r % 2 == 0 else reversed(order):
                least[i, p.stem] = min(seconds(b, p), least.get((i, p.stem), math.inf))
    ratios = {i: [] for i, _ in order[1:]}
    for p in paths:
        if p.stem == "empty":
            continue
        net = [least[i, p.stem] - least[i, "empty"] for i, _ in order]
        for i in ratios:
            ratios[i].append(net[i] / net[0])
        print(f"{p.stem:<15}", *(f"{t:7.3f}" for t in net), *(f"{rs[-1]:6.2f}" for rs in ratios.values()))
    for i, rs in ratios.items():
        print(f"geometric mean of {args.binaries[i]}: {math.exp(sum(map(math.log, rs)) / len(rs)):.3f}")


if __name__ == "__main__":
    main()
