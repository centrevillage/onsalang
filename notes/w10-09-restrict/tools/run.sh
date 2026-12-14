#!/bin/sh
# restrict probe: build every variant with each compiler/level and run them interleaved.
# usage: run.sh <gen dir: onsa_sing.c and its headers> <variants dir> <out dir> [rounds]
set -eu
GEN=$1; VAR=$2; OUT=$3; ROUNDS=${4:-3}
mkdir -p "$OUT/bin"
TOOLS=$(cd "$(dirname "$0")" && pwd)
CFLAGS="-std=c11 -ffp-contract=off -fno-fast-math -march=x86-64"
for cc in gcc-13 clang-18; do for opt in O2 O3; do for inl in inline noinline; do for v in A B B2 C D D2; do
  attr=""; [ $inl = noinline ] && attr="-DNOINLINE_TRACT"
  $cc $CFLAGS -$opt -I"$GEN" -I"$VAR" $attr -DVARIANT="\"sing_$v.c\"" "$TOOLS/bench.c" -lm -o "$OUT/bin/$cc.$opt.$inl.$v"
done; done; done; done
: > "$OUT/raw.txt"
for r in $(seq 1 "$ROUNDS"); do
  for b in "$OUT"/bin/*; do
    n=$(basename "$b"); taskset -c 1 "$b" | while read k v; do echo "$r $n $k $v"; done >> "$OUT/raw.txt"
  done
done
# instructions per sample in the tract part (deterministic; callgrind counts inside bench_tract)
: > "$OUT/icount.txt"
for b in "$OUT"/bin/*; do
  n=$(basename "$b")
  valgrind --tool=callgrind --toggle-collect=bench_tract --callgrind-out-file="$OUT/cg.tmp" "$b" 20000 >/dev/null 2>"$OUT/cg.log"
  ir=$(grep '^summary:' "$OUT/cg.tmp" | awk '{print $2}')
  echo "$n $ir" >> "$OUT/icount.txt"
done
rm -f "$OUT/cg.tmp" "$OUT/cg.log"
