#!/bin/sh
# 生成 C を手で直した版ごとに bench を組む。
#   GEN=<onsa build --target host の出力> OUT=<出力先> sh build.sh
# OUT の下に、版（gen, b, ev, all, over, fill, overfill）ごと・フラグ（o2, o3）ごとの bench_<版>_<フラグ> ができる。
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
GEN=${GEN:-$HERE/../target/host}
OUT=${OUT:-/tmp/reprobench}
CC=${CC:-gcc}
mkdir -p "$OUT/src"
for v in gen b ev all over fill overfill; do
  case $v in
    gen) f="" ;; b) f="--b" ;; ev) f="--ev" ;; all) f="--b --ev" ;;
    over) f="--over" ;; fill) f="--fill" ;; overfill) f="--over --fill" ;;
  esac
  if [ -z "$f" ]; then cp "$GEN/repro_repro.c" "$OUT/src/repro_repro_$v.c"; else python3 -B -I "$HERE/../tools/variants.py" $f "$GEN/repro_repro.c" "$OUT/src/repro_repro_$v.c"; fi
  for o in o2 o3; do
    case $o in o2) opt="-O2" ;; o3) opt="-O3 -march=native" ;; esac
    flags="-std=c11 -Wall -Wextra $opt -ffp-contract=off -fno-fast-math -g"
    $CC $flags -I"$GEN" -I"$HERE" -c "$OUT/src/repro_repro_$v.c" -o "$OUT/src/repro_repro_${v}_$o.o"
    $CC $flags -I"$GEN" -I"$HERE" -c "$HERE/ref.c" -o "$OUT/src/ref_$o.o"
    $CC $flags -I"$GEN" -I"$HERE" -c "$HERE/bench.c" -o "$OUT/src/bench_$o.o"
    $CC "$OUT/src/bench_$o.o" "$OUT/src/ref_$o.o" "$OUT/src/repro_repro_${v}_$o.o" -lm -o "$OUT/bench_${v}_$o"
  done
done
echo "built in $OUT"
