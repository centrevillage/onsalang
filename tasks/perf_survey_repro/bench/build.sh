#!/bin/sh
# survey.onsa の生成 C（GEN の survey_survey.c）と手書きの C を、2 つのコンパイラ x 2 つの最適化で組む。
#   GEN=<onsa build --target host の出力> OUT=<出力先> [CCS="gcc-13 clang-18"] sh build.sh
# OUT の下に bench.<コンパイラ>.<O2|O3> ができる。
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
GEN=${GEN:-$HERE/../target/host}
OUT=${OUT:-/tmp/surveybench}
CCS=${CCS:-gcc-13 clang-18}
mkdir -p "$OUT/obj"
for cc in $CCS; do for o in O2 O3; do
  F="-std=c11 -Wall -Wextra -$o -ffp-contract=off -fno-fast-math -g -I$GEN -I$HERE"
  $cc $F -c "$GEN/survey_survey.c" -o "$OUT/obj/gen.$cc.$o.o"
  $cc $F -c "$HERE/ref.c" -o "$OUT/obj/ref.$cc.$o.o"
  $cc $F -c "$HERE/bench.c" -o "$OUT/obj/bench.$cc.$o.o"
  $cc "$OUT/obj/bench.$cc.$o.o" "$OUT/obj/ref.$cc.$o.o" "$OUT/obj/gen.$cc.$o.o" -lm -o "$OUT/bench.$cc.$o"
done; done
echo "built in $OUT"