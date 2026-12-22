#!/bin/sh
# 生成 C の測りの実行ファイルを組む。build_c.sh <生成 C の場所> <cases.inc の場所> <出力先>
#   libm: C の libm のまま。soft: .wasm と同じ超越関数に置き換える
set -eu
T=$(cd "$(dirname "$0")" && pwd); GEN=$1; INC=$2; OUT=$3; mkdir -p "$OUT"
CCS=${CCS:-"clang:O2"}
for v in $CCS; do cc=${v%:*}; o=${v#*:}
  F="-std=c11 -$o -ffp-contract=off -fno-fast-math ${XF:-} -I$GEN -I$INC"
  for m in libm soft; do
    D=$OUT/obj.$cc.$o.$m; mkdir -p "$D"; I=""; [ $m = soft ] && I="-include $T/soft_map.h"
    for f in sv_sv survey_survey repro_repro sing_sing hb_hb; do $cc $F $I -c "$GEN/$f.c" -o "$D/$f.o" & done
    $cc $F -c "$T/bench.c" -o "$D/bench.o" & $cc $F -c "$T/soft.c" -o "$D/soft.o" & wait
    $cc "$D"/*.o -lm -o "$OUT/bench.$cc.$o.$m"
  done
done
