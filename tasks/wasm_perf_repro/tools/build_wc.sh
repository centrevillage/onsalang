#!/bin/sh
# 生成 C を clang で .wasm にする。最適化の段を選び、関数の展開と集成体のレジスタ化（SROA）の効きを分ける。
#   build_wc.sh <生成 C の場所> <出力先> [版...]
#   base: スカラの局所変数だけをレジスタに置く  inl: 関数を全て展開  sroa: 集成体を分ける  both: 両方  full: clang -O2 の全て
set -eu
T=$(cd "$(dirname "$0")" && pwd); . "$T/llvm.sh"; OUT=$2; mkdir -p "$OUT/bc"; python3 -B "$T/wasm_runtime.py" "$1" "$OUT/bc/gen"; GEN=$OUT/bc/gen; shift 2; VS=${*:-"base inl sroa both full"}
F="--target=wasm32 -std=c11 -O2 -ffp-contract=off -fno-fast-math -fno-vectorize -fno-slp-vectorize -nostdinc -isystem $("$LLVM/clang" -print-resource-dir)/include -isystem $T/../wstub -DONSA_NO_TLS -mbulk-memory -mnontrapping-fptoint -msign-ext -Wno-everything -I$GEN"
L=$LLVM; B=$OUT/bc
gen() { # 名前 旗: 補助の関数はいつも展開し、旗 ALL なら生成した関数も展開する
  "$L/clang" $F $2 -Xclang -disable-llvm-passes -emit-llvm -c "$3" -o "$B/$1.bc"
}
for v in $VS; do mkdir -p "$OUT/$v"; done
for p in sv_sv survey_survey repro_repro sing_sing hb_hb; do (
  for a in 0 1; do gen $p.$a "-DALLINL=$a -include $T/soft_map.h" "$GEN/$p.c"; gen $p.soft.$a "-DALLINL=$a" "$T/soft.c"; "$L/llvm-link" "$B/$p.$a.bc" "$B/$p.soft.$a.bc" -o "$B/$p.$a.l.bc"; done
  for v in $VS; do
    case $v in
      base) a=0; P='always-inline,function(mem2reg,simplifycfg)';;
      inl) a=1; P='always-inline,function(mem2reg,simplifycfg)';;
      sroa) a=0; P='always-inline,function(sroa,simplifycfg)';;
      both) a=1; P='always-inline,function(sroa,simplifycfg)';;
      nocfg) a=1; P='always-inline,function(sroa)';;                 # 分岐を select にしない
      state) a=1; P='always-inline,function(sroa,simplifycfg<no-switch-to-lookup>),function(loop-simplify,lcssa,loop-mssa(loop-rotate,licm),sroa,simplifycfg)';;  # 状態の読み書きを輪の外へ出す
      state2) a=1; P='always-inline,function(sroa),function(loop-simplify,lcssa,loop-mssa(loop-rotate,licm),sroa)';;  # 同じ。分岐は残す
      full) a=0; P='default<O2>';;
    esac
    "$L/opt" -passes="$P" "$B/$p.$a.l.bc" -o "$B/$p.$v.bc"
    "$L/clang" --target=wasm32 -O2 -mbulk-memory -mnontrapping-fptoint -msign-ext -Xclang -disable-llvm-passes -c "$B/$p.$v.bc" -o "$B/$p.$v.o" -Wno-everything
    "$WASM_LD" --no-entry --export-dynamic --export-memory --gc-sections --strip-debug $(grep -oE "[a-z0-9_]+_(init|process)\(" "$GEN/$p.h" | tr -d '(' | sort -u | sed 's/^/--export=/') -z stack-size=1048576 "$B/$p.$v.o" -o "$OUT/$v/$p.wasm"
  done ) &
done
wait
