#!/bin/bash
# pk/ から測りの一式を out/ に作り、C と .wasm の出力がビットで合うかを見る。
#   setup.sh <onsa>        C のコンパイラは CCS（既定 clang:O2。並べて "clang:O2 gcc-15:O2" のように書ける）
set -euo pipefail
ONSA=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
. "$(dirname "$0")/env.sh"
mkdir -p "$OUT/gen" "$OUT/wasm/onsa"; O=$(cd "$OUT" && pwd)
for p in sv sing perf_survey_repro w10_codegen_repro clap_host_repro soft; do
  D=$(mktemp -d); cp pk/$p/*.onsa pk/$p/onsa.toml "$D/"
  t=host; [ $p = clap_host_repro ] && t=lib
  (cd "$D" && "$ONSA" build --target $t . >/dev/null && cp target/$t/*.[ch] "$O/gen/")
  [ $p = soft ] || (cd "$D" && "$ONSA" build --target web . >/dev/null && cp target/web/*.wasm target/web/*.js "$O/wasm/onsa/")
  rm -rf "$D"; echo "built $p"
done
cp cases.bin "$OUT/"; python3 -B tools/cases_inc.py cases.json "$OUT/wasm/onsa" "$OUT"
CCS=${CCS:-clang:O2} sh tools/build_c.sh "$OUT/gen" "$OUT" "$OUT/bin"
b=$(ls "$OUT"/bin/bench.*.soft | head -1)
"$b" "$OUT/cases.bin" 128 0 | cut -d' ' -f1,2 > "$OUT/bits.c.txt"
node tools/node.js "$OUT" "$OUT/wasm/onsa" 128 0 | cut -d' ' -f1,2 > "$OUT/bits.wasm.txt"
if diff "$OUT/bits.c.txt" "$OUT/bits.wasm.txt"; then echo "$(wc -l < "$OUT/bits.c.txt" | tr -d ' ') 例ともビット一致"; else echo "違う例がある（左が C、右が .wasm）"; exit 1; fi
