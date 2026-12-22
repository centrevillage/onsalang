#!/bin/bash
# hand/bq.c（双二次の渡し方だけを変えた 5 つの形）を .wasm にする。先に setup.sh。→ out/wasm/hand0〜hand4
set -euo pipefail
. "$(dirname "$0")/env.sh"; . tools/llvm.sh; G=$OUT/hand; python3 -B tools/wasm_runtime.py "$OUT/gen" "$G"
for m in 0 1 2 3 4; do
  mkdir -p "$OUT/wasm/hand$m"
  for f in hand/bq.c tools/soft.c; do
    "$LLVM/clang" --target=wasm32 -mmultivalue -Xclang -target-abi -Xclang experimental-mv -std=c11 -O2 -ffp-contract=off -fno-vectorize -fno-slp-vectorize -nostdinc \
      -isystem "$("$LLVM/clang" -print-resource-dir)/include" -isystem wstub -DONSA_NO_TLS -mbulk-memory -mnontrapping-fptoint -Wno-everything -DALLINL=0 -DMODE=$m -I"$G" -c $f -o "$G/$(basename $f .c).$m.o"
  done
  "$WASM_LD" --no-entry --gc-sections --strip-all "$G/bq.$m.o" "$G/soft.$m.o" -o "$OUT/wasm/hand$m/sv_sv.wasm"
done
