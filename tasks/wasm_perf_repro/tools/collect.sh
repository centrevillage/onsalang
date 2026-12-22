#!/bin/bash
# C と Node の周を重ねて表にする。先に setup.sh。collect.sh <周の数> [出力]
#   版は out/wasm/ にある物だけを測る（onsa、c/both、c/state2、c/full）。
set -euo pipefail
. "$(dirname "$0")/env.sh"; R=${1:-5}; RAW=${2:-$OUT/raw/local}; mkdir -p "$RAW"; vs=()
for v in onsa c/both c/state2 c/full; do [ -d "$OUT/wasm/$v" ] && vs+=("$v"); done
b=$(ls "$OUT"/bin/bench.*.soft | head -1)
for k in $(seq 0 $((R - 1))); do
  pin 2 "$b" "$OUT/cases.bin" 128 5 > "$RAW/c.$k.txt"
  for v in "${vs[@]}"; do node tools/node.js "$OUT" "$OUT/wasm/$v" 128 5 > "$RAW/node.${v//\//.}.$k.txt"; done; echo "round $k"
done
n=(); for v in "${vs[@]}"; do n+=("node.${v//\//.}"); done
python3 -B tools/table.py "$RAW" c "${n[@]}" | tee "$RAW/table.md"
