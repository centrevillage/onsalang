#!/bin/bash
# ブロック長ごとの測り（Chrome と C）。blocks.sh <始めの周> <終わりの周> <出力> <ブロック長>...
. "$(dirname "$0")/env.sh"; A=$1; B=$2; RAW=$3; shift 3; mkdir -p "$RAW"; b=$(ls "$OUT"/bin/bench.*.soft | head -1)
for k in $(seq $A $B); do for bl in $(printf '%s\n' "$@" | mix); do
  pin 2 "$b" "$OUT/cases.bin" $bl 5 > "$RAW/c.b$bl.$k.txt"
  node tools/chrome.js "$CHROME" "$OUT" $bl 5 "$RAW/tmp" 1 "onsa=$OUT/wasm/onsa" >/dev/null 2>>"$RAW/err.log"; mv "$RAW/tmp.onsa.0.txt" "$RAW/onsa.b$bl.$k.txt"
done; echo "round $k $(date +%T)"; done
