#!/bin/bash
# 本の測り: 周ごとに版の順を混ぜ、C と Chrome を交互に回す。rounds.sh <始めの周> <終わりの周> <ブロック長> <出力> <版=場所>...
#   例: rounds.sh 0 4 128 out/raw/b128 onsa=out/wasm/onsa c.both=out/wasm/c/both
. "$(dirname "$0")/env.sh"; A=$1; B=$2; BL=$3; RAW=$4; shift 4; mkdir -p "$RAW"
for k in $(seq $A $B); do
  for b in $(ls "$OUT"/bin/bench.* | mix); do pin 2 "$b" "$OUT/cases.bin" $BL 5 > "$RAW/native.${b##*/bench.}.$k.txt"; done
  for v in $(printf '%s\n' "$@" | mix); do
    node tools/chrome.js "$CHROME" "$OUT" $BL 5 "$RAW/tmp" 1 "$v" >/dev/null 2>>"$RAW/err.log"; mv "$RAW/tmp.${v%%=*}.0.txt" "$RAW/chrome.${v%%=*}.$k.txt"
  done; echo "round $k $(date +%T)"
done
