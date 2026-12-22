#!/bin/bash
# 他のエンジンでの測り。engines.sh <始めの周> <終わりの周> <ブロック長> <出力>
#   Node（NODES に並べる。既定は node）、jsc、gjs（SpiderMonkey）のうち、入っている物だけを回す。
#   古い SpiderMonkey 115 は try_table を読めないので、wasm-opt --strip-eh を通した out/wasm/noeh があるときだけ回す。
. "$(dirname "$0")/env.sh"; A=$1; B=$2; BL=$3; RAW=$4; mkdir -p "$RAW"; b=$(ls "$OUT"/bin/bench.*.soft | head -1); W=$OUT/wasm
one() { local n=$1; shift; "$@" > "$RAW/$n.$k.txt" 2>>"$RAW/err.log"; }
for k in $(seq $A $B); do
  one c pin 2 "$b" "$OUT/cases.bin" $BL 5
  for n in ${NODES:-node}; do v=v8-$("$n" -p 'process.versions.v8.split(".").slice(0,2).join(".")'); one $v "$n" tools/node.js "$OUT" $W/onsa $BL 5; if "$n" --no-wasm-inlining -e 0 2>/dev/null; then one $v-noinl "$n" --no-wasm-inlining tools/node.js "$OUT" $W/onsa $BL 5; fi; done
  if command -v jsc >/dev/null; then one jsc jsc tools/core.js tools/jsc.js -- "$OUT" $W/onsa $BL 5; one jsc-noinl jsc --wasmInliningMaximumCount=0 tools/core.js tools/jsc.js -- "$OUT" $W/onsa $BL 5; fi
  if command -v gjs >/dev/null && [ -d $W/noeh ]; then one gjs gjs tools/gjs.js tools/core.js "$OUT" $W/noeh $BL 5; fi
  echo "round $k $(date +%T)"
done
