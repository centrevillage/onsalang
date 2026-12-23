#!/bin/bash
# 書き手ごとの onsa。実行の引数・終了コード・出力と、失敗したときのソースを残す。
LOG=@LOG@; mkdir -p "$LOG"
n=$(printf %04d $(( $(ls "$LOG" | grep -c '\.meta$') + 1 )))
out=$(mktemp); err=$(mktemp); s=$(date +%s.%N)
@LAB@/kit/onsa-real "$@" >"$out" 2>"$err"; rc=$?
e=$(date +%s.%N)
{ echo "time=$(date -u +%FT%TZ)"; echo "cwd=$PWD"; echo "rc=$rc"; echo "sec=$(echo "$e - $s" | bc)"; echo "args=$*"; } > "$LOG/$n.meta"
head -c 20000 "$out" > "$LOG/$n.out"; head -c 5000 "$err" > "$LOG/$n.err"
if [ $rc -ne 0 ]; then mkdir -p "$LOG/$n.src"; find @WORK@ -name target -prune -o \( -name '*.onsa' -o -name onsa.toml \) -size -200k -print | head -40 | while read f; do cp --parents "$f" "$LOG/$n.src" 2>/dev/null; done; fi
cat "$out"; cat "$err" >&2; rm -f "$out" "$err"; exit $rc
