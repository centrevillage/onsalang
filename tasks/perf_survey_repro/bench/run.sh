#!/bin/sh
# 版ごとの bench を、CPU 1 つに固定して R 周交互に回す。
#   sh run.sh <周> <ブロックの長さ> <出力> <版の名前>=<bench のディレクトリ> ...
# 出力の行: 周 版 実行ファイル 例 生成のns 手書きのns 一致
set -eu
R=$1; BLK=$2; OUT=$3; shift 3
: > "$OUT"
for r in $(seq 1 "$R"); do
  for vd in "$@"; do
    v=${vd%%=*}; d=${vd#*=}
    for b in "$d"/bench.*; do
      taskset -c 2 "$b" 2 5 "$BLK" | while read k g h q m rest; do echo "$r $v $(basename "$b") $k $g $h $m"; done >> "$OUT"
    done
  done
done