#!/bin/sh
# 測りのホストと、生成 C の版ごとのプラグインを組む。先に onsa build --target host . と --target ftz . を回す。
#   OUT=<出力先> [CC=clang] [CFLAGS=...] sh bench/build.sh
# OUT/host に版ごとの <版>.clap と direct_<版>、OUT/ftz に strict-ftz の gen.clap ができる。版の中身は tools/variant.py。
set -eu
top=$(cd "$(dirname "$0")/.." && pwd)
CC=${CC:-clang}
flags="-std=c11 -ffp-contract=off -fno-fast-math -O2 -fPIC -fvisibility=hidden ${CFLAGS:-}"
for t in host ftz; do
  gen="$top/target/$t"; out="$OUT/$t"
  mkdir -p "$out"
  $CC -O2 -Wall -I "$gen" "$top/bench/host.c" -o "$out/host" -ldl
  case $t in host) versions="gen noflag nojmp bare each" ;; ftz) versions="gen" ;; esac
  for v in $versions; do
    d="$out/src_$v"
    rm -rf "$d"; cp -R "$gen" "$d"
    python3 -B -I "$top/tools/variant.py" "$d" "$v"
    $CC $flags -I "$d" -shared -o "$out/$v.clap" "$d/hb_hb.c" "$d/onsa__clap.c" -lm
    $CC $flags -I "$d" "$top/bench/direct.c" "$d/hb_hb.c" -o "$out/direct_$v" -lm
  done
done
echo "built in $OUT"
