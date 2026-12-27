#!/bin/sh
# run.sh <onsa> <cc> [<flag>...]: builds the four packages with <onsa>, compiles their C with <cc> and runs it.
#   sh run.sh target/release/onsa clang
#   sh run.sh target/release/onsa gcc-15 -march=x86-64-v3
# With the patch, ONSA_PROTO_RELAX=1 makes the relaxed copies (A); ONSA_PROTO_SUM=1 also tells GCC of the sums (B),
# whose C needs the flags -fopenmp-simd -DONSA_OPENMP_SIMD.
set -eu
onsa=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
cc=$2
shift 2
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for k in sums real sem kah; do
  case $k in sums) p=s_ ;; real) p=r_ ;; sem) p=e_ ;; kah) p=q_ ;; esac
  "$onsa" build --target host --out "$tmp/$k" "$here/$k" >"$tmp/log" 2>&1 || { cat "$tmp/log"; exit 1; }
  for o in -O2 -O3; do
    "$cc" -std=c11 -D_POSIX_C_SOURCE=200809L -ffp-contract=off -fno-fast-math "$@" $o -I"$tmp/$k" \
      "$tmp/$k/$p$k.c" "$here/bench/$k.c" -lm -o "$tmp/$k$o"
    echo "## $k $o"
    "$tmp/$k$o"
  done
done
