#!/bin/bash
# Builds the packages and runs every count. usage: ONSALANG=<the repository, with target/release/onsa built> run.sh <an empty work folder>
set -e
here=$(cd "$(dirname "$0")" && pwd); work=$1; : "${ONSALANG:?}"; onsa=$ONSALANG/target/release/onsa
mkdir -p "$work"; cp -r "$here"/* "$work"/; cd "$work"
for p in pkg pkg2; do for t in clap lib src web; do $onsa build --target $t $p > /dev/null 2>&1; done; done
L1=pkg/target/lib/libbt_beat.a; L2=pkg2/target/lib/libb2_beat2.a
for f in count moves ramp2; do clang -O2 -w -o $f $f.c $L1 -lm -lpthread; done
for f in count2 moves_g ramp2_p coarse; do clang -O2 -w -o $f $f.c $L2 -lm -lpthread; done
clang -O2 -w -o free free.c $L1 $L2 -lm
clang -O3 -march=x86-64-v3 -ffp-contract=off -w -o guard guard.c -lm -lpthread
gcc -O2 -w -Iinc -I"$ONSALANG/runtime/third_party" -o clap_drive clap_drive.c -ldl -lm
echo "== the plugin (form A and form D), 48 kHz, 120 BPM"
for c in 128 1000; do for g in 4 3; do for r in round floor; do echo "-- $g steps to a beat, calls of $c, the place rounded: $r"; ./clap_drive pkg/target/clap/bt_beat.clap 48000 120000 $g $c 60 $r | grep steps,; done; done; done
echo "== the web wrapper"; for t in 120 125 128 97.3; do node web.mjs $t 4 60; done
echo "== the count of S-1542 again"; python3 recount.py
echo "== moves"; ./moves; ./moves_g
echo "== a tempo that changes"; ./ramp2; ./ramp2_p
echo "== a host whose place is coarse or shakes"; ./coarse
echo "== the place is never told"; ./free
echo "== widths"; ./guard
echo "== over rates, tempos and cuts (20 s each here; the tables of measure.md: 60)"; ./count 20; ./count2 20
for cc in gcc clang; do echo "== ns a sample, $cc -O2"; $cc -O2 -std=c11 -w -Ipkg/target/src -o bench bench.c pkg/target/src/bt_beat.c -lm; ./bench; $cc -O2 -std=c11 -w -Ipkg2/target/src -o bench2 bench2.c pkg2/target/src/b2_beat2.c -lm; ./bench2; done
