#!/bin/bash
# S-646 and §15.1 (3): unreadable items, run as nobody. Usage: perm.sh DIR ONSA_BINARY
set -u
P=${1:-/tmp/g1perm}; BIN=${2:-/tmp/onsa-bin}
rm -rf "$P"; mkdir -p "$P"
mk(){ mkdir -p $P/$1; printf '[package]\nname = "x"\nedition = "2026"\n' > $P/$1/onsa.toml; printf 'pub fn f() -> I32 { 1 }\n' > $P/$1/m.onsa; }
mk p1; mkdir $P/p1/tests; printf 'pub fn f() -> I32 { 1 }\n' > $P/p1/tests/a.onsa
mk p2; mkdir $P/p2/tests; printf 'pub fn f() -> I32 { 1 }\n' > $P/p2/tests/b.onsa
mk p3; mkdir -p $P/p3/tests/sub; printf 'x' > $P/p3/tests/sub/c.onsa
mk p4; mkdir -p $P/p4/target; printf 'x' > $P/p4/target/c.onsa
mk p5; mkdir -p $P/p5/.cache
mk p6; mkdir -p $P/p6/inner; printf '[package]\nname = "y"\nedition = "2026"\n' > $P/p6/inner/onsa.toml
mk p7; mkdir -p $P/p7/dsp; printf 'x' > $P/p7/dsp/c.onsa
mk p8; mkdir -p $P/p8/tests; printf '[package]\nname = "y"\nedition = "2026"\n' > $P/p8/tests/onsa.toml
mk p9; mkdir -p $P/p9/docs; printf 'x' > $P/p9/docs/r.md
chmod 755 $P $P/*
chmod 000 $P/p1/tests $P/p2/tests/b.onsa $P/p3/tests/sub $P/p4/target $P/p5/.cache $P/p6/inner $P/p7/dsp $P/p8/tests $P/p9/docs
for p in p1 p2 p3 p4 p5 p6 p7 p8 p9; do
  (cd $P && setpriv --reuid=65534 --regid=65534 --clear-groups "$BIN" check $p 2>&1 | head -1; echo "$p exit ${PIPESTATUS[0]}")
done
