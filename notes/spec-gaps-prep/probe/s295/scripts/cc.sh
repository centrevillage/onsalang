#!/bin/sh
# usage: cc.sh <cc> <opt> ; prints files with warnings
n=0; w=0
for c in $(find pk -name "*.c" | sort); do
  d=$(dirname $c)
  fl=$(python3 -I -c "import json,sys;print(' '.join(json.load(open(sys.argv[1]))['cflags']))" $d/onsa_build.json)
  # host compile only: drop thumb/arm flags
  case "$fl" in *-mthumb*) fl="-std=c11 -ffp-contract=off -fno-fast-math -DONSA_NO_TLS";; esac
  fl=$(echo $fl | sed 's/-O2//')
  out=$($1 $fl $2 -DONSA_FP_CONTRACT_OFF -Wall -Wextra -pedantic -c $c -I$d -o /tmp/s295.o 2>&1)
  n=$((n+1))
  if [ -n "$out" ]; then w=$((w+1)); echo "=== $c"; echo "$out" | grep -E "warning|error" | head -3; fi
done
echo "files $n with-diagnostics $w"
