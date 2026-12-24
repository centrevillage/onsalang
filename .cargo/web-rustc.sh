#!/bin/sh
# Cargo runs rustc in the workspace root or the dependency's own directory.
# Panic locations can also name the toolchain's library sources (R-663).
set -eu
dir=$(pwd -P)
# Cargo normally calls this script as both wrapper and compiler. Either
# RUSTC or RUSTC_WRAPPER may replace one of them.
case "$1" in
    "$0") shift; set -- rustc "$@" ;;
    -*) set -- rustc "$@" ;;
esac
sysroot=$("$1" --print sysroot)
# A symlink in CARGO_HOME can survive only in the manifest path.
manifest=${CARGO_MANIFEST_DIR:-$PWD}
if [ "${CARGO_CRATE_NAME:-}" = onsa_web ]; then
    set -- "$@" -Clink-arg=-zstack-size=16777216
fi
exec "$@" "--remap-path-prefix=$dir=${dir##*/}" "--remap-path-prefix=$PWD=${dir##*/}" \
    "--remap-path-prefix=$manifest=${manifest##*/}" "--remap-path-prefix=$sysroot=rust"
