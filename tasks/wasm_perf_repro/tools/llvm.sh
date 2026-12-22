# LLVM の道具の場所。wasm32 を出せる clang・opt・llvm-link（LLVM）と wasm-ld（WASM_LD）。Xcode の clang は wasm32 を出せない。
if [ -z "${LLVM:-}" ]; then for d in /opt/homebrew/opt/llvm/bin /usr/local/opt/llvm/bin /usr/lib/llvm-*/bin; do [ -x "$d/opt" ] && LLVM=$d && break; done; fi
if [ -z "${WASM_LD:-}" ]; then for d in "${LLVM:-}" /opt/homebrew/opt/lld/bin /usr/local/opt/lld/bin; do [ -x "$d/wasm-ld" ] && WASM_LD=$d/wasm-ld && break; done; fi
[ -n "${LLVM:-}" ] && [ -n "${WASM_LD:-}" ] || { echo "LLVM（clang・opt・llvm-link の場所）と WASM_LD（wasm-ld）を指定する" >&2; exit 1; }
