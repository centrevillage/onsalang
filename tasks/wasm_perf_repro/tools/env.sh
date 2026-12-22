# 各スクリプトの頭で読む。置き場と、機械ごとに違う道具の場所。
cd "$(dirname "$0")/.."
OUT=${OUT:-out}
pin() { local c=$1; shift; if command -v taskset >/dev/null; then taskset -c "$c" "$@"; else "$@"; fi; } # Linux だけ CPU を一つに固定する
mix() { if command -v shuf >/dev/null; then shuf; else sort -R; fi; }
if [ -z "${CHROME:-}" ]; then
  for c in "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome" "$OUT"/chrome/*/chrome-linux64/chrome; do [ -x "$c" ] && CHROME=$c; done
fi
if [ -z "${PPT:-}" ] && [ -d "$OUT/npm/node_modules/puppeteer-core" ]; then export PPT="$PWD/$OUT/npm/node_modules/puppeteer-core"; fi
