# 試作と例

決めた形の値と、今の試験への当たりを見るための物。審査を通していないので、そのまま取り込まない。

- 当て方: dev `b3425165a` で `git apply tasks/large_values/probe/bulk.patch`（S-1543）か `stack.patch`（S-1537）。`cargo build --release -p onsa_cli`。二つは別々に当てて作った。

| 物 | 見る事 | 結果 |
|---|---|---|
| `bulk/` | 印を付けた flow の 14 本。領域を分けないビルドと分けるビルドの比べ | 出力の全ビットが同じ |
| `bulk/run.c` | `bulk.onsa` を、領域を 0xA5 で埋めて `init` し、4,096 サンプル流す（`param` の入力を持つ `by_knob` を含む） | 同上 |
| `tools/cmp.py` | `param` の入力の無い flow を、gcc・clang・WASM（Node）で比べる | 同上 |
| `forms/` | 64 KiB の値を使う 16 の形 | `../measure.md` の表 |
| `tools/stack.py` | 生成した C の、公開の入口ごとのスタック | 同上 |

- `bulk/more.onsa` は別の包で、`more.toml` を `onsa.toml` の名で置いて使う。
- `stack.patch` は、`ONSA_STACK=1 onsa dump --copies .` で、入口ごとの合計と、1 KiB 以上の値の一覧を出す。
