# 試作と例

決めた形を試すための物。審査を通していないので、そのまま取り込まない。どちらの差分も dev `287f4bd12` に当たる。

- `render.patch`: `onsa render`（602 行。`crates/onsa_cli/src/render.rs` が 376 行）。`git apply` して `cargo build --release -p onsa_cli`。
  `audition` の器に、512 フレームまでをまとめて呼ぶ形と、確認用でないビルドを足している。まとめて呼ばなくても、20 秒のリバーブで 0.86 s と 0.79 s の差しか無く、WAV は同じだった。小さく始めるなら、器は 1 フレームずつのままでよい。
- `interp-arrays.patch`: インタプリタの配列。`onsa_driver/src/testing.rs` の `ONSA_HOMES` の所は、選ばなかった形（`arrays.md` の ②）を測るための物なので入れない。
- `demos/`: 台本と命令。`tasks/usability/flows/` の W01（モノシンセ）、W03（FM）、W07（リバーブ）、W09（シーケンサー）で、`sh ../../../render/probe/demos/w07.sh` のように走らせる。
- `arrays/`: 配列の測りの道具。`python3 bench.py <onsa> struct_push 1024,262144` が 1 サンプルの時間を出す。
