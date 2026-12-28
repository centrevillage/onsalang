# 試作と測り

形を比べるための物。審査を通していないので、そのまま取り込まない。

- 当て方: dev `b40bac470` で `git apply tasks/par_index/probe/par-state.patch`、`cargo build --release -p onsa_cli`。枝 `m1110` には当たらない。
- 環境変数で入る。どれも無ければ、今と同じ物を出す。

| 変数 | 中身 |
|---|---|
| `ONSA_PAR=state` | 今と同じ |
| `ONSA_PAR=calc`・`table`・`auto` | 添字と定数だけの式の欄を無くし、読む所で計算し直す・定数の表にする・式で選ぶ。添字のクロックは `init` のまま |
| `ONSA_PAR=const` | 添字を定数のクロックにする。検査だけを比べるための物で、降下は途中の形で内部エラーになる |
| `ONSA_SAME=1` | S-1572。添字に依らない値の欄を複製の外に置く |
| `ONSA_PAR_DUMP=1` | 欄ごとの組（添字だけ・同じ値・両方）を標準エラーに出す |

- 作っていない所: 遅延の初期値、`vdelay~` の `d`、本体の直下の `let`、`match` の腕の束縛、複製ごとの枝の畳み（M11-10）。

| 物 | 見る事 |
|---|---|
| `forms/` | 1000 本の `par` の 21 の形の状態の欄 |
| `speed/` | 測りの 10 本 |
| `same/` | 添字に依らない値（S-1572） |
| `panics/` | panic の時点の 5 本。`host.c` は生成した C と一緒に組む。必ず panic する 2 本（`p1_always`・`p5_under`）は `-DP15` で入る。`table` ではこの 2 本が E0419 になるので、残りの 3 本は 2 本を外した包で見る |
| `tools/drive.py` | 変数の形ごとに C を組み、同じ雑音を流して、出力のハッシュと 1 サンプルの ns を並べる |
| `tools/fields.py` | 包の flow ごとの状態の大きさと欄 |
| `tools/survey.py` | 組ごとのバイト数の表（`ONSA_PAR_DUMP` を使う） |

```sh
python3 -B tasks/par_index/probe/tools/drive.py target/release/onsa tasks/par_index/probe/speed sp_ sp_speed state,auto gcc,clang
```

`drive.py` は包の中に `out/` を作る。流した後に消す。
