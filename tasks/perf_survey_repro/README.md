# 普通に書いた flow の生成 C が手書きの C より遅くなる形（R-636〜R-643）

`survey.onsa` は、性能のための回避策を入れずに普通に書いた flow で、生成 C が同じ値を出す手書きの C（`bench/ref.c`）より遅くなる形の最小のソース。
2026-12-21、クラウドの thread で、普通に書いた 37 の flow（フィルター、遅延、FIR、発振器、エンベロープ、`when~`・`reset_if~`、`par~`、配列と構造体の状態、波形の変形、`.down~`）を dev 5931f169 の生成 C と手書きの C で比べて見つけた形を、ここに一つずつ切り出した。
調査の材料（37 の flow とその手書きの C、表）は木の外にある。

| flow | R | 形 |
|---|---|---|
| `ring` | R-636 | 状態の構造体を `var o = r` で写した後に元の `r` を読む fn（輪のバッファ） |
| `down` | R-637 | `.down~(32)` の段が関数（`exp`・`sin`）を呼び、その外で一次の帰還が回る |
| `vd` | R-638 | 遅延が param の値の `vdelay~` |
| `hold` | R-639 | 整数のカウンタ `n + 1 >= len` |
| `clip` | R-640 | `clamp` だけの輪 |
| `pargate` | R-641 | 本体に `when~`・`reset_if~` の枝がある 8 声の `par~` の出力を `sum` する |
| `pardup` | R-642 | 同じ `fc` の一次を 8 本並べる `par~`（係数の `exp` は複製によらない） |
| `gain` | R-643 | 利得を掛けるだけ（process の呼び出しごとの手間を見る） |

R-636〜R-638 は M5-09 で直した。R-640〜R-642 は直さないと決め、R-639 は第 2 期（`tasks/phase2.md` の範囲の注釈）、R-643 は前半（Darwin の `setjmp`）を直し、後半は M10 で見る（2026-12-21）。上の表は、見つけたときの形の一覧である。

## 回し方

このディレクトリで、`BIN` に onsa を指定する。

```sh
"$BIN" build --target host .
GEN="$PWD/target/host" OUT=/tmp/surveybench sh bench/build.sh
taskset -c 2 /tmp/surveybench/bench.gcc-13.O2 2 5 64     # 秒数、回数、ブロックの長さ
python3 -B -I tools/variants.py target/host/survey_survey.c /tmp/surveyvar
GEN=/tmp/surveyvar/inplace OUT=/tmp/surveybench_inplace sh bench/build.sh
sh bench/run.sh 5 64 /tmp/run.txt base=/tmp/surveybench inplace=/tmp/surveybench_inplace
python3 -B tools/table.py /tmp/run.txt
```

`bench` は各例で、両方を 1 回ずつ回して出力をビットで比べ（違えば 1 で終わる）、回数が正なら両方を交互に回して 1 サンプルの ns の中央値を出す。`ONLY=ring,vd` で例を絞る。
`bench/build.sh` は `CCS`（既定は `gcc-13 clang-18`）の各コンパイラで -O2 と -O3 を組む。フラグは生成 C の指定どおり `-std=c11 -ffp-contract=off -fno-fast-math`。
`tools/variants.py` は生成 C を手で直した版を作る（`inplace` `chunk` `rdsub` `rdhoist` `nocheck` `fminmax` `parsum` `share` `nojmp`。それぞれの直しはファイルの頭に書いた）。置換が当たらなければ落ちる。
数は `results/bench.txt`（クラウドの Xeon）と `results/bench_macos.txt`（この機械、Apple Silicon の macOS。`setjmp` の費用は `bench/jmp.c`）。