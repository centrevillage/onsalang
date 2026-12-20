# 生成 C と手書き C の比較

このディレクトリで、`BIN` に onsa、`OUT` に出力先の絶対パスを指定する。
`GEN` の既定は `target/host`。別の場所で生成したときはそのディレクトリを指定する。

```sh
export GEN="$PWD/target/host"
run_repro() { python3 -B ../../tools/guard.py run 2 120 -- "$@"; }
run_repro "$BIN" build --target host .
run_repro python3 -B tools/count_copies.py --self-check
run_repro python3 -B tools/count_copies.py "$GEN/repro_repro.c" tract__pipe2____tick tract__tract_step2
run_repro env CC=clang OUT="$OUT" sh bench/build.sh
run_repro "$OUT/bench_gen_o2" 0.25 0
run_repro "$OUT/bench_gen_o2" 10 11
```

`count_copies.py` は指定した関数で集成体を写す初期化・代入を数える。
複合リテラルもまとめて 1 文。自己確認は基準版の cycle_osc と、管と small の例を照合する。

`CC=gcc-15` でも別の出力先に組む。版は gen（生成のまま）、b・ev（`tools/variants.py` の各置換）、all（b と ev の 2 つの置換）、over・fill（R-629〜R-631 の各置換）、overfill（over と fill）。末尾は o2 または o3（-march=native）。
引数は秒数と回数。回数 0 は比較だけ、正なら時間の中央値も出す。
各例の末尾はビット一致の判定とサンプル数。不一致と 0 サンプルは失敗する。
既存の `ONLY=pipe/onsa` などで例を絞ると、指定側を先に両方を 1 回ずつ走らせて比較する。
`pipe1` は 1 tick に一度だけ `tract_step2` を呼ぶ。
`tract_step2` の配列の 0 埋めは C の後端が省く（W10-10）。
`pipe3` は `tract_step3`（中間の配列 `jr`・`jl` に作り、`var o = s` の後に全ての要素を上書きする）、`pipe2n` は `tract_step2` の長さと最後の添字を名前つきの定数 `TN` で書いた形で、どちらも `pipe2` とビットで同じ（R-629〜R-631）。
`over` は `tract_step3` の `var o = s` の写しを、`fill` は `tract_step3` の `jr`・`jl` と `tract_step2n` の `l` の 0 埋めを手で外す。
`small` は 3 語の状態を輪の中で配列へ書きながら読む。
`tunedev` は `tuned` のつまみを、変わったブロックの頭でだけホストがイベントで送る形（`tuned_ev`。手書きの側は `tuned` と同じ）。
