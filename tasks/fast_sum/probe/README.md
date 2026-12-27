# 試作と測り

形を比べるための物。審査を通していないので、そのまま取り込まない。

## 試作

- 当て方: dev `22056315` か `287f4bd12` で `git apply tasks/fast_sum/probe/relaxed_callees.patch`、`cargo build --release -p onsa_cli`。
- 環境変数で入る。どちらも無ければ、生成 C は今とほぼ同じ（実行時のヘッダーのマクロと、印の付いた公開の fn の双子の緩和の印が増える）。
  - `ONSA_PROTO_RELAX=1`: A（決まった形。緩和を呼び先と flow に届かせる）。段は `crates/onsa_core/src/relax.rs`。
  - `ONSA_PROTO_SUM=1`: B（見送った形。gcc に和の輪を知らせる）。C を `-fopenmp-simd -DONSA_OPENMP_SIMD` で組む。
- 作っていない所: `onsa test --backends all` の普段の C、doc、テスト。gate は回していない。

## 回し方

`sh run.sh <onsa> <cc> [<旗>…]`。四つのパッケージを組み、`-O2` と `-O3` で動かす（一つの処理系で 10 秒ほど。CPU の固定と、周を混ぜる事はしない）。

```sh
sh tasks/fast_sum/probe/run.sh target/release/onsa clang
ONSA_PROTO_RELAX=1 sh tasks/fast_sum/probe/run.sh target/release/onsa clang
```

| パッケージ | 見る事 | 出力の列 |
|---|---|---|
| `sums/` | 512 要素の内積の 13 の形 | 形、最小・中央・9 割点の ns、結果のビット |
| `real/` | 短い内積と差の二乗和（8〜512 要素）、FIR、小さい flow、小さい fn | 形、長さ、最小の ns、出力のハッシュ、厳密な版との差の最大 |
| `sem/` | `(x + y) - y`・NaN・無限大・途中の和を読む輪が、緩和でも変わらない | — |
| `kah/` | 緩和した側から呼んだ Kahan の和の誤差 | — |

A が効くと、SIMD のある CPU の clang で、`relaxed_call` の時間が `relaxed_loop` と同じになり、`slide_relaxed` の 32 要素からが `slide_strict` の半分より短くなる。
