# CLAP のホストから見た時間の測り（M10-04）

実際に近い七つのプラグイン（`fx.onsa`）を、音も窓も出さない測り用のホスト（`bench/host.c`）から呼び、つまみの変化の密さ、呼び出しの長さ、浮動小数のフラグ、非正規化数の時間を見る。
S-1467・S-111・S-1482・R-643 の判断の材料。

| flow | 形 |
|---|---|
| `lp1` | 一次のフィルター。つまみ 1、係数に `exp` |
| `gain` | 音量。ステレオ、つまみ 1 |
| `eq` | 4 帯域のピーキング。ステレオ、つまみ 12、係数に `pow`・`sin`・`cos` |
| `synth` | 8 声。のこぎり波 2 本、フィルター、エンベロープ、つまみ 8 |
| `verb` | 残響（櫛形 8 本と全域通過 4 本を左右に）、つまみ 5 |
| `shaper` | 波形の変形。つまみ 2 で、片方（`drive`）から 1024 点の表を `param` の段で作る（`param` の段が重い形） |
| `shaper_ev` | `shaper` と同じ音で、表を `drive` が変わったときのイベントで作る（書き手が手で避ける書き方） |

## 回し方

このディレクトリで、`BIN` に onsa、`OUT` に出力先の絶対パスを指定する。macOS の arm64 と Linux の x86-64 で回した。

```sh
"$BIN" build --target host .
"$BIN" build --target ftz .
OUT=/tmp/claphost sh bench/build.sh                       # CC で処理系を変える
python3 -B -I tools/measure.py /tmp/claphost reaper 5     # density・reaper・flags・entry・ftz と、周回の数
/tmp/claphost/host/host /tmp/claphost/host/gen.clap hb.lp1 64 0 0 t 14 1   # 無音の間の時間を 0.5 秒ごとに
```

- 版（`tools/variant.py`）: `gen`（生成のまま）、`noflag`（例外のフラグを戻さない）、`nojmp`（`setjmp` なし）、`bare`（`setjmp` と浮動小数の環境の出入りなし）、`each`（変わったつまみに依る計算だけをやり直す）。
- 本物のホストの送り方は、REAPER 7.86 で記録した（`tasks/W/M10-04.md`）。`reaper` の表はそれを真似る。
- 数は `results/bench_macos.txt`（Apple M5）と `results/bench_linux.txt`（クラウドの Xeon）。
- `ftz` の表の `s` は無音の始めの 0.2 秒だけを測るので、遅れて出る遅れ（x86-64 の `eq` と `verb`）は見えない。無音の試し（上の最後の命令、`t`）で見る。
