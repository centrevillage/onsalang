# `.wasm` の速さを C と比べる測り（M6-05 の材料）

65 の flow で、onsa の `.wasm` と生成 C の出力をビットで比べ、1 フレームの時間を測る。
例はクラウドの x86-64 で dev `e959b1bb9`（M6-04 U3b の後、2026-12-23）に対して作り、macOS（Apple M5）でも出力がビットで合うことを確かめた。

- `pk/`: 測る flow の六つのパッケージ。`sv` は 2026-12-21 の性能の調査の 37 の flow、`sing` は歌声の試作、`soft` は `std/math/soft.onsa` を `@export` にした写し。残りの三つは `tasks/` の同じ名前の写しに、`.wasm` のターゲットなどを足した物。
- `cases.json`・`cases.bin`: 例の一覧と、入力・つまみ・イベントのバイト列。
- `hand/bq.c`: 双二次を構造体で書いた形の、渡し方だけを変えた五つの版。
- `results/`: 残しておく測りの結果。
- `out/`: 作った物と測った値（git に入れない）。

## 始め方

要るのは Node、Python 3、C のコンパイラ。このディレクトリで、`BIN` に onsa の絶対パスを指定する。

```sh
bash tools/setup.sh "$BIN"      # 生成 C と .wasm を out/ に作り、ビットの一致を見る
bash tools/collect.sh 5         # C と Node を 5 周、交互に回して表にする（1 周は版一つにつき約 6 秒）
```

`setup.sh` は最後に「65 例ともビット一致」と出し、違えば 1 で終わる。C のコンパイラは `CCS`（既定 `clang:O2`）で変える。
表は C の ns と、C に対する比。揺れるので、周の最小で読む。`ONLY=survey_ring,hb_synth` で例を絞る。

Safari・Firefox・Chrome は、次を立てて <http://localhost:8123/> を開き、「測る」を押す。

```sh
node tools/serve.js out out/wasm/onsa
```

## 比べる版を足す

後端を変えた前後は、同じ器で交互に測る。古い版の `out/wasm/onsa` を別の場所へ写しておき、新しい onsa で `setup.sh` をやり直してから、並べて渡す。初めの版が基準になる。

```sh
python3 -B tools/compare.py 5 old=<古い版の写し> new=out/wasm/onsa --noinl --jsc
```

- `--noinl` は、V8 が自分で行う関数の展開を切った測りも並べる。V8 の決め方は同じ `.wasm` の他の関数の大きさに依るので、切ると大きく遅くなる例は、無関係な変更で速さが変わりうる。
- 別々の時に測った表どうしは比べない。負荷の差に後退が隠れる。
- `survey_ring`・`survey_vd`・`sv_echo` は、同じ `.wasm` でも起動ごとに二つの値（約 1 と 2 ns）のどちらかになる。

`collect.sh` は、`out/wasm/` にある版も一緒に測る。`serve.js` には場所を並べる。

**生成 C を LLVM で `.wasm` にした版**は、最適化を一段ずつ足した見込みになる。wasm32 を出せる LLVM と `wasm-ld` が要る（Homebrew の `llvm` と `lld`。Xcode の clang では作れない）。LLVM 18 と 20 で確かめた。場所は `LLVM` と `WASM_LD` で指定できる。

```sh
sh tools/build_wc.sh out/gen out/wasm/c base both state2 full
bash tools/build_hand.sh        # hand/bq.c → out/wasm/hand0〜hand4
node tools/serve.js out out/wasm/onsa out/wasm/c/both out/wasm/c/state2 out/wasm/hand0 out/wasm/hand1 out/wasm/hand2 out/wasm/hand4
```

| 版 | 中身 |
|---|---|
| `c/base` | 写しを省く記録を読んだ形 |
| `c/both` | それに、関数の展開と集成体のレジスタ化 |
| `c/state2` | それに、状態の読み書きを輪の外へ出す |
| `c/full` | clang -O2 の全て |
| `hand0`・`hand1` | 番地で渡す。写しは 8 バイトずつ・4 バイトずつ |
| `hand2`・`hand3`・`hand4` | 多値で渡す・全て展開する・状態を輪の外へ出す |

`hand` の版には `sv_biquad_struct` しか無い。

## 本物の Chrome を自動で回す

```sh
npm install --prefix out/npm puppeteer-core
bash tools/rounds.sh 0 4 128 out/raw/b128 onsa=out/wasm/onsa      # Chrome と C を混ぜて 5 周
bash tools/blocks.sh 0 2 out/raw/blocks 1 16 64 1024              # ブロック長ごと
bash tools/engines.sh 0 2 128 out/raw/eng                         # Node の版、jsc、gjs
python3 tools/table.py out/raw/b128 native.clang.O2.soft chrome.onsa
```

Chrome は macOS の決まった場所を見る。ほかは `CHROME` に絶対パスを指定する。`tools/worklet.js` は、本物の AudioWorklet の包みを OfflineAudioContext で回す。

## 後端を変えた後

- 新しい onsa で `setup.sh` をやり直せば、ビットの一致と新しい時間が見える。
- `cases.bin` は作り直さない。`sin` の最後の桁が機械で違い、出力を前と比べられなくなる。例を足すときだけ `tools/gen_cases.py` を使う（numpy が要る）。
- `std/math/soft.onsa` が変わったら、`pk/soft/soft.onsa` も同じ直しを入れる。入れないと、超越関数を通る例が一致しない。
