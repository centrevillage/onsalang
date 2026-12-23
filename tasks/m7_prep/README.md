# M7 の事前の検討の材料（試作と測り）

2026-12-23 に、クラウドの x86-64（4 コア）と Chrome 160 で、dev `98c77edb8` に対して作り、測った。
差分は `a78ce7fe7`（M6 の終わり）にもそのまま当たり、下の表の道具も動いた。測りの値は `98c77edb8` のもの。
作業は `tasks/W/` の M7-01〜M7-10、決めることは S-1502〜S-1508、決まったことは D-13・D-17・D-18 にある。

- `proto/prototype.patch`: 試作の差分。ブラウザ版の口（`onsa_web`）、状態を写す表（`onsa_driver` の `statemap.rs`）、プローブ（`onsa_core` の `taps.rs`）。約束の形に直しておらず、テストも無い。そのまま取り込まず、作業票の材料にする。
- `tools/`: 測りの道具。Node だけで動く（`cplay/` は C のコンパイラ、`web/` は Chrome と `puppeteer-core` も要る）。
- `results/`: 残しておく結果。
- `out/`: 作った物（git に入れない）。

## 始め方

別の作業ツリーに差分を当て、置き場所を `out/proto` にしてビルドする。`BASE` はこのリポジトリの絶対パス。

```sh
git worktree add --detach ../onsa_m7_proto 98c77edb8 && cd ../onsa_m7_proto
git apply "$BASE/tasks/m7_prep/proto/prototype.patch"
export CARGO_TARGET_DIR="$BASE/tasks/m7_prep/out/proto"
cargo build --release -p onsa_web --bins
RUSTFLAGS="-Clink-arg=-zstack-size=16777216" CARGO_PROFILE_RELEASE_OPT_LEVEL=s CARGO_PROFILE_RELEASE_LTO=true \
  CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 CARGO_PROFILE_RELEASE_STRIP=true \
  cargo build --release -p onsa_web --lib --target wasm32-unknown-unknown
```

`onsa` は `target/release/onsa` を使う（`ONSA` で変える）。このディレクトリで:

| 命令 | 見るもの |
|---|---|
| `node tools/same.mjs` | テストの全ファイルで、WASM 版と手元版の診断が同じか（約 1 分） |
| `python3 -B tools/mkbig.py out/work && node tools/bench.mjs out/work/p300 out/work/p1000 out/work/p5000` | WASM 版の速さ |
| `node tools/hot/run.mjs` | 11 通りの編集の前後で、状態を引き継いだ音 |
| `node tools/hot/bound.mjs b` | 上限を見ずに写すと、表の外を読む形 |
| `node tools/hot/slow.mjs` | 遅い刻みの途中での差し替え |
| `node tools/cplay/swap.mjs` | 同じ編集を、C の共有ライブラリで |
| `node tools/probe/all.mjs` | プローブ用に残した版と、通常の版の音が同じか |
| `CHROME=… PUPPETEER=… node tools/web/go.mjs` | 本物の Chrome での速さと、鳴らしたままの差し替え |

`probe/all.mjs` の `fail` に出る `soft` は、flow の無いパッケージである。`skip` の 5 個は、イベントか複数のチャンネルを持つので比べていない。

## コンパイラの `.wasm`

| 設定 | そのまま | gzip | brotli |
|---|---|---|---|
| 今の release | 11.5 MB | 3.45 MB | 2.41 MB |
| `opt-level = 3` と LTO | 8.90 | 3.14 | 2.24 |
| `s`（LTO、codegen-units 1、strip） | 7.40 | 2.48 | 1.81 |
| `z`（同じ） | 6.55 | 2.21 | 1.64 |

`wasm-opt -Oz` を足すと、そのままの大きさは減るが、圧縮した後は増えた。

検査とビルドの時間（ms、中央値。`s`）。日と負荷で 5 割ほど揺れたので、大きさの見当として読む。

| | 300 行 | 1000 行 | 5000 行 |
|---|---|---|---|
| 手元版の `check` | 9.6 | 23.6 | 139 |
| Node の `check` | 25 | 52 | 277 |
| Node で降下の前まで | 15 | 24 | 115 |
| Node の `.wasm` のビルド | 38 | 66 | 321 |
| Chrome の Worker の `check` | 35 | 38 | 186 |

手元版の 5000 行の内訳: 降下 31、検証 18、構文 16、正規化 12、型 12、区間 11、名前 7、flow 6、効果など 5。測りのパッケージは仕様の例の写しを並べたもので、本物のコードとは割合が違いうる。

診断の一致: スタックが 1 MB のとき、7,274 ファイルのうち一致 7,271、違い 0、スタック不足 3。16 MB にすると Node では全て一致した。Chrome の Worker では `tests/spec/nesting/boundary_blocks.onsa` だけが、エンジンの側のスタックで落ちる。

## 状態を写す表

- 音の変わらない 6 通りの編集（コメント、`let` の順、使わない部品の追加など）は、途切れない計算と全サンプルがビットで一致した。WASM と C の共有ライブラリで同じ結果（`results/hot-edits.txt`、`results/cplay-swap.txt`）。
- 表を作る時間は 15〜100 µs、写す時間は C で 0.3〜1.1 µs。
- `results/hot-bounds.txt`: 前半は検査の残る書き方で、どちらも `process` が誤りを返す。後半（引数 `b`）は推した上限で検査の消えた書き方で、上限を見ないと表の外の値（初めの 0）を黙って読む。

## `onsa play` の見当（C、共有ライブラリにするまで、ms）

| | gcc -O0 | gcc -O2 | clang -O0 | clang -O2 |
|---|---|---|---|---|
| `voice` | 107 | 159 | 143 | 185 |
| 1000 行、全ての flow | 376 | 1,095 | 285 | 878 |
| 1000 行、鳴らす flow だけ | 106 | 156 | 144 | 188 |

これに `onsa build` の 15〜58 ms が足される。`tasks/clap_host_repro/` の 7 個を一つずつ出すと、-O2 で 122〜356 ms。
鳴らす時間（`voice`、128 フレーム、1 サンプルの ns）は、gcc が -O0 で 22.2、-O2 で 10.8、clang が 20.0 と 5.3。測る台本は `tools/cplay/cc.py`。

## プローブ（`voice`、1 サンプルの ns）

| 形 | 時間 |
|---|---|
| WASM、通常の版、128 フレーム | 13.2 |
| WASM、残した版、128 フレーム | 11.0 |
| WASM、残した版、1 フレームずつ | 22.9 |
| 同じく、16 個を JavaScript で読む | 127 |
| C（gcc -O2）、1 フレームずつ、16 個を読む | 52.9 |

状態は 108 → 172 バイト。残した版が少し速い理由は調べていない。C の測りは `tools/cplay/tap.c`、WASM の測りは `tools/probe/tap.mjs`。
