# 案の部品と、数える台本

形を比べるための物。審査を通していないので、そのまま取り込まない。

## 案の部品

- `playhead/`: `playhead~` と `Head`、テスト 4 件（`onsa test tasks/beat/probe/playhead`）。
- `std_transport.patch`: 同じ部品を `std/transport.onsa` に置く差分（dev `b3425165` で `git apply`）。

## 数える台本

`ONSALANG=<リポジトリ> bash tasks/beat/probe/count/run.sh <空のフォルダ>` で、組んで全て数える（gcc、clang、Node。1 分半）。`target/release/onsa` を先に組んでおく。

| ファイル | 見る事 |
|---|---|
| `pkg/`・`pkg2/` | 比べた形（A〜I と J〜Q。`measure.md` の「形」の表） |
| `clap_drive.c`・`web.mjs` | 組んだ `.clap` と AudioWorklet の包みを動かし、段の頭を数える |
| `recount.py` | S-1542 の数え直し（頭の拍の丸め方 3 通り） |
| `count.c`・`count2.c` | レート、テンポ、割り方、区切り方を変えて数える |
| `guard.c` | 先を見る幅 |
| `moves.c`・`moves_g.c` | 止める、再開、飛び、ループ。包みがサンプルごとに渡す口の形も |
| `ramp2.c`・`ramp2_p.c`・`coarse.c` | テンポが動き続ける曲と、拍の粗いホスト、揺れるホスト |
| `free.c` | 拍を一度も渡さない 10 分 |
| `bench.c`・`bench2.c` | 1 サンプルの時間 |
