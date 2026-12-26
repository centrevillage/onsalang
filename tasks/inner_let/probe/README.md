# 試したソース

`onsad` は dev `1354cd6d`、`onsap` はそれに `proto.patch` を当てた物。例は今の書き方（`par~`・`if~`）。約束の形ではないので、そのまま取り込まない。表示の名前は 12-23 の案（`z.d._1`）のままで、決めた形（`z.d#2`）に直していない。

| ファイル | 見る事 | 結果 |
|---|---|---|
| `guard.onsa` | 状態の無い枝の `let` は、選ばれなければ計算しない | `onsap test` が通る |
| `stale_event.onsa` | 選ばれている間だけ計算したイベントの値は、古い値になる | `onsad test`。`only_taken` だけ 0.0（0.9 でない）で落ちるのが期待 |
| `samename.onsa` | 同じ名前の `y` の二つの読みで値が違う | `onsad test` が通る |
| `coll.onsa`・`coll2.onsa`・`coll3.onsa` | 名前の重なり | `onsap check` が内部エラー（two fields …） |
| `inst.onsa`・`inst2.onsa` | 遅延を通らない輪 | 12-26 の差分では内部エラー（read before definition）。12-27 に 5 の規則を入れた今の差分では E0801 |
| `caret/pairs.onsa` | `^` を直接書いた形と `let` に分けた形の 9 組 | `onsap test … --flows --backends c` が全て通る（ビットで同じ） |
| `caret/reject/` | 誤りになる組。`_a` が `let` に分けた形、`_b` が直接書いた形 | 組どうしで同じコード（表は `caret/README.md`） |
| `clk.onsa` | ブロックのクロック | `onsap check` が内部エラー |
| `ev1.onsa`・`ev1i.onsa`・`ev2.onsa` | `param` で選ぶ枝のイベントの計算 | `ev1`・`ev1i` は同じ E0815、`ev2` は通る |
| `later.onsa`・`self.onsa` | 外の後ろの名前、自分を含む `let` の名前 | `onsap check` が E0304 |
| `names.onsa` | 状態の名前 | `onsap interface` |
| `speed.txt` | 中の `let` の形と、手で flow に分けた形の速さ | 出力はビットで同じ |
| `hot/` | ホットリロードの照合（決める点 8） | `hot/README.md` |
| `bulk/` | `par` の中の `@mem(bulk)` | `onsap build --target mcu` の C で、4 本が bulk 領域に並ぶ |
