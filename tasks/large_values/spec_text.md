# 仕様の字の案（S-1543）

- 基: dev `b3425165a` の `spec/`。S-1513 の字（`tasks/inner_let/spec_text.md` の 6）が同じ行を触るので、両方を当てた時の形も書く。
- 「今 / 新」は行の中の一部の置き換え。
- S-1537 は仕様を変えない。
- 独立の審査と字の監査は、まだ通していない。

## §12.4 状態と領域（`spec/12-memory.md`）

「**fast**」の行:

````
今  : `@mem(bulk)` の付いていないもの全て（スカラ、短い遅延線、`init` のクロックの配列を含む）
新  : bulk に置くもののほかの全て（スカラ、`@mem(bulk)` の付いていない遅延線と配列を含む）
````

「**bulk**」の行:

````
今  : flow の本体で `@mem(bulk)` を付けた `let` の遅延線（`delay` / `vdelay` のバッファ）。
新  : flow の本体で `@mem(bulk)` を付けた `let` が状態に残す集成体（§12.7）。`let` の値（状態に残るとき）と、その式に書いた組込みの遅延（`prev~`・`delay~`・`vdelay~`）の値・バッファ・初期値である。
````

S-1513 の字も当てる時は、頭を「flow の本体とその中のブロックで」にする。

「`@mem(bulk)` を付けられるのは」の行:

````
今  : `@mem(bulk)` を付けられるのは、値が `delay~` / `vdelay~` の呼び出しそのものである `let` だけである（それ以外は E0818）: `@mem(bulk) let line = vdelay~(^y, d, MAX_ECHO)`。式の中の遅延線を bulk に置くには、`let` に分けて名前を付ける。
新  : `@mem(bulk)` を付けた `let` が状態に集成体を残さなければ E0818（数だけの `prev~`、`let` と同じ段でしか読まない配列など）。集成体でない値（`delay~` の書き位置を含む）と、式の中で呼ぶ flow の状態は bulk に移らない。呼ばれる flow の状態の置き方は、その flow の中の `@mem(bulk)` が決める。
````

例を足す:

````
  ```onsa
  @mem(bulk) let line = vdelay~(^y, d, MAX_ECHO)
  @mem(bulk) let tape: DelayLine[F32, MAX_ECHO] = prev~(^tape).push(x)
  ```
````

## §6.5 属性（`spec/06-functions.md`）

````
今  : 遅延でない `let` の `@mem(bulk)` など
新  : 状態に集成体を残さない `let` の `@mem(bulk)` など
````

## §15.3 ターゲット（`spec/15-modules.md`）

````
今  : # @mem(bulk) の遅延線を bulk 領域へ（§12.4）
新  : # @mem(bulk) の状態を bulk 領域へ（§12.4）
````

## §19.1 未決定（`spec/19-undecided.md`）

次の行を消す（書けるようになるため）:

````
- `init` のクロックの大きな配列（ウェーブテーブル）を bulk 領域に置く指定（今は `@mem(bulk)` を遅延線にだけ付けられる、§12.4）
````
