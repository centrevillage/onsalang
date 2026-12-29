# 仕様の字の案（S-1543）

- 基: dev `4231bfb40` の `spec/`。第 1 版（基は `b3425165a`）を、2026-12-29 の範囲の決定と字の監査の指摘で書き替えた第 2 版。
- 「今 / 新」は行の中の一部の置き換え。「足す」は示した行の次に足す。当てた写しは `target/notes/307/m1104/u0/patched/`、差分は `target/notes/307/m1104/u0/spec.diff`。
- S-1537 は仕様を変えない。

| 決定 | 字の在りか |
|---|---|
| S-1543 の 1（移る範囲。2026-12-29 の補い） | §12.4 の **bulk** の行と例。帰結の字は §12.1、§12.4 の **fast** の行、§15.3、§17.6 |
| S-1543 の 2（E0818。2026-12-29 の補い） | §12.4 の `@mem(bulk)` を付けられる行。帰結の字は §6.5 |
| S-1543 の 3 とこの決定で解ける未決定 | §19.1 の行を消す |
| S-1597（OPEN、細部、仮の扱い: 宣言の段で判定） | §12.4 の `@mem(bulk)` を付けられる行の第 3 文 |

S-1513 の字（`tasks/inner_let/spec_text.md` の 6）は同じ行を触る。当てる時は下の §12.4 の注のとおりに合わせる。

## §12.4 flow の状態の大きさと配置（`spec/12-memory.md`）

「**fast**」の行:

````
今  : `@mem(bulk)` の付いていないもの全て（スカラ、短い遅延線、`init` のクロックの配列を含む）
新  : bulk に置かないもの全て
````

「**bulk**」の行:

````
今  : flow の本体で `@mem(bulk)` を付けた `let` の遅延線（`delay` / `vdelay` のバッファ）。
新  : flow の本体で `@mem(bulk)` を付けた `let` が束縛する名前の欄と、その `let` の修飾の名前（§11.6）が付く欄のうち、値が集成体（§12.7）のもの（`prev~` の欄は保存する値で見る）。外部 SDRAM などに置く。`delay~`・`vdelay~` のノードと `par` の複製の入れ物は一つの欄と数えず、中の欄を一つずつ見る。子の flow の `State` と巻き上げの欄は含まない。
````

S-1513 の字も当てる時は、頭を「flow の本体とその中のブロックで」にする。

「`@mem(bulk)` を付けられるのは」の行:

````
今  : `@mem(bulk)` を付けられるのは、値が `delay~` / `vdelay~` の呼び出しそのものである `let` だけである（それ以外は E0818）: `@mem(bulk) let line = vdelay~(^y, d, MAX_ECHO)`。式の中の遅延線を bulk に置くには、`let` に分けて名前を付ける。
新  : `@mem(bulk)` は flow の `let` にだけ付けられる。ほかの `let` と `const` に付けたものと、bulk に置くものが一つも無い `let` に付けたものは E0818。一つも無いかは、flow の宣言どおりの入力の段で、定数の式を評価する前に判定する（§11.3 の埋め込みの段の組ごとにも、上限で `init` の式に戻るかにもよらない）。
````

上の行の次（`@mem(...)` の値の行の前）に足す:

````
  ```onsa
  pub flow block(x: F32 at sample, d: F32 at sample, c: Bool at sample, k: U32 at sample) -> F32 at sample {
    @mem(bulk) let line = vdelay~(^y, d, MAX_ECHO) // line.buf は bulk、line.w は fast
    @mem(bulk) let old: [F32; N] = prev~(^now)
    @mem(bulk) let table = make_table(sample_rate())
    @mem(bulk) let h = big~(x).when~(c) // big は配列を出す flow。h.held は bulk、big の State は移らない
    let y = x + 0.5 * line
    let now: [F32; N] = [y, old[0], old[1], old[2]]
    old[3] + table[k % 8] + h[3]
  }
  ```
````

## §12.1 記憶域（`spec/12-memory.md`）

「`onsa interface` は、各型について…」の段落:

````
今  : bulk が有効なターゲットではバッファが bulk 領域へ移り
新  : bulk が有効なターゲットでは bulk に置く欄が bulk 領域へ移り
````

## §6.5 属性（`spec/06-functions.md`）

「付けられる場所の中での意味の条件と値の誤りは…」の行:

````
今  : 遅延でない `let` の `@mem(bulk)` など
新  : bulk に置くものが無い `let` の `@mem(bulk)` など、§12.4
````

## §15.3 ターゲット（`spec/15-modules.md`）

````
今  : # @mem(bulk) の遅延線を bulk 領域へ（§12.4）
新  : # @mem(bulk) の欄を bulk 領域へ（§12.4）
````

## §17.6（`spec/17-examples.md`）

「`voice` に `@mem(bulk)` の遅延線があるとき…」の行:

````
今  : `voice` に `@mem(bulk)` の遅延線があるとき
新  : `voice` に `@mem(bulk)` を付けた `let` があるとき
````

## §19.1 未決定（`spec/19-undecided.md`）

次の行を消す（書けるようになるため）:

````
- `init` のクロックの大きな配列（ウェーブテーブル）を bulk 領域に置く指定（今は `@mem(bulk)` を遅延線にだけ付けられる、§12.4）
````

## 同じ決定で直す要のある文（仕様の外。`spec/foreign-forms.toml` を含む）

- `spec/foreign-forms.toml` の `bulk_attribute` の `rule`「遅延線を bulk に置くには `@mem(bulk)` と書く」と、その上の注「値が遅延の呼び出しでない `let` では E0818 が残る」。
- `crates/onsa_syntax/src/foreign/rows.rs` の「the storage of a delay line is written」「a delay line is put in the bulk storage」。
- `crates/onsa_sema/src/flow.rs` の「requires a call of `delay~` or `vdelay~` as its whole value」と `MemSite::FlowLet { delay_line }`（fn の `let` にも出る文）。
- `crates/onsa_diag/explain/E0819.md` の「a flow with an `@mem(bulk)` delay」、`E0820.md` の「mark the delays」。
- `crates/onsa_sema/src/flow/plan.rs` の「The delay whose buffer is marked」、`crates/onsa_core/src/lower/flow/mod.rs` の「The buffer of a delay marked」、`lower/flow/tests.rs` の `bulk_marks_only_the_delay_buffer`。
- `tasks/diag-codes.md` の E0818 の行「値が `delay` / `vdelay` でない `let` の `bulk`」。
- `tasks/usability/std.md` の「`@mem(bulk)` を付けられない（E0818）ので」。
- `tasks/usability/README.md` の行「`@mem(bulk)` を遅延線のほかに使えない」（参照先の §19.1 の行は消える。測った記録の表なので、直すかは親が決める）。
- `design/04-core.md` の「印の付いた `.buf` を生成する struct `__Bulk` へ移す」「`__Bulk` は欄の順に、自分の `.buf`」。
- `crates/onsa_syntax/src/attrs.rs` の doc「the storage of a delay line or a constant (§12.4)」。
- `tests/spec/negative/mem_bulk_e0818.onsa`（と `.fix1`）ほかの事例はテストの担当（受理に変わる: `in_expression`・`with_a_modifier`・`with_at`。E0818 のまま: `prev_value`・`call_of_a_flow`。見出しの注）。`tests/spec/flow_syntax/mem_attribute.onsa` の見出しの「E0818 for a `let` that is not a delay」。
- `tasks/inner_let/spec_text.md` の 6 の「今」（`let` の遅延線）は、この字の後に無くなる。外の `let` の印が中の `let` の値に及ぶかは M11-06 の字で決める。
