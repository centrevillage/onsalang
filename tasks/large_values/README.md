# 大きな値の置き場所（S-1543・S-1537）

S-1543（`@mem(bulk)` をどこまで付けられるか）と S-1537（スタックに置く大きな値）の材料（2026-12-28、クラウドの検討。dev `b3425165a` で書いた）。決定は S にあり、ここは理由と例である。

- 仕様の字の案は `spec_text.md`、測った数は `measure.md`、試作と例は `probe/`。
- **このリポジトリの独立の審査と字の監査は、まだ通していない。** 仕様と処理系は変えていない。

## 決定（2026-12-28 02:55、利用者「推奨のまま決める」）

| # | 決めた事 |
|---|---|
| 1 | `@mem(bulk)` は、付けた `let` が状態に残す集成体を全て bulk に置く |
| 2 | 状態に集成体を残さない `let` に付けた印は E0818 |
| 3 | M11-04 の最初（`DelayLine` の前、M11-10 の後）に入れる |
| 4 | スタックに置く 1 KiB 以上の値を `onsa build` で知らせる。置き場所は変えない |
| 5 | 4 は `init`・`reset` の段でも出す |

## `@mem(bulk)`（S-1543）

```onsa
@mem(bulk) let line = vdelay~(^y, d, MAX_ECHO)                        // 今も書ける
@mem(bulk) let tape: DelayLine[F32, 480000] = prev~(^tape).push(x)    // 新しく書ける
@mem(bulk) let old: [F32; 480000] = prev~(^buf)                       // 新しく書ける
@mem(bulk) let table = make_table(sample_rate())                      // 新しく書ける
```

| `let` の中の物 | 置き場所 |
|---|---|
| `let` の値（状態に残る集成体） | bulk |
| 式に書いた `prev~`・`delay~`・`vdelay~` の値・バッファ・初期値（修飾子の付いたもの、`par` の中のものも） | bulk |
| 数・Bool（`delay~` の書き位置など） | fast（今と同じ） |
| 呼んだ flow の状態 | その flow の中の印が決める（今と同じ） |
| 巻き上げの欄 | fast（今と同じ） |

印が E0818 になる形（試作で確かめた）:

- `prev~(x)` のように、残るのが数だけ。
- `let` と同じ段でしか読まない値。`sample` の段の作業用の配列と、`param` で作って `param` の段でだけ読む表。
- 呼んだ flow の状態だけが残る形（`inner~(x)`）。

三つ目の書き方の表は、`sample` の段で読む行を消すと状態に残らなくなり、印が E0818 に変わる。診断に「どの段で読めば残るか」を書くかは決めていない。

比べた案と、採らない理由:

| 案 | 採らない理由 |
|---|---|
| 値がそのまま `prev~(…)`・表である `let` にだけ広げる | `DelayLine` の普通の一行 `prev~(^tape).push(x)` に付かない |
| 大きさで自動に分ける | S-31 で採らないと決めた。短い線まで遅いメモリに行きうる |
| 何もしない | 長い `DelayLine` を使うと、状態の全体を SDRAM に置くしかない |

公開の後に変えにくいのは、何が一緒に移るかである。後で変えると、値は同じでも `SIZE` と `BULK_SIZE` が変わる。呼んだ flow を丸ごと bulk に置く印と、`const` の表を bulk に置く印は、後から足せる。

## スタックに置く値（S-1537）

行の例（字は約束しない）:

```text
note: forms.onsa:131:11: `a` (64 KiB) is on the stack in flow `forms.c_two_steps`, in the stage that runs every sample (§12.5)
```

- 今の写しの知らせは、スタックに乗った 10 の形のうち 5 つでしか出ない。残りは写しでなく、書き手の値そのものである。
- 状態の側に自動で移す案は、10 のうち 8 を消すが、`SIZE` がコンパイラの版で変わり、メモリがその分だけいつも増える。関数の中の値と `init` の途中の値は残る。
- 合計は出さない。見積もりが実際と合わない（`measure.md`）。

一つの印でまとめる案（`@mem(bulk)` に、状態に残らない値も移す意味を足す）も採らない。プラグインでは印が無視され、作業用の配列を置きたいのは速いメモリで、関数の中の値には印を付けられない。

## 実装の覚え

**S-1543**（`probe/bulk.patch`、足す 46 行・消す 11 行）

- 分割（`crates/onsa_core/src/bulk.rs`）は `StateField.bulk` の付いた欄を何でも移せる。足すのは印を付ける側だけだった。
- sema: `FlowLet` に印を持たせ、計画ができた後（`finish_flow`）に、その `let` の中の遅延の節点へ印を広げ、移る物が無ければ E0818 を出す。`checks.rs` の `let delay_line = true` は試作の手抜きで、`MemSite::FlowLet` の形を直す。
- Core: 集成体で、`Part::Own`・`Buf`・`Init`・`Held` か `let` の局所の欄に印を付ける。
- `verify/init.rs` は、移した欄の `init` の種類を `Set` に決め打ちしていた。`param` の段の値は `Later` なので、印の種類を見る形にした。
- 試していない所: 中の `let`（M11-06）と、M11-10 の「段ごとに枝を歩く」形。

変わるテスト: `tests/spec/negative/mem_bulk_e0818.onsa` の `in_expression`・`with_a_modifier`・`with_at` が受理に変わる。`onsa_core` の `bulk_marks_only_the_delay_buffer` は、式の中の遅延も移る前提に直す。足す事例の種は `probe/bulk/`。

字だけ直す所: `tasks/diag-codes.md` の E0818 の行、`explain` の E0819（「an `@mem(bulk)` delay」）、`spec/foreign-forms.toml` の `bulk_attribute` の前の注、`tasks/usability/std.md` の「今の言語でできないこと」、`onsa_sema` の `flow/plan.rs` の doc コメント。

**S-1537**（`probe/stack.patch`）

- 試作は `crates/onsa_core/src/lower/stack.rs`。置き場所の無い集成体の `Let` と、集成体の一時の値を拾う。本番は `crates/onsa_driver/src/copies.rs` の隣に置き、写しの行と同じ値なら一行にまとめる。
- 名前の無い値（`__t` など）の出し方は、S-1538 の 4 に合わせる。複製と総称の実体は一番大きい物で一行にする（S-1520 と同じ）。
- 余分に出る形: C のコンパイラが後で消す値（配列の遅延の引数、clang では途中の `return` も）。
- 出ない物: C の後端が足す配列。W10 の出力の口（294 チャンネル）の約 7.4 KB がこれに当たる。

## 未起票の見つけ物

flow の `par` の本体に配列の添字の計算を書くと、その計算が複製ごとの巻き上げの欄（§11.3）になる。`par i in 0..<1000 { if i == 0 { x } else { old[i - 1] } }` の flow の状態は 12,004 バイトで、本体を `fn` に出すと 4,004 バイトになる。同じ記録は S・R の中に見つからなかった。

2026-12-28、S-1571 と S-1572 として起票し、決めた（利用者、クラウドの検討）。材料は `tasks/par_index/`。
