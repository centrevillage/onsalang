# 試作と例

決めた形の値と、今の試験への当たりを見るための物。審査を通していないので、そのまま取り込まない。

- 当て方: dev `22056315` で `git apply tasks/slow_reset/probe/proto.patch`。`cargo build --release -p onsa_cli`。
- 中身: `reset_if~` が使う初期化（`_reset_kept`）で、`sample / N` の刻みが書く欄と、配る配列を戻さない。一番外の `reset` は今のまま戻す。
- 作っていない所: 参照評価器（`crates/onsa_tests/src/flow_ref`）、`onsa_core` の doc コメント（`_reset_kept` の説明の「at `T.default()`」）、期待値の直し。使わなくなった代入の、読み手の無い欄の整理。

| 例 | 見る事 | 結果 |
|---|---|---|
| `cases/reset_keeps_slow_values.onsa` | 途中と格子の上の初期化、書き換え、割り算、条件の渡し方の三つ、配る配列、イベント、止まった部品、`reset` | 試作で 9 件とも通る。今の処理系では 6 件が落ちる |
| `kick/`（`python3 kick.py <onsa>`、結果は `kick.txt`） | 音の頭の段差と、書き手の避け方 | `README.md` の表 |

## 期待値が変わる試験

`tests/spec` の `reset_if~` のある実行テスト 78 ファイルを、当てる前と後で比べた。

| ファイル | 落ちる件数 |
|---|---|
| `tests/spec/flow_ctlrate/ctlrate_reset.onsa` | 11 |
| `tests/spec/flow_semantics/back_name_in_a_slower_part_s1244.onsa` | 1 |
| `tests/spec/flow_semantics/down_gathered_into_named_slow_input_values.onsa` | 1 |
| `tests/spec/flow_semantics/event_block_values.onsa` | 2 |
| `tests/spec/flow_semantics/event_reset_values.onsa` | 1 |
| `tests/spec/flow_semantics/modifier_block_regress.onsa` | 1 |
| `tests/spec/flow_semantics/modifier_block_twins.onsa` | 2 |
| `tests/spec/flow_semantics/reset_down_stages.onsa` | 1 |
| `tests/spec/flow_semantics/reset_if_block_values.onsa` | 2 |
| `tests/spec/flow_semantics/reset_if_regressions.onsa` | 5 |
| `tests/spec/flow_semantics/reset_if_slow_values.onsa` | 2 |
| `tests/spec/flow_semantics/reset_if_tick_fields_values.onsa` | 3 |
| `tests/spec/flow_semantics/reset_if_values.onsa` | 4 |
| `tests/spec/flow_semantics/reset_ring_order_s1226.onsa` | 1 |
| `tests/spec/flow_semantics/sample_tick_condition_grid_values.onsa` | 1 |
| `tests/spec/flow_semantics/slow_field_reads_outside_conditions_values.onsa` | 5 |
| `tests/spec/flow_semantics/slow_field_reads_s1197.onsa` | 6 |

`crates/onsa_cli/tests` と `crates/onsa_tests` の試験は動かしていない。`reset_if~` の値を書いた物（`reset_if_c_commands.rs`、`flow_ref/reset_tests.rs` など）も変わる見込み。
