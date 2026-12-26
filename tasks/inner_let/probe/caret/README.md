# `^名前` を `let` に分ける形

`pairs.onsa` は値の比べ。`reject/` は `onsap check` の結果。

| ファイル | コード |
|---|---|
| `loop_self.onsa` | E0801 |
| `loop_two.onsa` | E0801 |
| `loop_nested_block.onsa` | E0801 |
| `loop_delay_length.onsa` | E0801 |
| `loop_nested_delay.onsa` | E0801 |
| `flow_arg_a.onsa` | E0801 |
| `flow_arg_b.onsa` | E0801 |
| `flow_arg_two_steps.onsa` | E0801 |
| `cond_a.onsa` | E0801 |
| `cond_b.onsa` | E0801 |
| `branch_a.onsa` | E0811 |
| `branch_b.onsa` | E0811 |
| `outside_the_delay.onsa` | E0801 |

`branch_*` の E0811 は、今の処理系が枝の部品を全て誤りにする規則による。M11-10 の後は「`^名前` で選ぶ枝」の E0811 になる。
