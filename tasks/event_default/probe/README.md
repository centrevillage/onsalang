# 試作と例

決めた規則が書けるか、今のコードがどう変わるかを見るための物。約束の形に直していない（環境変数で切り替える、印の名前が仮）ので、そのまま取り込まない。

- 当て方: dev `1354cd6d` で `git apply tasks/event_default/probe/proto.patch`。`cargo build --release -p onsa_cli`。
- **二つに分かれている。** 両方をつないだ物は無い。
  - 構文解析（`crates/onsa_syntax/src/parser/statements.rs`・`signatures.rs`）: `let` の名前か型の後ろと、flow の入力のクロックの後ろの `default 式` を読むだけで、意味は無い。
  - 意味: `python3 expand.py 入力 出力` で `let x default d = e` と `x: T at event default d` を `starts_at(d, e)` に書き換え、`E1=1 E2=1 E4=1 onsa test 出力` で動かす。
- 仕組み: イベントの段の関数を、保存・イベントの出力・初期化をしない形でもう一つ作り（`first_<k>`）、`param` の段の終わりに、「まだイベントが来ていない」印が立っている間だけ、既定の値で呼ぶ。部品には、その呼び出しの中で引数の値がそのまま渡る。`reset`・`reset_if~` は印を立て直す。

作っていない所:

- 新しい誤り（輪に `default` が無い、書けない所、輪の遅延の二つ目の引数、`Default` の求め方、E0419 の出し方）。
- 枝の中の部品（M11-10）。止まっている枝の入力の初期値、つまみで選び直した時の計算は、字だけで決めた。
- `prev~(e)` の `e` が計算した値の時の最初の出力（試作は型の既定）。
- `reset_if~` の後の、部品のイベントの入力（試作は型の既定に戻る）。
- 読まない値を計算しない事。複製の中の呼び出しが出すイベント（添字 0 の分だけ計算する）。
- 呼び出しの出力を自分に戻す輪（`let c = two~(e, prev~(^c, 5))`）の始まりは、字では型の既定、試作は 5。

| 例（`cases/`） | 見る事 | 結果 |
|---|---|---|
| `default_on_let.onsa.txt` | 決めた形のテスト 12 本（音量、トグル、数え、表、番号、入力、部品へ渡す、`!playing`、つまみとの式、留める値、初期化の後、`prev~(note, 255)`） | 試作で全て通る。書き換えた `default_on_let_expanded.onsa` は、今の処理系では 10 本が落ちる |
| `default_spec_example.onsa.txt` | 仕様の例（`before_first`、`first`） | 試作で 3 本とも通る |
| `default_part_input.onsa.txt` | 部品の入力の `default` と、渡した値 | 試作で通る |
| `slow_reset.onsa` | `sample / N` の値の、`reset_if~` の直後（S-1567） | 今の処理系の値を書いた物で、通る |

`.onsa.txt` は今の処理系では読めない。使用感のテスト 7 本も `default` で書き直し、試作で 65 件が全て通った（書き直した物は置いていない）。
