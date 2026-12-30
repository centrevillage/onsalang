# 包みは分けた位置で `beat` を進めない: 仕様の字、`playhead~` の doc の一行、手引きの一行の案（S-1604、M11-04）

出所: S-1604 の決定、下書き `decisions/S/S-1604.draft.md`（細部の D1・D2、独立のレビューの「仕様の字の範囲」）、今の字（dev `24553983b`）。
`spec/`・`std/`・`tasks/manual.md` はまだ直さない。字数は「今」と「新」で変わる部分のもの。

## 1. 仕様の字

### 1.1 §14.3「ホストの情報」の `beat` の例外（73 字 → 38 字）

今:

```
`beat` は、再生中に呼び出しを分けた位置では、`tempo` に書く値で進めた拍である。ほかの種類は、ホストが次に知らせるまで同じ値を書く（C の API の外の層。C の API と `render`・`onsa test` は値をそのまま渡す）。
```

新:

```
どの種類も、ラッパーが分けた位置でも、ホストが次に知らせるまで同じ値を書く（C の API の外の層。C の API と `render`・`onsa test` は値をそのまま渡す）。
```

### 1.2 §14.3「ノートとボイス」の `START` の選び（61 字 → 77 字）

`START` の選びは進めた位置の拍のままで、1.1 の後は `@host(beat)` に書く値と違いうる（分けた位置の再開では、`beat` が頭の 0 を読んでも `CONTINUE`）。今の「`beat`」は書く値とも読めるので、言い直す。

今:

```
`transport.Event` の入力には再生の状態の変化を写す（動き出した位置の `beat` が 0 なら `START`、それ以外は `CONTINUE`、止まると `STOP`）。
```

新:

```
`transport.Event` の入力には再生の状態の変化を写す（ホストの知らせから動き出した位置まで `tempo` で進めた拍が 0 なら `START`、それ以外は `CONTINUE`、止まると `STOP`）。
```

### 1.3 §11.6 の C の API の、呼び出しを分ける項（113 字 → 53 字）

今:

```
（`params` が同じとき。`param` は状態を持たず、位相のカウンタはホストの区切りに依らない。`@host(beat)` の値はラッパーが分けた位置で進めるので、それを読む flow の出力は最後の桁が変わりうる）
```

新:

```
（`params` が同じとき。`param` は状態を持たず、位相のカウンタはホストの区切りに依らない）
```

### 1.4 §11.7「ホストの情報」（61 字 → 21 字）

今:

```
ラッパーがその呼び出しの最初のサンプルの時点の値を書く（`beat` は、呼び出しを分けた位置では進めた値、§14.3）。
```

新:

```
ラッパーがホストの値を書く（§14.3）。
```

### 1.5 §14.4「テンポと再生の状態」（73 字 → 127 字）

今:

```
再生中は `beat` を `tempo` で、`bar_start` を小節（`sig_num × 4 / sig_den` 拍）ごとに進める。
```

新:

```
再生中は、AudioWorklet の `process` の一回の頭と `setTransport` の位置でだけ、`beat` を `tempo` で、`bar_start` を小節（`sig_num × 4 / sig_den` 拍）ごとに進める。
```

`setTransport` の位置を入れるのは、決定の「`setTransport` の位置では、その位置の値を書く（今と同じ）」のため。「`process` の頭だけ」と書くと、`{ tempo }` だけの知らせの位置で拍を進めないと読める。

### 1.6 ほかの文

§14.3・§14.4 のほかの区切り（フェードの終わり、列が足りないとき、`_reset`、`_process` が 1 を返した後、再生中の起動）には、分けた位置で進める事を前提にした字は無い。
呼び出しの途中の `_reset` の後の位置 0 は、1.1 の「分けた位置でも、ホストが次に知らせるまで同じ値」に入り、S-1617（OPEN）の仮の扱い（頭の拍）と同じになる。

## 2. `std/transport.onsa` の `playhead` の doc の一行

今: 無し。

置き場所は、「Pass on the three inputs as the flow that is exported got them:」の段落（コード例の二行）の後で、「The beat is a thousandth of a sample ahead.」の段落の前。前後を `///` の空の行で分け、一つの段落にする。

新:

```
/// Like the wrappers of `onsa build` (spec §14.3), a caller of the C API that
/// splits a call does not move `beat` on at `tempo` for the later parts.
```

## 3. 手引きの項（`tasks/manual.md` の「拍で鳴らすシーケンサー（S-1542）」に足す一行。見出しの ID を「S-1542・S-1604」に）

今: 無し（項は「段の変わり目だけを見ると、一段に収まるループは二回目から鳴らない。」で終わる）。

新（その後に続ける行）:

```
  AudioWorklet のページは、`setTransport` の `beat` を再生を始めるときと、飛びとループのときだけ送り、テンポの変化は `{ tempo }` だけで送る。下がるテンポの途中でページ自身の拍を送ると、包みが進めた拍より手前になることがあり、`playhead~` はそれを戻りと読む。
```

## 4. 同じ決定で直す要のある他の文

| 所 | 今の字 | 扱い |
|---|---|---|
| `crates/onsa_tests/tests/clap_recover.rs` の `a_flow_with_no_audio_input_is_not_faded_and_its_events_keep_their_frames` | 「at frame 3000, so the first interval starting on a nonnegative beat begins at 4096.」と、期待値 `(4096..9000)` | **決定と下書きの 2 件の外の 3 件目。** 一回の呼び出しを包みが分けた形なので、どの区間も頭の拍 −0.125 を読み、出力は空になる（読んだだけで、回していない）。実装の単位で直す。`tests/pipeline/clap_recover/fx.onsa` の `count_ev` の注も合わせて見る |
| 同じファイルの `the_beat_of_a_cut_is_moved_on_by_the_frames_since_the_position_of_the_information`、`a_transport_event_gives_new_values_from_its_frame_and_the_beat_goes_on_from_there` | 分けた位置の拍の期待値と、テストの名前 | 実装の単位で直す（下書きの 2 件） |
| `tasks/W/M11-04.md` の S-1604 の持ち越し | 「`clap_recover.rs` の 2 件の期待」 | 3 件（親） |
| `decisions/S/S-1495.md` の決定の 3 | 「再生中は包みが `beat` を `tempo` で、`bar_start` を小節（`sig_num × 4 / sig_den` 拍）ごとに進める。最後の変化から数え、呼び出しごとに足さない。」 | S-1481 の 10 と同じ形の補い（進めるのは `process` の一回の頭と `setTransport` の位置）を足す（親） |
| `decisions/S/S-1542.md` の決定の 5 | 「言語、C の API、包みは変えない。」 | S-1604 で包みの分けた位置の値は変わる。補いを足すかは親 |
| `issues/RF/RF-34.md`（OPEN）の内容 | 「フェードの終わりで呼び出しを分けない（起動と復帰の直後、`@host(beat)` が次の分かれ目まで違う）」 | 実装の後は `beat` の違いが無くなる。実装の単位で補う（親）。`tasks/W/M6-06.md`（DONE）の同じ文は記録 |
| `tasks/beat/README.md` の「結論」 | 「言語と包みは変えない。M11-04 で入れる。」 | 決定の前の材料の記録。直さない案 |
| `tasks/beat/std_text.md` | U3 で了承した doc の字 | 記録。直さない（足す行はこのファイルの 2） |
| `runtime/c/plugin/onsa__plugin.h`・`runtime/js/onsa_worklet.js` の注 | 「Always advance from the last transport position, never from a rounded result at an earlier cut.」、「Advance from the last change, never from an intermediate call.」 | 実装の単位で合わせる |

直す要の無い所: `spec/tools.md`（拍の進みの字は無い）、M12 の作業と `tasks/release1/`（VST3・AU は共通の `onsa__plugin.h` に乗り、分けた位置の拍を書いた字は無い）、`tasks/phase2.md` の「拍の進め方…はそのまま使える」、`crates/onsa_tests/tests/data/worklet/` の注と期待値（区切りの中で拍を進めた値を読む形は、`setTransport` の位置だけ。読んだだけ）。

## 問い（決定から字が一つに決まらない所）

1. 手引きの「飛びとループのときだけ」は、再生の始まりを含まない。ページは §14.4 の例のように `{ beat: 0, playing: true }` で始める。「再生の始まり、飛び、ループのときだけ」にするか。案の字は決定のまま。
   → 親（2026-12-30）: 含める。3 の字を「再生を始めるときと、飛びとループのときだけ」に直した。
2. 1.4 の「ホストの呼び出しの最初のサンプルの時点の値」は、呼び出しの途中の知らせ（CLAP の transport のイベント、`setTransport`）の後の値に当たらない（§14.3 への参照に任せる）。常に当たる形は「ラッパーがホストの知らせた値を書く（§14.3）」だが、サンプルごとの値でない事が字から消える。

## 監査の後の直し（2026-12-30、親。監査 onsa-docs）
- 1.1: 「変えず、」を取った。1.4: 問い 2 は「ラッパーがホストの値を書く（§14.3）」（一つの呼び出しの間は変わらない事は §11.3 から導ける）。1.5: 字数の数え直し。
- 2: 「呼び出しの全体の頭の `beat` を渡す」は、ループの端や途中の知らせで分けた後に新しい拍を渡す形（包みもそうする）に合わないので、「後の部分で `tempo` で進めない」に改めた。
- 3: 下書きの表（20 ms ごとは 0 回、100 ms ごとは 20 回）に合わせて「手前になることがあり」。見出しに S-1604。
- 実装へ: 決定の形の手本 `target/notes/308/gap_s1604/probe/web3/` は `bar_start` を分けた位置の拍で求めていて、決定（`bar_start` も変えない）と違う。実装は `bar_start` も変えない。3 件目のテストと `tests/pipeline/clap_recover/fx.onsa` の `count_ev` の注も直す。
