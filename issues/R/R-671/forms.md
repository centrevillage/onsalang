# M11-02 の区切り: 残る写しの形（根ごと）

dev `df8fa44f8`（U4df まで）、`target/debug/onsa` をこの HEAD で作り直して測った（2026-12-26）。
試しの入出力は `target/notes/297/m1102/close/` の下だけ（`probe/p.onsa` は最後に回した版、`heldout/`・`W03/`・`W09/` は写し、`u3b/` は U3 の壊す側の入力の写し）。

数の読み方:
- 「回」は 1 回の走り（1 サンプル、1 回の呼び出し）で走る写しの回数。網（`crates/onsa_tests/tests/moves.rs`）の数は `run_copies`（呼び先の分を含む）。
  それ以外は `onsa dump --copies` の行で、排他の腕の行は一つの走りで一つと数えた。大きさは試しの型で 4 KiB（`Line` は `[F32; 1024]` と `U32`）。
- 「知らせ」は `onsa build --target src probe` の note。fn の形は、書き出した flow から呼んだときだけ出る（`e1_flow`・`g3_flow`・`trace_flow` で確かめた）。
  「理由」は U4d の「its place is written at … while it is read at …」か「the arm at … takes the value from another place」が付くか。
- 「避け方」は書き手が書き方で避ける形。「0 確」は probe でその形の写しの行が 0 になったのを確かめたもの、「未」は確かめていないもの。
- 「最小」は意味の上で省けない写しの数（新旧の両方が要る、別の場所へ置く）。最小に届いている形は R にしない（最後の節）。

## 根 1. 値がまだ要るかを見ない（生存）

呼ぶ側が、渡した後に値が死んでいるかを見ない。`move` の頭の写し（U3 の `let h = h0`）は呼ばれる側で常に走る。
今までの手当て: U3（頭の写し）、K2d（書き戻しの無い `reuse`）、試し (b)（生存の解析、止めた）。直すなら: 呼ぶ側の判定（`lower/homes.rs` の `writer`・`Scan::spent`）と U3 の `pass_params` に生存を足す後段（297 回目の判断の「(a) が残した写しだけを生存の解析で消す」案）。

| 形 | コード | 出所 | 今（最小） | 知らせ・理由 | 避け方 |
|---|---|---|---|---|---|
| tmp_arg | `chew(T.new(), v)`（`chew` は `move p` を書いてスカラを返す） | 網 LIVE_P1、U3 の新しい類 | 1（0） | 呼び先の頭の行、理由なし | 無し（呼び先を `inout` で受けて書く形に変える。未） |
| dead_arg | `let a = push(Line.default(), v); chew(a, v)` | 網 LIVE_MEMO | 1（0） | 同上 | 同上 |
| chew_dead・peek_dead | `let y = chew(s.h, v); s.h = T.new()` | 網 LIVE_P1・P2 | 1（0） | 同上 | 同上 |
| chain4 | `let a = push2(l, v); let b = push2(a, v); …`（4 段） | 網 LIVE_P1、K2d の記録だけ（一つおき） | 2（1） | 理由なし | `var n = l; n = push2(n, v)` を 4 回で 1（0 確の形は無い。1 が最小） |
| 一時を `move` へ | `calls_values.onsa` の 8 B の形 | U3 の結果の新しい類 | 1（0） | 1 KiB 未満 | 未 |

## 根 2. 書き戻しが複数の道にある（腕ごと・早い出口の前）

K2 の判定は「書きから戻す写しまでの区間」で、戻す写しが一つの区間に無い形を断る（2026-12-25 の利用者の判断で写しが残る側）。
今までの手当て: K2b（閉じ）、試し (b) では 0 になった（e1・e2・`join_read`）。直すなら: `lower/homes.rs` の `back`（閉じ）を道ごとの閉じの集合に広げる（区間の試しのまま）。

| 形 | コード | 出所 | 今（最小） | 知らせ・理由 | 避け方 |
|---|---|---|---|---|---|
| e1（腕ごと） | `let n = push(l, x); if c { l = n } else { l = n }` | K2 の e1、網 K2 の k07=3 | 3（0） | 3 行、理由なし（`e1_flow`） | `l = n` を腕の前に一度（0 確） |
| e2（早い `return` の前） | `let n = push(l, x); if x > 3.0 { l = n; return 0.0 }; l = n` | K2 の e2、k08=3 | 3（0） | 理由なし | `l = push(l, x)` を先に（0 確） |
| join_read | e1 の後に `n.buf[0]` | 網 LIVE_MEMO | 3（0） | 理由なし | `l = push(l, x); l.buf[0]`（0 確） |
| k06 | `let n = push(old, y); if x > 3.0 { return 0.0 }; l = n` | 網 K2 | 2（1） | — | 未 |
| while_upd | 輪の中 `let n = push(l, x); if … { break }; l = n` | 網 LIVE_MEMO | 2（1） | — | 未 |
| ret_in_loop・ret_in_inner | `var n = l; for … { if … { return x }; n = push(n, x) }; l = n` | 網 LIVE_P2 | 2（1） | — | 未 |
| b05 | `l = if x > 3.0 { return 0.0 } else { push(t, x) }` | 網 K2 | 2 | — | 未 |

## 根 3. 腕の中の値の形（リセットの腕、腕の中の鎖、書かない腕を返す呼び先）

値の末尾が腕で、腕ごとに源の読み方が違う（他の腕が源を読まないリテラル、腕の中の鎖）。Branch の写しか、腕の中の一時の写しになる。
今までの手当て: U2（腕の形）、K2c（タプルの腕）、K3b・U3c（腕を返す fn）。R-670 の 1・2 の残り。直すなら: `homes` の値の末尾の判定（他の腕が源を読まない末尾、K2c の記録だけ）と腕の中の `reuse` の鎖、`lower/result.rs` の `close` の書かない腕（U3c の判断で外した）。

| 形 | コード | 出所 | 今（最小） | 知らせ・理由 | 避け方 |
|---|---|---|---|---|---|
| リセットの腕 | `if x > 2.0 { Line.default() } else { push(old, x) }` | R-670 の 1（2 → 1） | 毎サンプル 1（0） | 出る、理由「the arm … takes the value from another place」 | `var n = l; if c { n = Line.default() } else { n = push(n, x) }; n` の fn（0 確） |
| リセットの `match` | `match cmd { Rec => record(old, x), Hold => advance(old), Clear => Line.default() }` | 別の組 `borrow_match_prev`（154:14、16 KiB） | 毎サンプル 1（0） | 同上 | 同上 |
| 腕の中の鎖 | `if x > 2.0 { old } else { push(push(old, x), x) }` | R-670 の 2（`b3_arm_two_pushes`） | 毎サンプル 3（0） | 3 行、一つに理由 | 二度書く fn を腕に（`twice`・`push2`、0 確） |
| 腕を返す呼び先（リセット） | `match cmd { Rec => { var n = t; …; n }, Hold => t, Clear => Tape.default() }` | 別の組 `tape_command`・`borrow_match_field`（32 KiB） | 呼び先 1 ＋呼ぶ側 1（0） | 出る、Branch に理由、腕の写しは理由なし | `var n = t` を `match` の前に、腕は `n` を書く（`tape_w`、0 確） |
| `make(a)` の腕・`b02` | `if c { make(a) } else { push(a, x) }` | 網 K2 の m01=2・b02=2 | 2 | — | 未 |
| `const` の手数 | `fn reset(move b: B, x) -> B { if b.v[0] < 0.0 { b } else { B { … } } }` を 400 回 | U3 の壊す側 `repro_const_step.onsa` | 今も E0419（手数の上限） | — | 未（§12.5 は写す所を版によるとするので仕様の内） |
| 写して腕・選ぶ呼び先 | `t04_copy_then_arm`・`t05_fresh_reads`・`t08_mid_read`・`u02`・`t03_rev_chain`、`t01_pick(a, b, c)` | 網 K3_G1・G2（j02_pick_else=4 ほか 10 形） | 1〜4 | — | 未 |

## 根 4. 呼び先が `reuse` を断る（早い `return`、輪で引数を読む）

呼び先が仮引数を結果の場所に作れないと、呼び先で 1 回、呼ぶ側（`prev~` や欄から渡す所）でも 1 回写す。
今までの手当て: K3（呼ばれる側）、U3c（`close`）、U4d（理由の位置）。直すなら: `homes::reuse`（K3b）の条件と `lower/result.rs` の `close` の対象（早い `return` の後の `var n = s`）。輪で引数を読む形は、読む要素がまだ書かれていないかを見るので要素の生存になる（根 1 の後段か、書き手の工夫）。

| 形 | コード | 出所 | 今（最小） | 知らせ・理由 | 避け方 |
|---|---|---|---|---|---|
| trace | `if !run { return s }; var n = s; …; n` | U4d メモ 6 章（R の候補）、別の組 74:12・76:11・83:1（4 KiB） | 呼び先 1 ＋呼ぶ側 1 を毎サンプル（0） | 出る、理由あり（`return s` と `n` の読み） | `var n = s; if run { … }; n`（`trace_w`、0 確） |
| scatter | `var n = b; for k … { n.lines[k][b.w] = x + 0.4 * b.lines[(k + 1) % 4][b.w] }` | 別の組 106:11・114:1（16 KiB） | 呼び先 1 ＋呼ぶ側 1（0: 最初の行を一つ退ければ足りる） | 出る、理由あり | `let first = n.lines[0][n.w]` を先に取り、`n` から読む（`scatter_w`、0 確） |
| spin | `var n = p; for i … { n.phase[i] = …p.phase[i]…; n.amp[i] = p.amp[i] * 0.999 }` | 別の組 `borrow_loop_field` 136:17（4 KiB） | 呼ぶ側 1（0） | 出る、理由は呼ぶ側の同じ文（U4d メモの危うい所 2） | `n.phase[i]`・`n.amp[i]` から読む（`spin_w`、0 確） |
| 呼び先の形の網 | `s13_old_after`・`s20_let_copy`・`s24_view`・`s25_return_copy`・`s26_step`・`s27_written`・`s28_indexed` | 網 K3_FORMS（k13=2、k20=2、k24〜k28=2〜3） | 2〜3 | — | 未 |
| s_late | 末尾が頭の写しと別の局所を読む `move` の呼び先 | U3c の記録だけ | 4 | — | 未 |

## 根 5. 古い値の読みを書きの前へ移せない（`old_reads` の葉の制限）

書いた後に古い値を読む形は、読みを書きの前へ移せれば写しが要らない。`old_reads` は添字が局所か定数の要素の読みだけを移す。
移さないのは、添字が古い値自身の欄の読み（`old.buf[old.w]`）と、葉の関数（§12.5 の深さのため、W の全ての末尾が呼び出しのときだけ。U2f）。
今までの手当て: U1・K4（先読みを一つに）。直すなら: `lower/old_reads.rs` の `Scan::leaf`（添字の原子に古い値の欄を許す、葉の関数の条件）。

| 形 | コード | 出所 | 今（最小） | 知らせ・理由 | 避け方 |
|---|---|---|---|---|---|
| 後で `old.buf[old.w]` | `let line = push(old, x); old.buf[old.w]` | 別の組 `borrow_direct_prev`（16:13、16 KiB） | 毎サンプル 1（0） | 出る、理由あり | `let y = old.buf[old.w]` を先に（0 確） |
| 後で `read(old, 3)` | `let line = push(old, x); read(old, 3)` | 試し、R-669 の `c6_read_after_match`、`a5_read_after` | 毎サンプル 1（0） | 出る、理由あり | 同上 |
| 添字が古い値の欄 | `old.buf[old.w % 4]` | 試し | 1（0） | 出る、理由あり | 同上（`old.buf[3]` は今も 0 確） |
| 網の読み後 | `read_after`・`arm_leaf_fn`（1）、`k19`（1）、`g19`（2）、`a10`（2）、`b01`（2）、`k31_keep_old`（1）、`c27`（2）、`fa`（`wrap_after`、2）、`f_push_g`・`f_push_i`（2）、`e_sum`・`e_callee`・`rd`（K4F、1〜2） | 網 K2・K3・K4・U3 | 1〜2（多くは 0） | — | 読みを先に（未） |

## 根 6. 書かれる添字・配列の要素の場所

宛先か源が添字の段を含む場所（`ls[i]`）だと、置き場所の鍵に載らず写す。K1b は添字の段を含む宛先を戻さない（検証器）、K4 の記録だけ（`inout` の数の添字）。
直すなら: `homes` の宛先の鍵に添字の段（同じ添字の式か、書かれない局所の添字）を足し、検証器も同じ鍵に。

| 形 | コード | 出所 | 今（最小） | 知らせ・理由 | 避け方 |
|---|---|---|---|---|---|
| k09 | `for i in 0..<2 { ls[i] = push(ls[i], y) }` | 網 K2（2）・K3（3） | 輪の一回に 1〜2（0） | — | `inout` で受けて書く関数 `pushi(inout ls[i], y)`（0 確） |
| c23・c26 | `s.hs[i] = f01(s.hs[i], v)`（`move` の呼び先） | 網 U3_S1 | 2（0） | — | 同上（未） |
| k28 | `s28_indexed([old, old], c)` | 網 K3 | 3 | — | 未 |
| 書かれる添字 | `let next = put(old, p, x); let y = old[j]; j = 0; b = next` | K4 の記録だけ（`h_var`・`t3`・`t4`・`h5`・`h6`、0 → 1、事例 0 件） | 1〜2 | — | 添字を書く前に読む（未） |

## 根 7. 同じ呼び出しの別の引数が宛先の根を読む

`s.buf = put(s.buf, s.i, x)` は、場所の引数 `s.buf` と同じ呼び出しで `s.i`（宛先の根 `s` の別の欄）を読むので、場所の引数の例外（K1b）が当たらない。
`s.buf = put(s.buf, 3, x)`・`let i = s.i` を先に置く形・`s.h = push(s.h, x)` は 0（probe の `g3_k`・`g3_i`・`g3_line`）。R-668 の `g3` だけが残る。
直すなら: `homes` の場所の引数の判定で、他の引数の読みを書きの前に済む読み（スカラ）として許す。

| 形 | コード | 出所 | 今（最小） | 知らせ・理由 | 避け方 |
|---|---|---|---|---|---|
| g3 | `s.buf = put(s.buf, s.i, x)` | R-668 | 呼び出しに 2（0） | 出る、理由は同じ文の書きと読み（`161:11` と `161:15`。本当の原因の `s.i` を指さない） | `let i = s.i` を先に（0 確） |
| 局所の版 | `var t = s; t.buf = put(t.buf, t.i, x)` | 試し | 3（1） | — | 同上 |
| 欄の一部から全体 | `s.p = w_pair(s.p.h, v)`、`s.h = w_two(s.h, s.h, v)` | 網 U3_NOW（c_pair=2、c_npair=2、c_two2=3） | 2〜3（1） | — | 未 |

## 根 8. 関数の値・包み・タプルの結果・二つの引数・再帰（U3c の「R に一件で」）

`move` の呼び先の `reuse` が、間接の呼び出し・包みの関数・タプルの結果・二つ目の引数を通らない。U3c の判断で R に一件で登録すると決めた束。
直すなら: K3b の `reuse` の伝播（関数の値の型 V-32 は `reuse` を持たない、包みの末尾の鎖、タプルの要素の `reuse`）。

| 形 | コード | 出所 | 今（最小） | 避け方 |
|---|---|---|---|---|
| 関数の値 | `let f = if c { w_ret } else { w_lit }; s.h = f.(s.h, v)` | 網 U3_FV（fv_ret=3、fv_other=2）、U3_MEMO_C（drive_f・drive_c=1、tf・tc=2）、merr=1 | 1〜3 | 直の呼び出しを腕に（`fv_ret_w`、呼ぶ側の行 0 確。呼び先の頭の行は番地が同じなら走らない） |
| 包み | `rt fn wrap_m(move h, v) -> Line { w_ret(h, v) }` | 網 g_wrap・c_wrap・r_wrap=2 | 2 | 包みを既定のモードで受ける（`wrap_b`、0 確） |
| タプルの結果 | `let (h, y) = w_tup(s.h, v); s.h = h` | 網 g_tup・c_tup・s_tup=2 | 2 | `inout` で受けてスカラを返す（`w_tup2`、0 確） |
| 二つの引数 | `c_o(s.h, s.o, v, c)`、`x = p_o(x, y, v, c)`、`w_other(s.h, s.o, …)` | 網 U3C_P1（kc_*=3）、P3（zp・zq・zt=2〜4）、s_other=3 | 2〜4（1） | 未 |
| 再帰・`Option` の包み | `w_rec`（c_rec=3）、`s21_rec`・`s22_even`（r21=1、r22=2）、`n_opt(Some(…))`（g_opt=1）、te=3 | 網 | 1〜3 | 未 |
| 欄への鎖 | `let a = push(l, x); let (n, g) = (push(a, x), 2.0)` | K2c の記録だけ | 2（0） | 未 |

## 根 9. 同じ値を二つの状態の欄に置く（イベントの段の二つの欄）

一つの値を二つの場所に置くので片方が写しになる。W03・W09 は書き手が値を一つしか書かないのに、降下が段をまたぐ欄と `prev~` の欄の二つに置く。
直すなら: flow の降下（段をまたぐ値の欄と `prev~` の状態の欄を一つにする）。`dup2` は書き手が二か所に置く形で、最小 1。

| 形 | コード | 出所 | 今（最小） | 知らせ・理由 | 避け方 |
|---|---|---|---|---|---|
| W03 | `let inbox = post(prev~(^inbox), m)`（`m` は `at event`、`inbox at sample` で読む） | 使用感の W03 `synth.onsa:45:3`、U4d メモ 6 章 | イベントに 1（1 KiB、0） | 出る（「in the stage of an event (once per event)」）、理由なし | 未（書き手の側に避け方は無い見込み） |
| W09 | `let words = put(prev~(^words), edit >> 23, …)`（`at event`） | W09 `seq.onsa:374:3` | イベントに 1（2 KiB、0） | 同上 | 同上 |
| dup2 | `let n = push(s.h, x); s.h = n; s.o = n` | 網 LIVE_MEMO | 2（1） | — | `s.h = push(s.h, x); s.o = s.h`（1 確、最小） |

## 根 10. 生成した写し・一度だけの写し

毎サンプルでない。初期化・リセット・一度だけの fn で、入れ子の配列の既定値を行ごとに写す形と、リテラルの欄に呼び出しの結果を置く形。
直すなら: 既定値と配列のリテラルの C の生成（R-655 の形）、リテラルの欄を呼び出しの結果の場所にする置き場所。

| 形 | 出所 | 今 |
|---|---|---|
| 入れ子の配列の既定値 `struct Bank: Default { lines: [[F32; 1024]; 4], … }` | 別の組 `types.onsa:33:1`、W05 `Tape.default`（`echo.onsa:120:1`） | 初期化・リセットに行ごと（4 KiB × 4、W05 は 2 MiB × 2） |
| 入れ子の配列のリテラル `var out: Wave = [[0.0; SIZE]; LEVELS]` | W04 `tables.onsa:107:19`（`rt` でない fn） | 呼び出しに 8 KiB |
| リテラルの欄に呼び出しの結果 `Rig { st: cues.init(48000.0), … }` | W12 `checks.onsa:45:11` | 一度 345,800 B |
| リテラルの欄に別の値の欄 `Inbox { ring: Inbox.default().ring, count: k.read }` | W03 `synth_test.onsa:44:37`・`61:31`（テスト） | 呼び出しに 1 KiB |
| `@param` の enum の `__ctl` の写し | 別の組 152:1・171:1・164:1 | パラメータの変化に 1 B |

## 根 11. 速さ（2 乗）

| 形 | 出所 | 今 |
|---|---|---|
| 一つの関数に `x = f0(x, k)`（`move`）を 32,000 回 | U3 の壊す側 `repro_quadratic.onsa` | debug の `check` 9.22 秒（`guard.py run 3 120`、ピーク 248 MB。U3 の壊す側で 9.35 秒、4,000 回で 0.19 秒）。借用の `var h = h0` の版も U3 の前から同じ |

直すなら: `verify/aliased.rs` の `alias_write`・`remember`（壊す側の `sample` の上位）。許す案（稀な形、`feedback-rare-quadratic-tolerance`）と並べる。

## 根 12. 検証器の保守的な拒み（写しは無い）

降下はこれらの形を出さないので、生成コードと写しの数は変わらない。手で組んだ Core と、将来に降下の判定を広げたときに当たる。
出所は K1b の「記録だけ」: 丸ごとの書きで失った名が同じ名の欄の書きで戻らない、`if` で選んだスパンのビューを通した書き（K1 の前からの V-21 の限界）、
輪の次の回で使う前に戻す形（差分試験 12 万件のうち 612 件）と入れ子の輪の `break`・`continue` の後（9 件）、書き戻した後の場所の分からないビュー。
直すなら: `verify/aliased.rs`（降下の判定を広げる単位と一緒に）。

## 記録だけの細部（写しは走らない・数え方）

- 呼ぶ側の無い pub の関数の `reuse` の写しはどこにも数えない（K3b の記録だけ、S-1538 の細部）。
- 排他の道の二重の数え（K3b の +64、`k18` の 2 → 3、同じ引数を二度渡す呼び手）。網の数が実行より多い形。
- 網 `state_and_partial_writebacks` の `built`・`partial`・`early`（1）は、新旧を両方読むか別の場所へ置く設計の形。
- `g03`（網 U3_S1 で 1）は、probe の同じ字の fn では 0（網の源は `move` の呼び先を使う版）。R-669 の形としては直っている。

## 要る写し（最小に届いている、R にしない）

`live_other`・`chew_live`・`peek_live`（1: 呼んだ後も元の値が要る）、`two_moves`（2）、`swap2`（3: 入れ替え）、`c_other`・`c_lit_o`・`o_*`・`kr_o_o`・`kn_o_o`・`kd_o_o`（1: 別の場所へ置く）、
`c04`・`c21`・`c24`・`c25`（1: 書く `move` に生きている値や定数を渡す）、`dup_two`（flow で二つの状態、1）、`a5_read_after` は根 5（移せれば 0）。
U3cf の網（`c_echo_*`・`c_mix_*`・`c_step_*`・`run=201` ほか）は U3c の前の数以下で、同じ場所 2〜4・別の場所 1〜3。U3c の網に残る `o_*`・`s_eat_small`・`s_acc` は別の場所の 1。

## 今も 1 KiB 以上が毎サンプル残る形

- 実用の組（使用感の flow W01〜W12）: 0。大きいのはイベントの段（W03 1 KiB、W09 2 KiB）と初期化・一度だけ（W05 2 MiB、W12 345 KB、W04 8 KiB）。
- 別の組 30 形（15 行、dev の前の記録と同じ）: `borrow_direct_prev` 16 KiB（根 5）、`borrow_early_prev`・`trace` 4 KiB × 2（根 4）、`borrow_loop_prev`・`scatter` 16 KiB × 2（根 4）、`borrow_match_prev` 16 KiB（根 3）。
  fn の `tape_command`・`borrow_match_field` 32 KiB × 2（根 3）と `borrow_loop_field` 4 KiB（根 4）は、毎サンプルの flow から呼べば毎サンプル。
- 試しの形: 根 2（e1・e2・`join_read` が 3 回）、根 3、根 4、根 5、根 7 は、`prev~` か毎サンプルの欄に当てれば毎サンプル。

## R の組み直しの案

DONE にできるもの:
- R-664: `taken` は 3 → 0（網 `remaining_sample_copies` の R-664 の行、`dump --copies issues/R/R-664` は init・reset の行だけ）。
- R-669: `p2` の `c0`・`c1`・`c2` と `p6` の `step` は 0、fn で書きと書き戻しの間の `assert`（probe の `r669a`）と `panic` の腕（`g03` の字）も 0。`p2` に残る `c6_read_after_match` は書いた後の読み（根 5）。
- R-670: 4 形のうち 2 の直の鎖（`push(push(old, x), x)`・`let mid`）、3（腕を返す fn）、4（タプルの腕）は 0。残る 1（リセットの腕、2 → 1）と 2 の腕の中の鎖（3）は根 3 の新しい R へ移して DONE。

形を移す・狭めるもの:
- R-668: `g4` は 0。`g3` は 2 のまま、原因は「同じ呼び出しの別の引数が宛先の根を読む」に狭まった（根 7）。番号を残して題と本文を狭めるか、DONE にして根 7 の R へ移す。どちらも形は一つ。

新しい R にする根（重さは見立て、DSP で自然に書くかと毎サンプルの量で）:

| 根 | 形 | 重さ |
|---|---|---|
| 3 腕の中の値の形 | リセットの腕・`match`、腕の中の鎖、腕を返す呼び先、`make(a)`・`b02`、`const` の手数、K3_G1・G2 の 10 形 | 中〜高（リセットの `match` は DSP で自然、別の組で 16 KiB・32 KiB） |
| 4 呼び先が `reuse` を断る | trace、scatter、spin、K3_FORMS の 7 形、`s_late` | 中〜高（`if !run { return s }` は自然、呼ぶ側でも写すので 2 回） |
| 5 古い値の読みを移せない | `old.buf[old.w]`・`read(old, d)` を後に、網の 13 形 | 中〜高（遅延線を書いてから古い値を読むのは自然。読みを先に書けば 0） |
| 2 複数の道の書き戻し | e1、e2、`join_read`、k06、`while_upd`、`ret_in_loop`・`ret_in_inner`、b05 | 中（3 回。e1 の形は知らせに理由が付かない） |
| 6 書かれる添字・要素の場所 | k09、c23・c26、k28、K4 の記録だけの 5 形 | 中（線の配列 `ls[i] = push(ls[i], x)` は自然） |
| 1 生存 | tmp_arg、dead_arg、chew_dead・peek_dead、chain4、8 B の形 | 低〜中（1 回。297 回目の判断の条件「実用の形で (a) が残す大きな写しが出たら後段を作る」をここに書く） |
| 8 関数の値・包み・タプル・二つの引数・再帰 | U3c の「R に一件で」の束（約 25 形） | 低〜中 |
| 9 二つの欄 | W03・W09 のイベントの段、dup2 | 低（イベントごと 1〜2 KiB） |
| 10 生成した写し | 入れ子の配列の既定値・リテラル、リテラルの欄の呼び出しの結果 | 低（初期化・一度だけ。W05 は 2 MiB を init・reset に） |
| 11 速さ（2 乗） | 32,000 回の `x = f0(x, k)` | 低（稀。直す案と許す案を並べる） |
| 12 検証器の保守的な拒み | K1b の記録だけの 5 形 | 低（写しは無い。R でなく後の単位の注でもよい） |

根 1・2 は試し (b) が消した形と重なる（e1・e2・`join_read`・`chain4`・`dup2`）。生存の後段を作るなら一つの R にまとめられる。

## 調べられなかった形・確かめていないこと

- 網の 178 の 0 でない根（表の重なりを含む）は、表ごとに根へ割り当て、上の表に名を挙げた。全てを一つずつ走らせ直してはいない（網は dev の gate で通っている数をそのまま使った）。
- 「未」の避け方（根 2 の k06 以降、根 3 の `make(a)`、根 6 の c23・k28、根 8 の二つの引数・再帰）は確かめていない。
- `fv_ret_w` の呼び先の頭の行が実行で走らないことは、K3a の番地の比べの読みで、C を走らせて確かめてはいない。
- `calls_values.onsa` の 8 B の形（U3 の新しい類）は今の数を測っていない。
- release の速さと生成 C の走る時間は測っていない（写しの回数だけ）。
