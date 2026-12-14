# W10 の前の重い 6 件の独立のレビュー（2026-12-14）

- `blind-A.md`（S-1287）、`blind-B.md`（S-408、S-640・S-1124）、`blind-C.md`（S-1345、S-647 と S-636・S-645・S-657）: 推奨を伏せた版。`make_blind.py` が下書きから作り、表の外の伏せ漏れを手で除いた。
- `brief.md`: 三つの助言の担当に共通の指示（onsa-advisor の定義と `rules/criteria.md` の 7 章、model fable）。読む木は dev 844f01bb。
- `A/`・`B/`・`C/`: 段 1（`answer1.md`、伏せた版から選ぶ）と段 2（`answer2.md`、全文と突き合わせ）。どの担当も段 2 で段 1 の選択を変えていない。
- `*/repro/`: 再現の入力。答えの中の `/tmp/advA/`・`/tmp/advB/`・`/tmp/advC/` は、それぞれ `A/repro/`・`B/repro/`・`C/repro/` に当たる。ビルドの出力と実行ファイルは除いた。`C/repro/` の `g1/`・`g2/` の木は FIFO や UTF-8 でない名前を含むので写さず、`g2/` は `C/repro/scripts/mk2.sh`、`g1/` は `probe/w10-g1/make.sh` で作る。
- 結果: 6 件とも案は推奨と一致し、割れたのは細部。下書きの直しと記録は `w10/` の各下書きの末の「独立のレビュー」の節。
