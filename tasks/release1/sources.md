# 外の事情と出典

2026-12-30 に読んだ。写しの日付が分かる物は書いた。記事は二次の情報で、公式の文ではない。

| 事 | 中身 | 出典 |
|---|---|---|
| VST3 の使用許諾 | 3.8 から MIT。前の GPLv3 と独自の許諾は終わった | <https://steinbergmedia.github.io/vst3_dev_portal/pages/VST+3+Licensing/VST3+License.html> |
| VST の名前とロゴ | 使うかは自由。使うなら帰属の文「VST is a registered trademark of Steinberg Media Technologies GmbH.」と、初出の ® | <https://steinbergmedia.github.io/vst3_dev_portal/pages/VST+3+Licensing/Usage+guidelines.html> |
| VST3 の C の API | v3.8.1（2026-08-11）。一つのヘッダ。BSD 三条項の形の使用許諾 | <https://github.com/steinbergmedia/vst3_c_api> |
| VST3 のつまみの番号 | プラグインは `0`〜`0x7FFFFFFF`。`0x80000000` 以上はホストの物。段のある値の写しの式も同じ所 | <https://steinbergmedia.github.io/vst3_dev_portal/pages/Technical+Documentation/Parameters+Automation/Index.html> |
| AUv2 の今 | 「AUv2 is in maintenance mode, and it’s recommended that you adopt the AUv3 API for new development.」（写し 2026-12-08） | <https://developer.apple.com/documentation/audiotoolbox/hosting-audio-unit-extensions-using-the-auv2-api> |
| Logic の対応 | Apple silicon の Logic Pro は、AUv2 と AUv3 の多くを読む（写し 2026-12-18） | <https://support.apple.com/102082> |
| 束の署名 | `.component` と `.vst3` を人に配るには Developer ID。Apple の技術の担当の答え。多くは手で署名する | <https://developer.apple.com/forums/thread/795521> |
| ホストの対応 | CLAP を読まないのは Cubase、Nuendo、Live、Logic、Pro Tools など（2026-10-27 の記事） | <https://sonore.dev/blog/plugin-formats-clap-vst3-au-aax-lv2/> |
| 包みの行数 | cplug `b8b964b`（2025-11-17）: CLAP 931、VST3 2,654、AUv2 1,613 行。MIT か public domain | <https://github.com/Tremus/cplug> |
| clap-wrapper | 0.18.0（2026-11-19）。MIT。CMake 3.21、C++17、VST3 SDK、AudioUnitSDK が要る | <https://github.com/free-audio/clap-wrapper> |
| libDaisy | v9.0.0。MIT。`core/Makefile` は `-std=gnu11`。読んだのは `d74d16d`（2026-12-14） | <https://github.com/daisyaudio/libDaisy> |
| Daisy Seed 3 | Cortex-M7 480 MHz、65 MB RAM、8 MB flash、ピンは前の Seed と同じ | <https://docs.daisy.audio/hardware/Seed3/> |
| igb_sdk、igb_spec | 公開。読んだのは `igb_sdk` の `50d6eef`（2026-09-29） | <https://github.com/centrevillage/igb_sdk>、<https://github.com/centrevillage/igb_spec> |
| MCP の今の版 | 2026-07-28。`initialize` が無くなり、`server/discover` が要る。要求ごとに版を書く | <https://modelcontextprotocol.io/specification/2026-07-28/changelog> |
| MCP の stdio | 一行に一つの JSON-RPC。標準出力には MCP の字だけ。古いサーバへの当たり方の決まりは客の側 | <https://modelcontextprotocol.io/specification/2026-07-28/basic/transports/stdio> |
| WebMCP | Chrome 149〜156 の試験。主な AI はまだ使っていない（2026-07 の記事） | <https://www.spronta.com/blog/state-of-webmcp-july-2026/> |
| hvcc の外の生成器 | Python の部品を `-G` で呼ぶ。生成した C の置き場と入出力の数を受け取る | <https://wasted-audio.github.io/hvcc/docs/03.gen.external.html> |
| RNBO の書き出し | VST3、AU、Max、Raspberry Pi、Web、C++。遠くの機械で組んで返す | <https://rnbo.cycling74.com/learn/export-targets-overview> |

## リポジトリの中の出典

- onsalang `56468b07e`: `tasks/phase2.md`、`tasks/stages.md`、仕様の §14.2・§14.3・§15.3・§15.5・§17.5・§18.2・§19.1、`decisions/D/D-19.md`、S-580〜S-583・S-585・S-826・S-841・S-1383・S-1452・S-1459・S-1473・S-1483・S-1508、A-13、`runtime/c/plugin/`、`crates/onsa_web`、`crates/onsa_backend_c`、`.github/workflows/ci.yml`。
- onsa-kobo `605cd5f`: `docs/plan.md`、`docs/design/onsalang.md`、KT-14、KT-19、KD-5・KD-7・KD-9・KD-10・KD-16・KD-25・KD-32、`app/src/compiler/export.ts`。
