# Onsa のアダプタ（igb_daisy で flow を鳴らす）

`igb_sdk` の作業の下書き。公開のリポジトリなので、Onsa の側の公開の約束（`onsa_flow` の表、`onsa_flows.h`、`<p>_param_from_unit` などの関数、`adapter.toml`）だけを使う。読んだのは `50d6eef`（2026-09-29）。

## 作る物

`onsa_adapter/`（置き場は仮）に、`adapter.toml`・`target.toml`・`igb_onsa.hpp`・`main.cpp`（見本）・`CMakeLists.txt` の断片・`README.md`。
既にある機器のプロジェクトに足す物とする。igb_sdk には、起動のコード、リンカの設定、時計の設定が無いので、見本だけでは機器に入らない。`README.md` に、使う側に要る物の一覧（49.152 MHz の音の時計、割り込みの登録、`.itcm`・`.dtcm`・`.sdram_bss` の節）を書く。
CMake の断片は、`onsa_flows.json` の `cflags` とファイルの一覧を `string(JSON …)`（CMake 3.19 から）で読み、flow の名前を書かない。igb_sdk を自分の木の中に持つ人は `adapter = { path = "igb_sdk/onsa_adapter" }` と書く。写さないので、igb_sdk の更新にそのまま付いていける。これは `onsa.toml` が igb_sdk を含む木の根にある時だけ書ける（`..` は書けない）。ほかの形では、このフォルダを自分のパッケージに写す。

| 部品 | 中身 | 使う物 |
|---|---|---|
| 音 | `AudioSai1` の callback（`int32_t` の左右交互、`size` は両チャンネルの合計）を、チャンネルごとの `float` に分けて `process` を呼び、戻す。24 bit は 32 bit の上に詰まっているので、`2^-31` を掛けるだけでよい。戻す時は、下は −1、上は `float` で表せる一番大きい値（`2^31 − 128`）で止め、NaN は 0（`+1.0 × 2^31` は `int32_t` に入らず、C では未定義。PC で試すと音が反転する） | `igb_daisy/periph/audio_sai1.hpp`・`audio_pcm3060.hpp` |
| 置き場 | 状態は DTCM か SRAM、bulk は SDRAM。作業の `float` は塊の大きさ × チャンネル | `igb_daisy/periph/sdram.hpp` |
| つまみ | ADC → `value_stabilizer` → 連続の物は `<p>_param_from_unit`、段のある物は等幅に分ける。値が変わった塊でだけ `params` を渡す | `igb_util/value_stabilizer.hpp` |
| ノート | UART の MIDI を `midi.Message` に詰め、塊の頭に置く | `igb_sdk/util/midi.hpp`・`midi_usart.hpp` |
| 時計 | `transport.Event` と `@host(tempo)` に、外の時計から。出来るまで、`adapter.toml` の `host` は空にする | `igb_sdk/seq/syncable_mod_clock.hpp`（後でよい） |

## 気を付ける所

- 音の割り込みは ITCM で動かし、QSPI に置いた newlib の関数を呼ばない（`igb_util/dsp/loop_buffer.hpp:152`・`:293`、`q32_pos.hpp:14` の注記）。生成した C は、`expf`・`sinf` など、`memcpy`・`memset`、`panic = "poison"` なら `setjmp` を呼ぶ。
  - 超越関数: `math = "onsa"`（onsalang M12-09）で、生成した C の中の関数になる。`sqrtf` は命令になるが、`errno` のための呼び出しが残る事がある（`-fno-math-errno` で消えるかを見る）。
  - `memcpy`・`memset`: リンカの設定で ITCM に置く。生成した C の `.text` も同じ所へ。大きさは一つの flow ごとに見る（ITCM は 64 KB）。
  - `panic` は `"reset"` か `"halt"` にする（`setjmp` を使わない）。`adapter.toml` の `[target]` の `panic` で限る。
  - libgcc: 64 ビットの割り算と、`int64` と浮動小数の変換は、`__aeabi_uldivmod`・`__aeabi_l2f` などの関数を呼ぶ（Cortex-M7 でも。igb_sdk の `q32_pos.hpp` 13〜15 行に同じ注意）。生成した C がこれを出すかは、出来た物の記号の一覧で見て、出すなら ITCM に置く。
- 割り込みの登録（`DMA1_Stream0_IRQHandler` など）は、今のライブラリの決まりどおり、アプリの側に書く。見本の `main.cpp` に置く。
- 生成した C は `-std=c11`、C++ の側とは別の翻訳の単位にする。`-ffp-contract=off` が要る（要る旗は `onsa_flows.json` の `cflags`）。

## 終わりの条件

- `adapter.toml` の条件だけで、onsalang に igb の事を何も足さずに動く。足りない物があれば、onsalang の S-1610 に返す（公開の前に直せる、最後の機会）。S-1610 を固める前（M12-04 の間）に、`adapter.toml` だけは先に書いて当ててみる。
- 実機で、`voice` と、SDRAM の遅延を 1 分鳴らして途切れない。
- 同じ flow の、割り込みの中の時間を、Daisy（libDaisy）の物と比べる。

## 後の候補

`@param` の表から、IGB-DI の「パラメータ情報メッセージ」を作る。番号（7 bit）、表示名（16 文字）、略名（8 文字）、最小、最大、型（`hz`・`percent`・`time1ms`・`string`）は、`onsa_param_info` の欄とほぼ一対一になる。決める物は、`float` を何 bit に丸めるかと、キー（`@メーカー:名前`）の作り方。
