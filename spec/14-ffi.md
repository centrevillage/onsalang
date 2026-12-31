## 14. FFI

### 14.1 C 関数の呼び出し

```onsa
extern "C" lib "fastconv" {
  type FcRaw // 不透明型
  fn fc_new(ir: Span[F32], block: U32) -> Ptr[FcRaw] uses {Alloc}
  rt fn fc_process(h: Ptr[FcRaw], input: Span[F32], inout output: Span[F32])
  fn fc_free(h: Ptr[FcRaw]) uses {Alloc}
}
```

- extern ブロックの中の `type 名前`（`=` なし）は不透明型の宣言。
- extern ブロックのメンバ（関数と不透明型）は、トップレベルの関数と同じく自分の可視性（§15.1 の 3 段階）を持つ。ブロックそのものには可視性を書けない（§15.1）。
- extern 宣言の **効果行と `rt` は検証されない主張**。C 側がヒープを使うなら `uses {Alloc}`、ブロックするなら `uses {Block}` と宣言する。`onsa audit` が一覧にし、ポリシー（§15.4）で許可されたパッケージにしか書けない。
  extern の関数が主張した効果を handler で処理しても、extern の関数は handler を通らない（主張の正しさは書き手が負う）。
- `unsafe` を必要としない引数型は、スカラ、`CSize`、`@repr(c)` 構造体、`Span[T]`（ポインタ + 長さとして渡し、呼び出し中だけ有効）、借用した `Str`（読み取り専用）。
- スカラは C の固定幅の型に対応する: `I8`〜`I64` は `int8_t`〜`int64_t`、`U8`〜`U64` は `uint8_t`〜`uint64_t`、`F32` は `float`、`F64` は `double`、`Bool` は `bool`、`Char` は `uint32_t`。
- `CSize` は C の `size_t` で、extern の宣言の中でだけ使える。Onsa 側では `U32` として見え、`U32` に収まらない値が返ると panic する。
- `Ptr[T]` を引数や返り値に含む extern 関数は、`unsafe { }` の中でしか呼べない。

安全なラッパの例:

```onsa
pub struct Conv {
  priv h: Ptr[FcRaw],
}

impl Drop for Conv {
  fn drop(move self) uses {Alloc} {
    unsafe { fc_free(self.h) }
  }
}

impl Conv {
  pub fn new(ir: Span[F32], block: U32) -> Conv uses {Alloc} {
    Conv { h: unsafe { fc_new(ir, block) } }
  }

  pub rt fn process(inout self, input: Span[F32], inout output: Span[F32]) {
    unsafe { fc_process(self.h, input, inout output) }
  }
}
```

`Conv` の破棄は `Alloc` を要し、rt でない。したがって `rt` 関数の中では `inout` でしか扱えず、解放は必ず非 rt の文脈で起こる。

### 14.2 export

関数と flow は、宣言に `@export` を付けて C の ABI に出す（§6.5）。export する場所を宣言の一か所にし、export の検査を宣言だけで閉じるためである。C の名前の `prefix` はマニフェストの `[export]`（§15.3）に書く。
export するのはビルドするパッケージの項目だけで、依存のパッケージの `@export` は出さない（宣言の検査はどちらも同じ）。公開の ABI の中身（export の有無、シグネチャ、パラメータの ID）を人の判断に留める仕組みは、ポリシー（§15.4）である。

```onsa
// util.onsa
@export
pub fn version() -> U32 { 2 }
```

```toml
[export]
prefix = "vc_"
```

export される flow と関数は `pub` で（でなければ E0303。位置は宣言の名前で、可視性の語の無い宣言には `pub` を足す修正候補を付け、`priv` を書いた宣言には候補を付けず、export するなら `pub` に、しないなら `@export` を外すことを note で示す）、関数の引数と返り値、flow の `init` の入力は、下の境界の型に限る。効果行は、そのターゲットの `provides` にある効果しか持てない（E0610）。
`@export` の宣言の検査（`pub`、名前の末尾の `_`、入力（`param` の入力の struct のフィールドを含む）と出力の欄の名前の C・C++ のキーワード、境界の型、§11.7 の `param` の入力の条件）はターゲットに依らないので、`onsa check` が宣言の位置で出す。ターゲットで決まる検査（効果行の E0610、容量の E0820、C の名前の E1011、§14.3 のプラグインの条件）は、そのターゲットのビルドで出す。
ヘッダはパッケージに 1 つで、名前は `<prefix><package>.h`。export する全ての flow と関数を宣言する。
次はパッケージ `voice`（§15.3、`prefix = "vc_"`）の例で、`voice` は §17.4 の flow、数値は例である。

```c
/* vc_voice.h（onsa build が生成する） */
#pragma once
#include "onsa.h"                 /* onsa_param_info などの共通定義 */
#if ONSA_ABI_VERSION != 1
#error "vc_voice.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

#define VC_VOICE_SIZE       48      /* fast 領域のバイト数 */
#define VC_VOICE_BULK_SIZE  0       /* bulk 領域のバイト数 */
#define VC_VOICE_ALIGN      4       /* fast 領域の整列 */
#define VC_VOICE_BULK_ALIGN 1       /* bulk 領域の整列（BULK_SIZE が 0 なら 1） */
#define VC_VOICE_PARAM_COUNT 4      /* つまみの数（vc_voice_param_info の長さ） */
#define VC_VOICE_HOST_COUNT 0       /* @host の数（vc_voice_host_info の長さ） */
#define VC_VOICE_EVENT_IN_COUNT 0   /* イベントの入力の数（vc_voice_event_in_info の長さ） */
#define VC_VOICE_EVENT_OUT_KIND ONSA_EVENT_NONE /* イベントの出力の種類 */
#define VC_VOICE_OUT_EVENTS_PER_FRAME 0         /* 出力のイベントの容量の係数 A */

typedef struct vc_voice vc_voice;
typedef struct { float f0; float vowel_f1; float vowel_f2; float gain; } vc_voice_params;

/* bulk は BULK_SIZE が 0 なら NULL でよい。voice は init の入力が無いので cfg を取らない（§11.6） */
int  vc_voice_init(vc_voice* s, void* bulk, float sample_rate);
     /* 0: ok, 1: init が panic した。1 では状態は未初期化のまま（reset では復帰せず、init のやり直しが要る） */
void vc_voice_reset(vc_voice* s);
void vc_voice_params_default(vc_voice_params* params);
int  vc_voice_process(vc_voice* s, const vc_voice_params* params,
                      float* output, uint32_t frames);
     /* 0: ok, 1: poisoned か未初期化。1 なら出力は全て 0。params は前と同じ値なら NULL でよい。
        frames は U32（§4.1） */

extern const onsa_param_info vc_voice_param_info[];    /* つまみのメタデータ（§11.7）。並びは下記。長さは VC_VOICE_PARAM_COUNT */
int vc_voice_param_index(uint32_t number);   /* 数値の ID（§11.7）から上の表の添字。無ければ -1 */
extern const onsa_host_info vc_voice_host_info[];          /* @host の入力の表（§11.7）。長さは VC_VOICE_HOST_COUNT */
extern const onsa_event_in_info vc_voice_event_in_info[];  /* イベントの入力の表。長さは VC_VOICE_EVENT_IN_COUNT */
uint32_t vc_voice_latency(const vc_voice* s);   /* 遅れのサンプル数（§11.6）。voice は @latency が無いので 0 */

/* Alloc を提供するターゲットだけで生成される */
vc_voice* vc_voice_new(float sample_rate);   /* 状態と bulk の領域を確保して init を呼ぶ。失敗したら NULL */
void      vc_voice_free(vc_voice* s);        /* 状態と bulk の領域を解放する */

/* dsp.echo（§17.4）も同じ形で VC_ECHO_SIZE、vc_echo_init などを宣言する（ここでは省略） */

/* export した関数（@export の fn） */
int vc_version(uint32_t* out);   /* 0: ok, 1: panic。結果は out に書く */

#ifdef __cplusplus
}
#endif
```

- メモリは呼び出し側が用意する。`_new` / `_free` は、ヒープのあるターゲットでの便宜にすぎない。状態に使えるのは、`SIZE` と `ALIGN`（bulk 領域は `BULK_SIZE` と `BULK_ALIGN`）を満たす、文字型の配列（静的な `uint8_t` の配列、リンカの節に置いた配列。struct・union の欄でもよい）か、宣言された型の無い記憶域（`malloc` など）である。ホストが状態のバイトを読み書きするときは、文字型か `memcpy` を使う（その配列を欄に持つ struct の代入でもよい）。
  `init` に渡した bulk の領域は、その状態を使い終わるまで同じ番地に置き、ほかの状態に渡さない。bulk を持つ状態を別の番地へ写して使うことはできない。
  一つの状態の fast と bulk の領域は、互いにも、その状態を渡す呼び出しのほかの引数の指す記憶域（`init` の `cfg` を含む）とも重ならないことがホストの責務で、生成したコードは検査しない。
  状態を `const` でないポインタで受ける関数（`init`・`reset`・`process`・`free`）の呼び出しの間、その状態の二つの領域にほかの経路から触れないことはホストの責務で、生成したコードは検査しない。`<p>_latency` は `init`・`free` の呼び出しの間だけ並べて呼べない。
- export した関数は状態の `int`（0: ok、1: panic）を返し、返り値は最後の引数の出力ポインタに書く（`int vc_version(uint32_t* out)`。返り値の無い関数は状態だけを返す）。形はターゲットの `panic` 設定に依らない（`"trap"` などでは panic した呼び出しは戻らないので、常に 0 を返す）。
  `init` / `process` の状態の値と同じ考え方で、結果を出力ポインタで受け取るのは §12.7 の集成体の返り値と同じ形である。引数は §14.1 と同じ対応で、スカラは値、`inout` のスカラは `T*`、`Span[T]` は `const T* name, uint32_t name_len`（`inout` なら `T*`）になる。
  `Span` の長さが正しいこと、ポインタが NULL でないこと、`inout` の引数の範囲が他の引数と重ならないことは、ホストの責務である。生成したコードは検査せず、破った呼び出しの動作は約束しない（ヘッダのコメントにも書く）。
- 境界の型: 関数の引数はスカラ（`()` を除く）とその `Span`、返り値はスカラ（`()` を含む）、flow の `init` の入力はスカラ（`()` を除く）である。
  Copy の配列・タプル・enum・struct（関数型と `Ptr` を含まないもの）と、関数の引数のそれらの `Span`・借用した `Str` は、この版では E0200 である。
  その他の型と総称の関数は出せない。関数では E1012、flow の `init` の入力では E0810 である。位置は書いた型（総称の関数は型パラメータの並び）である。

```onsa
@export
pub fn peak(xs: Span[F32]) -> F32 { xs[0] }

@export
pub fn first(xs: [F32; 4]) -> F32 { xs[0] } // E0200: Span で受ける

@export
pub fn id[T](x: T) -> T { x } // E1012: 具体の型の関数で包む
```

- `init` の中の panic（`panic = "poison"` のとき）は `init` を中断して 1 を返し、状態をゼロで埋めて未初期化の印を付ける。未初期化のインスタンスに対する `process` は、出力を全て 0 で埋めて 1 を返し（poisoned のときと同じ、§9.2）、`reset` は何もしない。復帰は `init` のやり直しだけである。`init` を一度も呼んでいない状態を渡さないことはホストの責務で、その呼び出しの動作は約束しない。
  `reset` は `void` を返す。保存した `init` の値を戻すだけで panic しないので、知らせることが無い（未初期化のインスタンスに何もしなかったことは、次の `process` が 1 を返して知らせる）。
- `process` の入出力の引数は §11.6 と同じく数で形が決まり、名前は `input` / `output`。
  単一の引数は、`Span` ならポインタ（`const T*` / `T*`）、`[Span[T]; N]` ならチャンネルのポインタの配列の先頭を指すポインタ（`const T* const*` / `T* const*`）である。
  `In` / `Out` は `<prefix><name>_in` / `<prefix><name>_out` へのポインタで、その欄は `Span` ならポインタ、`[Span[T]; N]` なら N 個のポインタの配列（`const T* <欄>[N]` / `T* <欄>[N]`）である。
  例: `vc_swap_process(s, &(vc_swap_in){ inl, inr }, &(vc_swap_out){ outl, outr }, frames)`。
  イベントの入力のある flow の `_process` は、`params`（あれば）の後に `const <p>_event* events, uint32_t events_len` を取り、イベントの出力のある flow は出力の位置に `<p>_events_out*` を取って `len` を書く（`frames` が 0 の呼び出しでもポインタは要り、`len` に 0 を書く）。どちらも、無い flow は取らない（§11.6 の数の規則）。
- `<p>_event` は `uint32_t pos`、`uint32_t input`（入力の番号。マクロ `<P>_EV_<入力の名前の大文字>` が宣言の順に 0 から振る）、入力ごとの欄を持つ union `v`（値が `()` の入力の欄は置かない。全ての入力の値が `()` なら `v` を置かない）を持つ。入力をまたいだ順は列の順だけで決まる（ホストの列が一つならその順を写し、分かれていればラッパーが宣言の順で混ぜる）。
  列の前提（`pos < frames`、列の順に `pos` が減らない、`input` は入力の数より小さい。`frames` が 0 の呼び出しはイベントを持てない）を守ることはホストの責務で、生成したコードは検査しない（破った呼び出しの動作は約束しない。Onsa から呼ぶ `process` は panic する、§11.6）。
- 出力のイベントは、呼び出し側が容量を持つ列で受ける。`<p>_out_event`（`uint32_t pos` と値の欄 `value`。値が `()` なら `value` を置かない）と `<p>_events_out`（`<p>_out_event* data`、`uint32_t cap`、`uint32_t len`）を、イベントの出力のある flow に生成する。
  容量の上限は `A × frames + events_len` で、係数 A はコンパイラが出力のクロックから決めて `<P>_OUT_EVENTS_PER_FRAME` に出す（周期のクロックの出力は 1 刻みに一つで、A は一番外の本体から出力を出すインスタンスまでの経路の `.up~` の N の積で、§11.9 の上限により 2^24 以下。入力のイベントのクロックの出力は、その入力のイベントごとに一つまでで、A は 0。子の flow の出力のイベントのクロックは、子の本体の式のクロックに戻して同じく数える）。
  `cap` がこの上限（64 ビットで計算する）以上であることもホストの責務で、生成したコードは検査しない（Onsa から呼ぶ `process` は panic する、§11.6）。
  0 以外を返した呼び出しは `len` を 0 にする（途中の panic でも、その呼び出しで出したイベントは捨てる。音声の出力を 0 で埋めるのと同じ）。
- ラッパー向けに、`<p>_event_in_info`（入力ごとの名前と種類。要素の型は `onsa.h` の `onsa_event_in_info`、長さは `<P>_EVENT_IN_COUNT`）と、出力のイベントの種類の `<P>_EVENT_OUT_KIND` と容量の係数 `<P>_OUT_EVENTS_PER_FRAME` を、全ての flow に置く（イベントの入力が無ければ長さ 0、出力が無ければ無しの値と 0）。
  種類は `onsa.h` の列挙 `onsa_event_kind`（境界の型ごと、§11.11）で、末尾に足す限り ABI を変えないので、`ONSA_ABI_VERSION` は 1 のまま足せる。構造体の配置は C の自然な整列で決まる。
- 入力と出力のバッファは、入力と出力の組ごとに、要素の型が同じなら、完全に同じポインタ（in-place 処理）であってよい。結果は別々のバッファを渡したときと同じである（§11.6 の、各サンプルで全ての入力を読んでから全ての出力を書く約束）。
  型の違う入力と出力の同じポインタ（`F32` の入力と `F64` や `I32` の出力。大きさが同じでも、C では違う型として読み書きするので許さない）、部分的な重なり（出力どうしを含む）、二つの出力が同じポインタは許さない。入力どうしは読むだけなので、重なってもよい。
  生成したコードは重なりを検査しない。ほかの引数の指す記憶域（`s`、`params`、`events` の `events_len` 個、`<p>_events_out` とその `data` の `cap` 個）も含めて、許した重なり（上の in-place と、読むだけのものどうし: `params`、`events`、`sample` の入力）のほかで重ならないことはホストの責務で、破った呼び出しの動作は約束しない。
- `process` の入出力のサンプルのポインタ（`[Span[T]; N]` はチャンネルごとの N 個）は、`frames` 個以上の要素を指していなければならない。これはホストの責務で、生成したコードは検査しない（C のポインタは長さを持たない）。全てのチャンネルが一つの `frames` を使うので、§11.6 の長さの不一致は C の境界では起こらない。
- `frames` が 0 の `process` は正しい呼び出しで、`sample` の段を評価しない（§11.6。poisoned か未初期化のインスタンスは、他の呼び出しと同じく評価せずに 1 を返す）。
  入出力のポインタ（`In` / `Out` の構造体へのポインタを含む）は読まないので NULL でよい（0 サンプルのバッファや 0 チャンネルのバスを渡すホストがある。イベントの出力の `<p>_events_out*` は除き、`len` に 0 を書く）。`s` は要る。
- `params` は、前に渡した値（`@host` の欄を含む）と同じなら NULL でよく、そのとき `param` の段を計算しない。まだ値を渡していないとき（`_init` の後と、`_process` が 1 を返した後の `_reset` の後）の NULL は、`_params_default` の値を渡したのと同じである。
  値が変わった呼び出しに値を渡すことはホストの責務で、生成したコードは検査しない。

  ```c
  vc_voice_params p;
  vc_voice_params_default(&p);
  vc_voice_process(s, NULL, out, 64);     /* _init の後: 既定値で始まる */
  p.gain = 0.5f;
  vc_voice_process(s, &p, out, 64);       /* 値が変わった */
  vc_voice_process(s, NULL, out, 64);     /* 前と同じ値。param の段は計算しない */
  ```

- C の名前は `prefix` と名前の最後の要素をつなげたもの（`dsp.voice` は `vc_voice`、`util.version` は `vc_version`）。export する flow は、その C の名前 `<p>`（大文字は `<P>`）を頭にした次の名前を生成する。これで全てである（閉じた一覧）。

| 種類 | 名前 | 意味 |
|---|---|---|
| 型 | `<p>` | 状態。中身は公開しない |
| | `<p>_params`、`<p>_config` | `param` の入力と `init` の入力。その入力のある flow だけ（§11.6） |
| | `<p>_event` | イベントの入力のある flow だけ |
| | `<p>_out_event`、`<p>_events_out` | イベントの出力のある flow だけ |
| | `<p>_in`、`<p>_out` | `<p>_in` は `sample` の入力が 2 つ以上のとき、`<p>_out` は `sample` の出力が struct のとき（§11.6） |
| 関数 | `<p>_init`、`<p>_reset`、`<p>_process`、`<p>_param_index`、`<p>_latency` | 常に生成する |
| | `<p>_params_default` | `param` の入力のある flow だけ |
| | `<p>_new`、`<p>_free` | `Alloc` を `provides` するターゲットだけ |
| データ | `<p>_param_info` | つまみのメタデータ。長さを書かない配列として宣言し、長さは `<P>_PARAM_COUNT` |
| | `<p>_host_info`、`<p>_event_in_info` | `@host` の入力とイベントの入力の表。長さは `<P>_HOST_COUNT`、`<P>_EVENT_IN_COUNT` |
| マクロ | `<P>_SIZE`、`<P>_ALIGN`、`<P>_BULK_SIZE`、`<P>_BULK_ALIGN`、`<P>_PARAM_COUNT` | 配置とつまみの数（§12.4、§11.7） |
| | `<P>_HOST_COUNT`、`<P>_EVENT_IN_COUNT`、`<P>_EVENT_OUT_KIND`、`<P>_OUT_EVENTS_PER_FRAME` | `@host` とイベントの入出力 |
| | `<P>_EV_<入力の名前の大文字>` | イベントの入力の番号（イベントの入力ごと） |

パッケージのヘッダは、二重の取り込みを `#pragma once` で防ぎ、インクルードガードのマクロを置かない（パッケージ名は末尾に `_` を書けるので、`<PREFIX><PACKAGE>_H` の形は `__` を含む名前を作りうる）。`onsa.h` と `onsa__runtime.h` はマクロのインクルードガードのままにする（`onsa.h` は、写しが二つあっても一つだけを読み、版を確かめるため、下記）。
パッケージの中で、この表から作る全ての名前と export した関数の名前のどれかが重なると、ビルドで E1011（両方の出どころを示す）。
別のモジュールの同名の flow や関数、flow どうしの生成する名前（flow `voice` の `vc_voice_params` と flow `voice_params` の `vc_voice_params`）、flow の生成する名前と関数の名前（flow `voice` の `vc_voice_init` と関数 `voice_init`）の重なりも含む。
- 関数は flow のシグネチャにある入力と出力だけを引数に取る（§11.6 の数の規則を、`sample` の入出力、イベントの入出力、`param` の入力、`init` の入力の全てに当てる）。シグネチャと違う呼び出しは C のコンパイルの誤りになる。
  `param` の入力の無い flow は `_params`・`_params_default` を持たず、`_process` は `params` を取らない。`init` の入力の無い flow は `_config` を持たず、`_init` と `_new` は `cfg` を取らない。`bulk` の引数は、シグネチャでなくターゲットの設定で決まるので、常に置く。
  表とマクロ（`_param_info`（長さ 0）・`<P>_PARAM_COUNT`・`_param_index`（常に -1）、`_host_info`、イベントの表）は全ての flow に置くので、ラッパーはどの flow にも表を読む同じ形で書ける。`<p>_params`・`<p>_config` はフィールドのある flow だけに出るので、予約のメンバは要らない。
- Config は `const <p>_config* cfg` で受け取る（`params` と同じ形。ホストはフィールドを名前で設定するので、引数の取り違えが起きない）。引数の順は `_init(s, bulk, cfg, sample_rate)`、`_new(cfg, sample_rate)` である。`BULK_SIZE` が 0 なら `bulk` に NULL を渡してよい。
  どちらも、要るときに NULL でないことはホストの責務で、生成したコードは検査しない。
  Config にフィールドを足すと、構造体を組み立てるホストのコードはそのまま通り、新しいフィールドは 0 になるので、ホストのコードを見直す。
- `_new` は状態と bulk の領域（`<P>_BULK_ALIGN` に揃える）を確保して `_init` を呼び、`_free` は両方を解放する。`BULK_SIZE` が 0 なら `BULK_ALIGN` は 1 である。
- `prefix` は、`@export` の項目を出すターゲット（§15.3）のビルドで必須で、既定は無い（書かなければそのビルドで E1104 で、`<package>_` が下の規則を満たすときは、修正候補は `prefix = "<package>_"` の挿入）。`@export` の項目が無いパッケージでは要らず、書いても誤りにしない（値の形は下のとおり検査する）。
  C の名前は、ホストが依存した後は変えられない公開の ABI である。別々にビルドしたパッケージを一つのバイナリにリンクするとき、名前の重なりは `prefix` を変えて避ける（パッケージ名を変える必要は無い）。
- `prefix` の値は、小文字の英字・数字・`_` からなり、英字で始まって `_` で終わる（`vc_`、`my_synth_`）。空は書けない（C の名前が libc や他のライブラリの名前と重なり、ヘッダの名前が `onsa.h` や標準のヘッダを隠す）。`__` を含むもの（C++ では予約の名前）と、`onsa_` で始まるものも書けない。いずれも E1103 である。
  つないだ名前が C や C++ の予約の名前や標準の名前にならない `prefix` を選ぶのは、パッケージの作者の責務である。
  `@export` の項目の名前は、同じ理由で末尾に `_` を書けない（flow の `lp_` は `t_lp__init` のように生成する名前に `__` を作るので、関数も同じ規則にする）。名前の規則の E0320（§2.3）で、ターゲットに依らないので `onsa check` が宣言の位置で出し、修正候補は末尾の `_` を除いた名前である（予約語になるか、既にある名前と重なるときは候補を出さない）。
- 公開の struct（`<p>_params`・`<p>_config` など）の欄は宣言の順に並ぶ。欄の C の名前は、Onsa の入力の名前、`param` の入力の struct のフィールドの名前、出力の struct の欄の名前のままである。export する flow の入力の名前（種類と数によらない）と、`param` の入力の struct のフィールドの名前（入れ子の中も）と、`sample` の出力の struct の欄の名前が、C（C23 まで）か C++（C++23 まで）のキーワードか代替の綴り（`and`・`not` など）に当たれば E0320 である（修正候補は §2.3）。一覧は `edition`（§15.3）ごとに固定し、語を足すのは版を改めるときである。キーワードでない標準の名前（`errno`、`uint32_t`）を避けるのは、`prefix` と同じく作者の責務である。

```onsa
@export
pub flow tone(new: F32 at init, x: F32 at sample) -> F32 at sample { x * new } // E0320: new は C++ のキーワード
```

- `<p>_params` の欄は、数と `Bool` は §14.1 の C の型、enum は列挙子の ID（型は §11.7。コメントに ID と列挙子の名前を書く）、配列は C の配列、struct は型の名前の無い struct で書き、入れ子も同じである。

  ```c
  typedef struct {
    float level;
    uint8_t mode;     /* 0 Low, 1 Band, 2 High */
    struct { float freq; float gain; } eq[4];
  } vc_strip_params;
  ```

  enum の欄に列挙子の ID（§11.7）だけを書くことはホストの責務で、生成したコードは検査しない（破った呼び出しの動作は約束しない）。

- ランタイムは `onsa_` と `ONSA_` で始まる名前を全て持つ（公開の名前は `onsa.h` の型と列挙子、`ONSA_ABI_VERSION`、下の表、§14.4 の panic の記録。内部の記号は `onsa__` / `ONSA__` で始まる）。`prefix` は `onsa_` で始まれないので、生成する名前とランタイムの名前は重ならない。ランタイムに名前を足しても、既存のパッケージの名前とは重ならない。
- 生成するファイルの名前は `<prefix><package>` を幹にする: ヘッダ `<prefix><package>.h`、C のソース `<prefix><package>.c`、静的ライブラリ `lib<prefix><package>.a`、プラグインの束 `<prefix><package>.clap`（`.vst3`・`.component` も同じ）、WASM のモジュール `<prefix><package>.wasm` と、その包み `<prefix><package>.js`、試聴のページ `<prefix><package>.html`。ランタイムのヘッダは固定の名前 `onsa.h` と `onsa__runtime.h` で、`prefix` の規則からパッケージのファイルとは重ならない。`@export` の項目が無いパッケージの `kind = "source"`・`"staticlib"`・`"wasm-worklet"` のビルドは、これらのファイルを書かず、書かないことを知らせて成功で終わる。
- 公開ヘッダ（`onsa.h` と `<prefix><package>.h`）は、C99 以降と C++11 以降の両方から、`-pedantic` でも警告なしに取り込める。宣言は `extern "C"` で囲む。`onsa.h` に入るのは、ホストが使う型（`onsa_param_info` など）と、ホストやファームウェアが用意する関数の宣言だけである。
  生成したコードのための内部のランタイム（補助関数、`setjmp`、`FLT_EVAL_METHOD` の検査、C11 の構文）は `onsa__runtime.h` に分け、生成した `.c` だけが取り込む（`kind = "source"` では出力するが、ホストは取り込まない）。
  生成した `.c` は C11 を要求し、C の翻訳単位としてコンパイルする（C++ のコンパイラで C++ として読むことは対象外）。C++ から使うときは、公開ヘッダだけを取り込む。
  内部の名前（`dsp__voice__State`、状態のフィールドの `a__prev_0`）は C の規則で選び、`__` を含む（C は `__` で始まる名前だけを予約し、C++ は `__` を含む名前を全て予約する）。状態の型は公開ヘッダでは中身の見えない型なので、これらの名前は公開ヘッダに現れない。
- `onsa.h` の中身は、パッケージやターゲットの設定に依らない。`onsa.h` は ABI の版 `ONSA_ABI_VERSION`（整数。この版では 1）を定義し、パッケージのヘッダは `onsa.h` を取り込んだ直後に版を確かめて、違えば `#error` で止める。
  インクルードガードが同じなので一つの C ファイルには一つの `onsa.h` しか読まれず、違う版を前提にしたパッケージのヘッダを一緒に取り込むと、型の配置が黙って食い違うからである。版は、`onsa.h` の共有の部分（型、列挙子、下の表のフックとマクロの名前と形）を互換でなく変えたときに上げ、コンパイラの版とは結び付けない。
  ホストは `ONSA_ABI_VERSION` を読んで版ごとに書き分けられる。パッケージのヘッダと、別のビルドで作ったライブラリの組み合わせは検査しない（ヘッダとライブラリは一緒に生成される）。
- `onsa_param_info`（`onsa.h`）の値の欄は、つまみの型（§11.7）で形が変わる。真偽を `1.0` / `0.0` のような数で表さない。

```c
typedef enum onsa_param_kind {
  ONSA_PARAM_F32, ONSA_PARAM_F64, ONSA_PARAM_I8, ONSA_PARAM_I16, ONSA_PARAM_I32,
  ONSA_PARAM_U8, ONSA_PARAM_U16, ONSA_PARAM_U32, ONSA_PARAM_BOOL
} onsa_param_kind;
typedef enum onsa_param_scale { ONSA_PARAM_LINEAR, ONSA_PARAM_LOG } onsa_param_scale;
typedef struct onsa_enum_value {
  const char* label;   /* 表示の字（§11.7） */
  uint32_t id;         /* 列挙子の ID（§11.7） */
} onsa_enum_value;
typedef struct onsa_param_info {
  const char* name;    /* コードの経路（"eq.0.freq"） */
  const char* id;
  uint32_t number;     /* 数値の ID（§11.7）。ホストとプラグインのラッパーが使う */
  uint32_t offset;     /* Params の中の位置。flow を知らずに値を書くホストのため */
  const char* unit;    /* 無ければ "" */
  const char* label;   /* 表示の字（§11.7） */
  const char* group;   /* 組の名前（§11.7）。無ければ "" */
  uint32_t kind;       /* onsa_param_kind */
  union {
    struct { double  min, max, def, step; uint32_t scale; } f;  /* F32, F64。scale は onsa_param_scale */
    struct { int64_t min, max, def, step; uint32_t scale;
             const onsa_enum_value* values; } i;                /* 整数と enum。values は enum でなければ NULL */
    struct { bool def; } b;                                             /* Bool */
  } v;
} onsa_param_info;

typedef enum onsa_event_kind {
  ONSA_EVENT_NONE,     /* 出力が無い */
  ONSA_EVENT_F32, ONSA_EVENT_F64, ONSA_EVENT_I8, ONSA_EVENT_I16, ONSA_EVENT_I32,
  ONSA_EVENT_U8, ONSA_EVENT_U16, ONSA_EVENT_U32, ONSA_EVENT_BOOL,
  ONSA_EVENT_UNIT, ONSA_EVENT_MIDI_MESSAGE, ONSA_EVENT_TRANSPORT_EVENT
} onsa_event_kind;
typedef enum onsa_transport_kind {
  ONSA_TRANSPORT_STOP = 0, ONSA_TRANSPORT_START = 1, ONSA_TRANSPORT_CONTINUE = 2
} onsa_transport_kind;
typedef enum onsa_host_kind {
  ONSA_HOST_TEMPO, ONSA_HOST_BEAT, ONSA_HOST_BAR_START, ONSA_HOST_SIG_NUM, ONSA_HOST_SIG_DEN
} onsa_host_kind;
typedef struct onsa_event_in_info { const char* name; uint32_t kind; /* onsa_event_kind */ } onsa_event_in_info;
typedef struct onsa_host_info { const char* name; uint32_t offset; uint32_t kind; /* onsa_host_kind */ } onsa_host_info;
```

- 種類と `scale` の欄は `uint32_t` で持つ（列挙の大きさは C のコンパイラで違う）。

- `double` と `int64_t` は、§11.7 の全ての型の値を正確に表す。書かれていない `step` は、浮動小数では `0`、整数では `1` で埋める。
- `_param_info` はつまみ一つに一行で、`Params` の欄の宣言の順に、入れ子と配列は中へ先に進む順で並ぶ。
- enum のつまみは `i` の欄を使い、`min`・`max`・`def` は列挙子の ID、`step` は 1、`scale` は `ONSA_PARAM_LINEAR` である。`kind` は §11.7 の種類で、整数のつまみとは `values` があることで見分ける。
  `values` は列挙子の表示の字と ID を宣言の順に並べた表で、`label` が NULL の行で終わる。
- `onsa_host_info`（`onsa.h`）は、`@host` の入力（§11.7）の名前、種類（列挙 `onsa_host_kind`）、`Params` の中の位置 `uint32_t offset` を持つ。行は `Params` の欄の順に並ぶ。ホストは行を `kind` で見分ける。`@host` の入力は `_param_info` に入れない。`onsa_event_in_info` は、イベントの入力の名前と種類（`onsa_event_kind`）を持つ。
- `void <p>_params_default(<p>_params* params)` は、つまみの欄につまみの既定値（enum は列挙子の ID。`strict-ftz` の値は §15.5）を、`@host` の入力の欄に種類の既定の値（§11.7）を書く（Onsa の名前空間には同じ関数が無い、§11.6）。
- `uint32_t <p>_latency(const <p>* s)` は、`_init` が §11.6 の式で計算して状態に書いた遅れのサンプル数（`@latency` が無ければ 0。未初期化なら 0）を返す。
- ホストやファームウェアが定義するマクロと関数は、次の表で全てである。

| 名前 | 定義する者 | 意味 |
|---|---|---|
| `void onsa_reset_hook(void)` | ファームウェア（`panic = "reset"` のとき） | 機器をリセットする。戻らない。名前は `prefix` に依らない |
| `ONSA_PANIC_HANDLER` | ホスト（任意） | 関数の名前を定義すると、panic のときに、ホストの浮動小数の状態に戻した上で（§15.5）`(const char* msg, const char* file, uint32_t line)` で呼ばれ、その後で `panic` 設定の動作をする。`msg` は最初の U+0000 まで。`panic_messages = false` では `msg` と `file` は空の文字列（NULL ではない） |
| `ONSA_NO_TLS` | `onsa build`（OS の無いプラットフォーム）、利用者（`kind = "source"` を自分でコンパイルするとき） | panic の飛び先をスレッドごとの記憶域ではなく静的な変数に置く。一つのパッケージの export の wrapper が並行に動かないことが前提 |
| `ONSA_FP_CONTRACT_OFF`、`ONSA_ALLOW_INEXACT_FP` | 利用者 | 浮動小数のビルドの検査（§13.4） |

- export した flow を、既存の C/C++ ホスト（JUCE, CLAP, VST3, AU, 組込み HAL）へ組み込む第一の経路とする。組込みでの使い方は §17.5。CLAP・VST3・AU のプラグインは、プラグインのターゲットがこの C の API を呼ぶラッパーを生成して作る（§14.3）。

### 14.3 プラグイン

プラグインのターゲット（`kind = "clap"`・`"vst3"`・`"au"`、§15.3）は、export した flow の C の API（§14.2）を呼ぶラッパーを生成し、プラグインの束を作る。

- 生成するもの: `kind = "clap"`・`"vst3"`・`"au"`（AUv2）のターゲットは、C のソースと、ホストの `platform` で PATH の `cc` を使って束（`.clap`・`.vst3`・`.component`）まで作る（束は `staticlib` の `.a` と同じく外部のツールチェーンの出力で、同一性の約束の外）。クロスの `platform` は E0200。この版では、Windows のホストの `kind = "clap"` も E0200。
  ラッパーは、形式ごとの固定の C（ランタイムと同じくコンパイラに埋め込む）と、flow ごとに生成する公開しないつなぎ（`onsa__` で始める名前。一様な入口と表）で作る（つなぎ自体は公開の ABI を増やさない。ラッパーが使う C の API の名前は §14.2 の表にある）。
  CLAP のヘッダ（MIT）と VST3 の `vst3_c_api.h`（MIT に基づく使用許諾）を埋め込み、使用許諾の文を出力に置く。AU は macOS の SDK を使う。AUv3 は後で別の `kind` の値として足す。
  macOS の束は、中の実行ファイルの名前を幹（§14.2）に、識別子を `onsa.` と幹の `_` を `-` に替えたものにし（`onsa.vc-voice`）、版を書かない（プラグインの版は記述の欄で渡る）。
  束が外へ出す名前は、形式の入口（CLAP の `clap_entry`）だけで、C の API は束の外から呼べない。
- マニフェスト: パッケージの表 `[[plugin]]`（§15.3）に `flow`・`id`・`name`・`vendor`・`version`・`category` を書き（全て必須、閉じた一覧）、AU では `au = { subtype, manufacturer }` も書く。プラグインの種類のターゲットは、全ての `[[plugin]]` を一つの束に入れる。
  値の規則は §15.3 の表にあり、値は直さずに形式の欄へ渡す。CLAP の `features` は `category` に当たる一つだけである（`effect` は `audio-effect`、ほかは同じ字）。AU の型（`aumu`・`aufx`・`aumf`・`aumi`）は `category` と MIDI の入力の有無から決まる。
  VST3 のクラスの ID は `id` から決まった関数で作る。
- パラメータ: ラッパーが `Params` に書く値は、`step` があれば（整数の型は無くても 1、`Bool` は 0 と 1 の二つ）最も近い値の段（§11.7。真ん中は大きい側）、無ければ `[min, max]` に収めた値である。enum のつまみでは、範囲には収めず、最も近い整数（真ん中は大きい側）にする（列挙子の ID でない値と NaN は、§11.7 のとおり既定値にしてから書く）。ホストの値、変調を足した値、打ち込まれた字、状態の値、既定の値は、全てこの道を通る（C の API の外の層で、C の API が値を飽和させない約束（§11.7）とは別）。
  変化はラッパーが変化の位置で呼び出しを分けて届ける（§11.6）。同じ位置の変化は一つにまとめて渡し、長さ 0 の区間では呼ばない。つまみの条件は §11.7。
  CLAP のホストに渡す値は、`scale` が `"log"` なら `log2(値)`、ほかは値そのもの（`Bool` は 0 と 1）で、範囲と既定の値も同じに写す。`CLAP_PARAM_IS_STEPPED` は、`Bool` と enum と、`"linear"` で `min`・`max`・`step` が全て整数の値の形に立てる。enum には `CLAP_PARAM_IS_ENUM` も立てる。CLAP の `name` にはつまみの字、`module` には組の名前（§11.7）を渡す。
  CLAP の変調は全てのつまみで受け、ホストに渡した値（`get_value` の値で、上の道を通した後のもの）に量を足し、戻してから上の道を通す。量は次の変調まで保ち、`get_value` と状態には含めない。表示の文字列は全ての形式で同じで、形は `spec/tools.md` に書く。
  UI の文脈との受け渡しは、ラッパーが C のパラメータごとの原子的な変数で持ち、言語の同期型（§16.2）は使わない。
- ホストの情報（`@host`、§11.7）: ラッパーは種類ごとにホストの値を確かめ、`tempo` が有限で 0 より大きい、`beat`・`bar_start` が有限（負はよい）、`sig_num`・`sig_den` が `U16` に収まる 1 以上の整数、を満たさない値の代わりに、与えられないときと同じ既定の値を書く。どの種類も、ラッパーが分けた位置でも、ホストが次に知らせるまで同じ値を書く（C の API の外の層。C の API と `render`・`onsa test` は値をそのまま渡す）。
- ノートとボイス: ホストのノートと MIDI は全て `midi.Message` に写す（CLAP のノートのイベントは MIDI 1.0 のノートオン・オフにし、速さは `round(v × 127)`、ノートオンは 1 以上）。`note_id`、音ごとの表情（CLAP の note expression）、MIDI 2.0、SysEx はこの版では未対応で、届いても flow に渡さない。`midi.Message` の入力ごとに一つのノートのポートを持つ。
  CLAP のチョークは速さ 0 のノートオフにする。−1 を含むノートオフとチョークは、当たる押されている鍵（ノートオンを写して、まだノートオフを写していない鍵）ごとのノートオフにし、−1 を含むノートオンは捨てる。ノートのポートで知らせる方言は、入力が CLAP と MIDI（好みは MIDI）、出力が MIDI である。
  プラグインにする flow のイベントの入力は `midi.Message` と `transport.Event`、出力は `midi.Message` だけで、他はそのターゲットで E0200 である。
  flow の `midi.Message` の出力は、CLAP の `CLAP_EVENT_MIDI`、VST3 はノートのイベントと `LegacyMIDICCOutEvent`、AU は MIDI の出力の block（AUv2 は `kAudioUnitProperty_MIDIOutputCallback`）に写す。
  VST3 の CC・ピッチベンド・チャンネルプレッシャーは、ラッパーが足すパラメータを `IMidiMapping` で結んで受け、MIDI に戻す（同じ位置のノートとの順は保てない）。
  数値の ID は `0x40000000 + (入力 × 16 + チャンネル) × 256 + 番号` で、入力は `midi.Message` の入力を 0 から数えた番号、番号は CC の 0〜127、128 がチャンネルプレッシャー、129 がピッチベンドである（130〜255 は使わない）。`0x50000000`〜`0x7FFFFFFF` は予約で、`midi.Message` の入力が 65,536 を超える flow は VST3 のターゲットで E0200。
  これらのパラメータの値 `t` が NaN なら MIDI に戻さずに捨てる。ほかは `[0, 1]` に収め、CC とチャンネルプレッシャーでは `t × 127`、ピッチベンドでは `t × 16383` に最も近い整数（真ん中は大きい側）に戻す。これらのパラメータには旗を付けず、状態に保存しない。
  AU のターゲットで `midi.Message` の入力が二つ以上なら E0200 である（AU には、ホストに複数の MIDI の入力を名前付きで示す口が無い。AUv2 の `MusicDeviceMIDIEventList` の UMP のグループと AUv3 の `cable` の番号はあるが、ホストが入力ごとに分けて送るかは確かめていない。後で緩めても壊れない）。
  `transport.Event` の入力には再生の状態の変化を写す（ホストの知らせから動き出した位置まで `tempo` で進めた拍が 0 なら `START`、それ以外は `CONTINUE`、止まると `STOP`）。
  ラッパーは、初期化のたびに停止と全ての鍵が離れた状態から数える（再生中の起動と `_reset` では、次の `_process` の呼び出しの位置 0 に `CONTINUE` か `START` を写す）。再生の情報を渡さないホストは停止と読む。位置の飛びと繰り返しは写さない（`@host(beat)` で読む）。
  ボイスの割り当ては export する flow（利用者の Onsa のコード。イベントの段の状態と `par`）が持ち、`render`・`onsa test` で確かめられる。ボイスの終わりは知らせない。§17.6 の `Poly`（struct と関数）は export できないので、プラグインの入口にはならない。
- 状態と構成: 状態は、パラメータの値だけを文字列の ID と値の組で保存する、次の文字の形である。

  ```
  状態 = "onsa-state 1 " 版 LF { id " = " 値 LF } "end" LF
  値   = LF を除くバイトの並び
  ```

  値は、`F32` ならビットを表す `"0x"` と 16 進の小文字 8 桁、`F64` なら 16 桁、整数と enum（列挙子の ID）なら `[ "-" ]` と数字 1〜10 桁、`Bool` なら `true` か `false` で書く。
  版はプラグインの `version`、行は `Params` の順で、値は flow が読む値である。読みは行の順に依らず、版を使わず、`end` の行の後ろを読まない。この形に合わない入力と、この flow の同じ `id` が二度ある入力は読み込みの失敗で、パラメータを変えない。
  知らない `id` の行は、値を見ずに捨てる。無い `id`、つまみの型の書き方でない値、NaN と無限大は既定値、ほかの値はパラメータの道を通す。
  `init` の入力（`Config`）を持つ flow はプラグインにできない（そのターゲットで E0200）。
  ラッパーは CLAP の `activate`・VST3 の `setupProcessing`・AU の `allocateRenderResources` で `_init` を呼び（最大のフレームの数でイベントの入力と出力の列の大きさを決め、列が足りなければ呼び出しを分ける）、ホストが求めたときだけ `_reset` を呼ぶ。`_init` が 1 を返したら、起動を失敗として返し、ホストのログに知らせる。起動の失敗の後もホストが呼び続けたときは、処理は無音を返してつまみの値の変化だけを受け取り、`reset` は何もしない。`_process` が 1 を返したら、次の `_process` の呼び出しの前に `_reset` を呼び、ホストのログに一度知らせる。
  一つの位置のイベントが列に入りきらなければ、1 サンプルの呼び出しに分け、残りを次のサンプルの位置に置く。送るのはホストの一回の呼び出しの中で決まった回数までで、残りと、その呼び出しの終わりを越える分は捨て、ホストのログに一度知らせる。
  ラッパーは、自分が起こす初期化（`activate` の後の `_init`、ホストの求めた `_reset`、上の `_reset`）の直後に、`sample` の入力の全てに `line~(1.0, 0.002)`（`std.dsp`）の値を掛けて渡す（入力が鳴っている所で状態が初期値に戻ると、クリックになるため）。
  C の API と `render` はフェードを持たず、flow の意味のままである（§13.4）。flow の中の `reset_if~` の乱れは書き手が扱う（`line~(1.0, t)` を掛ける）。
  バスは `sample` の入力ごとに一つの入力のポート（最初が主、後はサイドチェイン）で、出力は単一の値なら一つ、struct ならフィールドごとに一つ。型は `F32`、チャンネルは 1（スカラ）か 2（`[F32; 2]`）だけで、他はそのターゲットで E0200。尾は無限として報告し、バイパスのパラメータは持たない（AU には入力をそのまま出す最低限のバイパスを持たせる）。
- 遅れ: ラッパーは、ホストに `<p>_latency`（§14.2）の値を報告する（値は宣言 `@latency` だけ、§11.6）。

### 14.4 WASM

`kind = "wasm-worklet"` のターゲットは、`.wasm` を一つと、それを AudioWorklet で動かす JavaScript の包みを生成する。`.wasm` は直接呼んでもよい。

- `.wasm` は、パッケージの全ての `@export` の flow と関数を、§14.2 の C の API のまま wasm32 の C の ABI で公開する。名前、引数の順、意味、ホストの責務は §14.2 と同じで、違いは次の項で全てである。
- **公開する名前**は、§14.2 の表の関数、export した関数、`memory`、下の panic の記録で全てである。この版の `.wasm` は import を持たない。
- **メモリ**: 状態、bulk の領域、引数の指す領域は、呼ぶ側が `memory.grow` で足したページに置く。呼ぶ側は自分が足していないページに書かず、`.wasm` は足されたページに、渡された番地を通してだけ触れる。
- **表**: マクロ、表（`_param_info` など）、構造体の宣言の代わりに、同じ内容と関数ごとの引数の並びを持つ JSON を、カスタムセクション `onsa` に一つ置く。大きさと位置はバイトである。書かれていない `step` は欄を置かない。どの flow でも同じもの（再生の状態の番号、イベントの列の構造体の位置など）は入れない。§14.2 の宣言から読む。読み手は知らない欄を読み飛ばす。使用許諾の文の要る他のプロジェクトのコードが `.wasm` に入るときは、その文も JSON の欄に置く。
  `params.fields[]` は、つまみか `@host` の入力一つに一行で、順は `Params` の欄の順である（§14.2）。`name` はコードの経路で、つまみの行は `_param_info` の行の中身を `param` の欄に、`@host` の行は種類を `host` の欄に持つ。`_param_index` の返す添字は、つまみの行だけを数えたものである。
  enum の行の `ty` は §11.7 の種類（`"U8"`・`"U16"`・`"U32"`）である。`param` の欄の `min`・`max`・`default` は列挙子の ID で、列挙子の ID と表示の字の組を宣言の順に並べた `values`（`[{"id":0,"label":"Low"}, …]`）も持つ。
- **狭い引数**: export した関数の `I8`・`I16`・`U8`・`U16`・`Bool` の引数は、受けた `i32` を C の変換と同じに型へ直す（整数は下位のビット、`Bool` は 0 以外が真）。
- **panic の記録**: `ONSA_PANIC_HANDLER` の代わりに、panic は書き換えられる大域変数に値を書く。`onsa_panic_msg`・`onsa_panic_file` の値は 0 で終わる UTF-8 の番地、`onsa_panic_line` の値は行（0 は記録が無い）である。`.wasm` は記録を消さない。`panic_messages = false` では、`msg` と `file` は空の文字列を指す。
- **要る環境**: `.wasm` は WebAssembly の例外の命令を使う。
- **包み**は §14.3 のラッパーと同じ規則に従う。ホストは包みを使う JavaScript（ページ）で、違いは次の項で全てである。§14.3 の `[[plugin]]`、状態の保存と読み込み、遅れと尾の報告、バイパスは無い。知らない名前（flow、入力、`init` と `setTransport` の欄）は例外になる。`init`・`send`・`setTransport` の値は、呼んだ所で JavaScript の変換により入力の型に直し、直せない値は例外になる。`undefined` の欄は、書かなかったものと読む。スレッドの間のメッセージの形と、処理器の登録の名前は約束しない。
- **載る flow**: 包みに載るのは、`sample` の入出力が `F32` の 1 か 2 チャンネルで、`F64` のつまみが無く、整数と enum のつまみの `min` と `max` の絶対値がどれも 2^24 以下の flow である。
  ほかの flow は `.wasm` にだけ出し、ビルドはその flow と理由を知らせて成功で終わる。`createNode` に渡すと、`Promise` が同じ理由で失敗する。
- **ノード**: `createNode(context, <C の名前>, { init, module })` は `AudioWorkletNode` の `Promise` を返す。`init` は `init` の入力の値で、全て要る。`module` はコンパイル済みの `.wasm` で、省けば隣の `.wasm` を読む。`_init` が 1 を返せば `Promise` は失敗する。`close()` は処理を終える。
  ノードの入力は `sample` の入力の順、出力は出力の欄の順で、どちらも無い flow は無音の出力を一つ持つ。チャンネルの数が違う入力を持つ flow の 1 チャンネルの入力には、左右の平均を渡す。
- **パラメータ**: つまみ一つを、その文字列の ID を名前とする a-rate の `AudioParam` 一つで受ける。値は `scale` によらず値そのもので、enum では列挙子の ID である。enum の `AudioParam` には `minValue` と `maxValue` を決めない。
- **イベント**: `send(<入力の名前>, 値, 時刻)` で受ける。型は境界の型（§11.11）の全てで、`midi.Message` は 1〜3 バイトの並び、`()` は `undefined` である。`transport.Event` の入力には使えない（例外）。
  時刻は `AudioContext` の秒で、`ceil(時刻 × サンプルレート)` 番目のサンプルに置く。省いた時刻と過ぎた時刻は、届いた次の呼び出しの頭になる。同じ位置のイベントは送った順に並ぶ。
  イベントの出力は、型が境界の型の全てで、`detail` に `value` と `time` を持つ `output` イベントで渡す（`midi.Message` は `Uint8Array`）。
- **テンポと再生の状態**: `setTransport({ tempo, beat, bar_start, sig_num, sig_den, playing }, 時刻)` で受ける。欄は `@host` の種類（§11.7）と、再生中か（初めは偽）で、省いた欄は変えない。時刻の読みは `send` と同じで、値は置いた位置のものである。同じ位置では `send` のイベントより先に効く。
  包みはこれをホストの知らせとして §14.3 のとおりに写し、再生中は、AudioWorklet の `process` の一回の頭と `setTransport` の位置でだけ、`beat` を `tempo` で、`bar_start` を小節（`sig_num × 4 / sig_den` 拍）ごとに進める。`transport.Event` の入力は `playing` の変化だけを受ける。
- **panic**: `_process` が 1 を返したことは、ノードごとに一度、`console.error` と `panic` イベント（`message`・`file`・`line`）で知らせる。

```js
import { createNode } from "./vc_syn.js";

const context = new AudioContext();                    // 鳴らし始めは、ボタンなどの操作の中で context.resume()
const node = await createNode(context, "vc_voice");    // cutoff のつまみと notes の入力を持つ flow
node.connect(context.destination);

const t = context.currentTime + 0.05;
node.setTransport({ tempo: 90, beat: 0, playing: true }, t);
node.parameters.get("cutoff").setValueAtTime(800, t);  // 同じ時刻のノートは、新しい値を見る
node.send("notes", [0x90, 60, 100], t);
node.send("notes", [0x80, 60, 0], t + 0.5);
node.addEventListener("panic", (e) => console.log(e.detail.message, e.detail.file, e.detail.line));
```

包みを使わずに `.wasm` を直接呼ぶ例（`vc_gain` は、`sample` の入力 `x` とつまみ `g` を持つ flow）:

```js
const module = await WebAssembly.compileStreaming(fetch("vc_syn.wasm"));
const [section] = WebAssembly.Module.customSections(module, "onsa");
const flow = JSON.parse(new TextDecoder().decode(section)).flows.find((f) => f.name === "vc_gain");
const { exports: w } = new WebAssembly.Instance(module);

const page = w.memory.grow(1) * 65536;                 // 足したページだけを使う
const [params, input, output, state] = [page, page + 1024, page + 2048, page + 4096];
const f32 = new Float32Array(w.memory.buffer);         // memory.grow の後に作る

if (w.vc_gain_init(state, 0, 48000) !== 0) throw new Error("init");   // 状態は flow.size バイト
w.vc_gain_params_default(params);
f32[(params + flow.params.fields[0].offset) / 4] = 0.5;               // つまみ g
f32.fill(1, input / 4, input / 4 + 128);
w.vc_gain_process(state, params, input, output, 128);                 // 引数の並びは flow.process
console.log(f32[output / 4]);                                         // 0.5
```

---

