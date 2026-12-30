# 仕様と手引きの字の案（S-1545）

- 基: dev `2e6e3a06d` の `spec/`。
- 審査: 第 1 版の §18.2 と手引きの項は、初めの審査と字の監査（M11-04、307 回目）に通した。扱いは `target/notes/307/m1104/review_summary.md` の「U2」。
  この第 2 版は、その後の決定の補い（gcc の扱い）を入れたもので、字の監査（308 回目、別の onsa-docs）の直し 5 件を親が当てた。
  利用者が了承し（2026-12-30、308 回目、「字の直しはマニュアル含めて進めて良いです」）、`spec/18-diagnostics.md` と `tasks/manual.md` に入れた。
- §15.5 と §13.4 は変えない。緩和が呼び先にも及ぶ事と、C で関数ごとの緩和として出す事は、今の字で足りる。

## §18.2（`spec/18-diagnostics.md`）、`onsa interface` の行

````
今  : 属性の `@param`・`@host`・`@latency`・`@export`（書いたキーと項だけを
新  : 属性の `@fp`・`@param`・`@host`・`@latency`・`@export`（書いたキーと項だけを
````

- 当てた写しは `target/notes/308/m1104/u2/patched/spec/`、差分は `target/notes/308/m1104/u2/spec.diff`。
- 名前の並びは §6.5 の属性の一覧の順。`@fp` には並べ替えるキーと項が無いので、同じ括弧の「§11.7・§11.6 の一覧の順に」はそのままで合う。
- 出力の属性の行どうしの順は、仕様の字では決まっていない。この差分は順の字を足さない（細部 S-1600）。

## 手引き（`tasks/manual.md` の「書くこと」に足す）

決定の 2 の実装（M11-04 U2、`a8e8699c4`）の後に足した。

今: 項は無い。

新:

```markdown
- **長い和と `@fp(relaxed)`（S-1545）:** 長い和（32 要素くらいから）が重いときは、その fn か flow に `@fp(relaxed)` を付ける。C の出力では、そこから呼ぶ fn と flow の演算にも効く。代わりに、結果が環境で変わり、呼び先の中の値による判断（`== 0.0`、浮動小数から求めた添字、変換の panic）も変わりうる（§15.5）。
  大きく速くなるのは、SIMD のある CPU を clang で組むときの長い和である（一例は x86-64 の clang 18 で、512 要素の内積が約 5 倍）。gcc と WASM では長い和は速くならない。Cortex-M7 の時間は測っていない。
  短い和が速くなるとは限らない（x86-64 の clang 18 で AVX2 を使う旗では、8〜16 要素の内積の時間が約 2 倍になった）。
  gcc では遅くなる形もある: 帰還のある小さい flow に付けた形と、付けていない親が毎サンプル呼ぶ小さい子に付けた形（後の形は、gcc が印の付いた子を、印の無い親にインライン展開しないため）。
  緩めてよい範囲が同じなら、細かい子ごとでなく、処理をまとめる親に付ける。付ける前と後を、対象の処理系と旗で測る。
  数は `tasks/fast_sum/README.md`、gcc の二つの形は S-1545 の補い（試作と、印を手で置いた C の値）。
```

## 同じ決定で直す他の文（実装の単位で直す）

| 場所 | 今の字 | 直す理由 |
|---|---|---|
| `crates/onsa_core/src/tests/reach_tests.rs` の `the_flows_that_reach_relaxed_code` | `assert!(m.flows[i].fns.generated().all(\|f\| !m.fn_(f).fp_relaxed));` | flow の印を生成する関数に付けると成り立たない |
| `crates/onsa_core/src/lower/flow/mod.rs` の `FlowMeta::fp_relaxed` の doc | 「The flow’s own annotation, independent of its generated functions (§13.4).」 | 生成する関数にも印が付く |
| `crates/onsa_backend_c/src/lib.rs` の冒頭の doc | 「a `@fp(relaxed)` function is relaxed by the runtime's marks」 | flow と、呼び先の写しにも印が付く |
| `crates/onsa_driver/src/interface.rs` の冒頭の doc | 「`@latency`, `@param` and `@host` metadata (§11.6–7)」 | `@fp` を出す（テキストと、JSON の `fp` の欄。S-1600） |
| `tests/spec/c_runtime/c_fp_relaxed.onsa` の頭の説明 | 「The attribute relaxes the function it is written on and nothing else」 | S-287 の後から古い（呼び先にも及ぶ） |
| `crates/onsa_tests/tests/c_fp_flags.rs` の冒頭 | 「Not written here, because the spec does not say: how `@fp(relaxed)` reaches a function that a relaxed function calls or that calls it (reported as a gap)」 | S-287 の後から古い（§15.5 が決めている） |

- `std/dsp.onsa` の `dot` の doc の但し書き（「Inside a call of a function or a flow marked `@fp(relaxed)`, this order and the exactness are not promised (spec §15.5).」）は、そのままでよい。
  `std/math.onsa` の `sum` の doc の「the relaxation reaches the operations of the functions it calls」は、実装の後に C の出力でもそのとおりになる。
