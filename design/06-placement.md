### 3.6 判断の置き場所（Q-14）

判断ごとの置き場所の表である。作業票と gate の直書きの検査（`rework-phase1.md` の W1-02）が参照する。新しい判断を置くときは、この表に足す（2026-10-07、点検 §4.3 から移し、K-05 で「定数の評価」の行を決めた）。

| 判断 | 置き場所 | 決定 |
|---|---|---|
| 名前の解決 | 型付けの前の一つの段。`BodyNames` に記録する（`PathRes`・`PatRes`・`StructRes`） | R-84、計画 §3.3 |
| 属性の名前、付けられる場所、値の一覧（E0005、旧形と `#[…]` の候補の置き換え先） | `onsa_syntax::attrs` の一つの表。構文解析器が場所の分かった所で問い合わせる | S-103、S-133、R-36、S-483（W3-08） |
| 署名 | 名前の段（収集・`use`）と、署名の段（宣言の順・署名の型・生成項目の型・整形性・生成項目の検査）に分ける（3.3） | R-84 (4) |
| 可視性の順と届く範囲、届かない理由の文面 | `resolve.rs` の `rank`・`narrower`・`reaches`・`seen`・`hidden_words`・`hidden_why`。使う所は、見出しの `sig/impls.rs::member_reach` と `sig/types.rs::check_reach`、使う側の `names/lookup.rs::Modules::member_reach`、フィールドの `structpat.rs` の `field_reach`・`whole_reach` | S-35、S-36、S-144、S-665、S-700 |
| 束縛の状態（借用か所有か） | 本体の型の推論の後、modes の前に一度だけ確定し、§5.4 の表を写す一つの関数で判定する | R-85、S-613 |
| 依存の図 | driver が一度だけ作る。std は役割の印で見分ける | R-88 |
| std のモジュールの一覧 | build.rs で生成する | R-80 (4) |
| 破棄の点 | modes が経路を見て列挙する | R-32 |
| Dup の値を消費する位置で移すか複製するか（手放し） | modes が消費の式ごとに一度だけ決める（`release.rs::release`。同じ呼び出しの他の引数との重なりは E0702 と同じ `exclusive.rs::changed_in_args`、後の使用で複製に戻すのは `release.rs::restore`）。複製になった消費は、理由とともに `BodyInfo::copied` に出す（S-1035、R-466、W6-04 U3・U12）。理由は §5.2 の移せる条件と経路に一つずつ対応する: 経路（`Part`）、借用の見出しの束縛（`Head`。鎖の先の所有の根）、借用の `for`・ガードが持つ場所（`Held`、E0715 と同じ判定）、同じ呼び出しの借用（`InCall`、E0702）、後の使用（`After`・`Loop`。`Loop` は戻りの辺だけを通って届いたとき）。行を書くのは本体の所有の束縛から来る値の消費だけ。破棄の点の後決めと効果の note（`effects.rs`。表だけを読む）が読み、Core（W8-04）は、Copy でない Dup の値を持つ所有の束縛の全体の消費を、行があれば複製、無ければ移動と読む | S-1030、R-255、R-466 |
| 効果の使用の記録 | 型付けと modes の後の一つの段。効果行は効果の宣言の ID の集合 | R-83、S-74 |
| 組込み | std の `impl` / `target` 宣言。Rust に残すのは `Prim`、§6.3 の暫定の表、`as`、lang item（`onsa_sema/src/lang.rs`）、`from_fn` の展開だけ | R-79、S-71 |
| `Prim` の表（std の `target` 宣言ごとの行と、後端が実装する演算の分類） | `onsa_sema::prim`。署名の段の後に一度、宣言ごとの行を `Analysis.prims` に記録し、降下はそれを具体化する（後端は `onsa_core::prim` の再輸出で読む）。シグネチャ、rt と効果は std の宣言が正で、行の引数の数と rt は単体テストで突き合わせる写し。後端が与えるかは後端ごとの `supports` | R-79、R-81、S-69 |
| `as` の表 | sema と検証器で共有する | R-81 |
| 場所の重なり | 一つの関数（段の関係は `onsa_sema::overlap::meet`。sema の `advance`、Core の `paths::disjoint`・`order::Index::down` が読む） | R-81 (3)、E0702、E0715 |
| 集成体の値を作る間に読む場所 | `paths::built_reads`（正規化の (DST) と V-13） | R-81 (3)、S-76、W8-05 |
| ビューの局所変数が見る場所 | `alias::Table::record`（正規化と検証器が同じ文から作る）、読みは `paths::resolved` | S-76、W8-05 |
| V-11 がタグの事実を読む条件の原子 | 原子の形は `Expr::tag_atom` 一つ（検証器の `verify/owned/facts.rs::held_tags` と降下の `lower/body/pat.rs::tags_of` が読む）。合成は二つ（`held_tags`: `&&` は両側、`||` は合流と `out_of`。`tags_of`: 腕を包むタグの射影で、`&&` は片側でも、`||` は両側があるとき）。原子を増やすときは両方を直す | R-588、R-590、W8-06 |
| 一般の道の `match`・`match~`・`arm_write` の対象を名付けずに読めるか | Core の `effects::unnamed` 一つ（裸の場所か、何も書かない定数の鎖で panic しないもの）。降下の `lower/build.rs`・`lower/body/pat.rs` が読み、他の対象は評価する位置で一度名付けて添字の検査をそこで一回だけ行う | R-558、W8-06 |
| 名前の定数の整数の値（添字の範囲と区間） | Core の `bounds::const_int` 一つ（区間の段の表 `Tables::consts` が一つの値のとき）。降下の `effects::in_range` と区間の段が読む | W8-06 |
| `Exits` の値（各腕の `Leave` の値） | Core の `walk::leaving`（`leaves!` の一つの字から共有と `&mut` の版）。`owns`・`paths`・`bounds`・検証器の型・降下の `storage` が読む | V-34、W8-06 |
| 節点とその子が書く場所 | Core の `alias::wrote` 一つ（子一つは `alias::child_wrote`）。V-11 の `verify/owned/written.rs`、`verify/pick.rs`、区間の段の事実の消しが読む。書きから消す事実の的は `bounds/facts.rs::targets` 一つ | V-11、W8-20 |
| ループの番地とループの中で書く場所の走査 | Core の `walk::loops`（番地は `walk::loop_at`）。区間の段の `bounds/facts.rs::loops` と V-11 の `written::in_loops` が読む | V-11、W8-20 |
| 条件から鍵の事実を出す読み | Core の `bounds::Env::conds` 一つ（形は `atom`）。区間の段と検証器が同じ `Env` で読み、`if` 式の腕の値（`Env::arms`）も呼ぶ | S-1298、W8-20 |
| ブロックの後に何も走らないか（区間の段） | `bounds` の `leaves` 一つ（抜ける・値か最後の文が panic）。値の合流、`if` 式の腕、抜ける腕の後の持ち越しが読む（`Exits` の値の `walk::leaving` とは別の判断） | W8-20 |
| 状態の欄を推さず V-26 が拒む形 | `bounds::Env::unbounded` 一つ（`inout` の引数、書く別名と `Pick` の選択肢が名付ける欄）。区間の段の両方の回と検証器の V-26 が読む | W8-20、R-639 |
| 鍵とリテラルの和が溢れないか | `bounds::Env::fits` 一つ（形は `bounds::raised`）。区間の段の後の回の印と検証器の V-41 が読む。条件の事実（`Env::atom`）も同じ `raised` で形を読む | R-639 |
| 参照で渡すかの分類 | `Mode::by_address`（C の後端も読む） | S-76、W8-05 |
| ホストと生成した C の状態の読み書きの順 | C の後端の `export.rs` の `fence` が、公開の `init`・`reset`・`process` と状態を読む `latency` の入口と全ての出口に `ONSA__FENCE` を出す。`init` は分けた bulk の番地も渡す。`free` は bulk の番地を読む前だけに出す。GCC・Clang で順を保つが、実効型の規則は変えない | §13.4、§14.2、W10-12、S-1427 |
| C の `restrict` を付ける引数 | C の後端の `names.rs` が `plan.flows` の `FlowFns::c_process()` を `Names::guarded_processes` に集め、`signature.rs` がその `__guarded` の先頭の状態ポインタにだけ付ける | W10-09、S-1425、S-1426 |
| 評価順・移動・コピー・破棄・結果の置き場所・NRVO | Core の一か所。§12.7 の保証（NRVO）は `lower/result.rs`（`FnDef.ret_local`、V-14）が決める。保証の外は `lower/homes.rs` が `ret_local` を読むだけで、重ねる場所を `FnDef.homes`（V-38）に記録する。状態の欄とタプルの欄にも同じ規則を使う。両方を `lower/moves.rs`・C と WASM の後端・dump・検証器が読む（WASM は小さな値の `homes` を結ばない。`onsa_backend_wasm/src/homes.rs`）。解釈器は差分試験の `with_homes` でだけ `homes` を別名として読む | R-80 (2)、R-81、W10-09 |
| 引数の写しで始まる結果を、引数と同じ記憶域に作れる関数 | `lower/old_reads.rs` が写しの後の検査の無い葉を写しの前に読む形を試し、`reuse` が付くときだけ置き換える。Core の `lower/homes.rs` の `reuse`（`FnDef.reuse`、V-40）が、どの関数の `homes` よりも前に決める。呼び手は同じファイルの `homes` の窓の例外で受ける（V-38）。C と WASM の後端は、その引数を結果へ丸ごと写す所（`FnDef::reused_copy`）で、番地が違うときだけ写す。dump と検証器も読む。解釈器は値の意味のまま評価し、差分試験の `with_homes` でだけ、引数を `inout` にした複製を呼ぶ | M5-08、R-632 |
| 読む要素を先に書く配列 | Core の `bounds::no_fill`（`FnDef.no_fill`、V-39）。`Known` の直接の代入と直後の代入に一度だけ使う書き込み用の別名を数え、先頭と末尾から書き済みの範囲を伸ばす。添字と端はリテラル・定数表の一点と検査付きの加減算で求める。空でない `..<` の変数とその一点分のずれも扱い、反復中の読みは反復前の範囲で調べ、書きは反復後に足す（§3.5、V-24・V-28）。書き済みの範囲だけを読む独立の配列は穴が残ってもよい。分岐・内側の輪・脱出・panic で未完成の証明を捨てる。C と WASM の後端は記録のある `Let` の初期化だけを省く。解釈器は本体をそのまま評価し（§12.5）、差分試験の `with_homes` でだけ `Unset` に替える | W10-10、M5-08 |
| 公開の flow の引数の並びと名前、C の名前、E0200 にする演算 | Core の `export.rs`（`FlowExport::init_args`・`process_args`）、`export/c_names.rs`、`prims.rs`。C と WASM の後端が読む | §14.2、§14.4、M6-02、M6-06 |
| WASM の関数の展開と、小さな集成体の置き場 | WASM の後端の `inline.rs`（計画は一度だけ。`SMALL`・`BUDGET`）と `regs.rs` の `leaves`（葉 8 個まで）。Core は変えない（C は処理系が行う） | §13.4、M6-05 |
| 局所変数の記憶域の高さ（腕・ブロックの外へ出るビューが読む局所変数） | Core の一か所（`lower/storage.rs`）。降下の後に関数ごとに一度、`FnDef::hoisted` に記録し、C の後端が読む | R-481、R-484、S-1118 |
| 到達と `walk` | Core の `reach` | R-80 (3) |
| Core の項目の名前（型・関数・定数の表の名前） | 項目の経路は `Lowerer::qual_name`、名前に入る型は `onsa_core::mangle`（`names.rs`、接頭の符号）、具体化の名前は `Lowerer::instance_name`、生成した部分の区切り `__` は `names::GEN` の一か所（W8-18 C3a）。処理系が作る区切りは `__` で始める（flow の `lower/flow/mod.rs::generated_name`、無名関数の `__fn_<k>`、`__eq`・`__ord`・`__drop`、包みの `__ctor`・`__prim`・`__value`・`__default`）。一意は検証器の V-33 | R-48、W8-11 |
| 関数の値を `fn!` の組にする位置 | 降下の `lower/body/call.rs` の `of_type`（引数と、型が `fn!` の合流の腕）。型の旗（`FnPtr` か `Closure`）は `Lowerer::measured_ty` の `STy::Fn` の腕一つで決める | S-1029、W8-09 |
| 無名関数の出口（`?`・`return`）と、捕捉の枠が `par` か無名関数か | sema の `BodyInfo::exits`・`BodyInfo::capturer`。from_fn の降下（`lower_from_fn`）が一度引く | S-192、R-567、W8-09 |
| Core の署名が Onsa の型と違う関数の値の包み（構築子・std の関数） | 降下の `lower/wrap.rs` の一つの表。生成した関数は `FnDef.wrapper` | S-1312、W8-09 |
| C の `fn!` の組の捕捉の引数（関数の最後の `env` 個） | C 後端の `emit/types.rs` の `env_split`（`FnDef.env`）。検証器の V-32 も同じ数を読む（W8-18 で一つに寄せる案） | W8-09 |
| 式の括弧の有無と内の範囲 | `onsa_syntax` の `Ast::parenthesized`・`Ast::inside`（括弧は節点を持たず、節点の `span` は括弧を含む。`Ast` の表が数と内の範囲を持つ。`inside` を読むのは括弧の中に書く候補と括弧の中を見る所だけ） | S-1316、S-1317、RF-31 |
| 式の形のトークンの範囲 | `onsa_syntax` の `Ast::token`（`lower` が一度だけ表に記す。自分の頭や尾の位置は範囲の端から数えない） | S-1317、W8-18 |
| 一つの単位から選ぶ診断の位置の順 | `onsa_diag::Diagnostic::place`（`Ast::bare` の `Bare` を引き、範囲の端の式の括弧を中の式の端に写す。出力の並べ方 `order_in_file` は生の範囲） | S-1317、W8-23 |
| 候補を挿す位置の範囲と slot の対 | sema の `slot.rs` の `Place::written`（外の範囲と括弧ごとの slot）・`Place::inside`（中の範囲と slot）が返す `Spot` | W8-23 |
| 名前の鎖の範囲と `found` | sema の `names/body/paths.rs` の `Names`（`span`・`start_before`。節点の書いた字で、囲む括弧を含む） | S-1316、S-1317、W8-23 |
| Core の値が Copy か（`TyFacts.copy`） | sema の宣言の種（`kind::of_decl`）を、降下が型を作る口（`Lowerer::new_type`）で受け取り、`layout.rs` が部品で畳む | W8-04 |
| 型と状態の大きさ・整列・オフセット | Core の `target.rs` の `lay_out`（`Module.layout`）一つ。宣言だけから頼む `lower::type_layouts` も同じ計算を通る | R-80、S-939、W9-04 |
| 大きさの上限の検査（E0409） | `target.rs` の `lay_out` の入口が、基準の配置（幅 4・bulk 無し）で見る。bulk を分けたビルドだけ、`report_regions` が届く状態の二つの領域を見る | S-1371、W9-16 |
| 状態の欄の型（Core の型、`onsa interface` の型の字） | sema の計画の `FlowInfo::field_ty` 一つ。降下の `state.rs` が Core の型に、`interface.rs` の `state_fields` が字・印・内訳にする。位置は `NamedLayout.state`（計画の欄の順）から | S-1381、S-65、W9-15 |
| 値がポインタを持つか（大きさが幅で変わる型。`TyFacts.pointer`） | Core の `layout.rs` が葉の型の形から決め、部品で畳む。`onsa interface` が読む | §12.1、W9-04 |
| Core の値の破棄の種類（`TyFacts.drop`） | `layout.rs` が葉の型の形から決め、集成体は部品で畳む（破棄する部品があれば `Parts`）。`Parts` の型の `__drop` は降下の `lower/drop.rs` が型ごとに一度作る | W8-04 |
| `Let` が値を所有しないか（`LocalKind::Unowned`） | Core の `owns::let_kind`。降下（借用の束縛・名付け）と正規化（`order::tree::hold`）が呼ぶ | W8-04 |
| 経路（`Field`・`TupleIndex`・`Index`）とビュー（`span_of`）の基が場所でないときの持ち方 | 降下の `lower/build.rs::inside` 一か所。Copy でなく末尾が全て場所の読み（`owns::reads_places`）の基は、入れ子のブロックを平らにし、末尾の分岐を `let unowned __base` に一度名付けて、経路をその場所に当てる。ほかの基は正規化が名付ける | R-562、W8-04 |
| `for` の端に残す局所（書かれない局所、V-24） | Core の区間の段の `bounds::fixed`（関数の全体で字面の根: 二つ目の `let`、代入、`inout` の引数、`for`、`write: true` の別名）を、区間の段と正規化が読む（`bounds::module` が関数ごとの表を返す）。端の形は `effects::end`。検証器の V-24・V-28 は本体の書き込みを `verify/scope.rs::unwritten` で見る（`fixed` の方が広く「書かれる」と数えるので、食い違いは余分な一時になる側） | W8-03 U7b2 |
| 場所として読む位置（C が左辺値で読む子: 射影の基、`Switch` の対象、集成体の借用の引数） | Core の `walk::read_as_place`（位置）と `walk::chain`（形）を、正規化（`order/node.rs`）・検証器の V-31・C の後端の `lvalue` が読む | W8-03 |
| 定数の評価 | Core の一つの評価器。型の位置の定数は、型の段が依存の順に要るときに評価させ、値は一度だけ記録する。Core の定数の評価の段は記録を読む | R-89 (2)、K-05 |
| 配置・bulk・E0819・E0820（E0409 は上の「大きさの上限の検査」の行） | ターゲットの pass | R-80 (1)、R-90 |
| bulk の型の分割と、「bulk を持つ状態を部分に持つ型」の判定 | Core の `bulk.rs` の `types` と `target.rs` の `bulk_states`。ビルドの pass（届くコードだけ、S-1375）と `onsa interface` の `type_layouts`（並べる型の宣言ごと）が同じ関数を読む | R-90、S-65、W9-07 |
| export の形 | export の計画 | R-89 (1) |
| 既定値が全て 0 のビットか | Core の型の情報 | R-92 |
| flow の計画（ノード、クロック、段、フィールド、名前、所属、帰還、構造上の位置） | sema の `Analysis::plan(FlowId)` 一つ。インスタンスの呼び先と子の状態の型もこの鍵を持つ。入力の段の組の選び方と内部名・状態の疑似型の表記は `flow/special.rs` に置く。Core は `Analysis::plan_name`、interface は子の鍵で `Analysis::state_name` を引く | R-91、S-86、R-92、S-1286 |
| C の名前の改名 | C バックエンドの一か所（衛生的な改名） | R-48 |
| 診断の登録簿の属性（出しうる段、修正候補が必須か、規則の note が必須か） | `onsa_diag` | R-87、D-04 |
| E0020 の規則の表（表の行は CST のトークンから修正候補を作る） | `onsa_syntax::foreign` | R-87、K-16 |
| キーワードの一覧 | `onsa_syntax::token` | R-87、K-16 |
| 診断を減らす処理 | driver の一か所 | S-59 |
| 構文の診断の有無 | 明示の印 | S-56 |
| trivia、修正候補の範囲、LSP の位置 | CST | R-86 |
| 浮動小数の字面から値への変換、`subst`、`bind_pat`、補間の分解 | それぞれ一つの関数 | R-20、R-30、R-80 |
| テストの事例とビルドの入口 | 一つの入口 | R-80 (5)、R-89 (3) |
| マニフェストの閉じた表 | 一つの表 | S-99 |
| 超越関数 | D-11 の `std/math/soft.onsa` | R-108、S-93 |
