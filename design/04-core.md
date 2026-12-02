### 3.4 Core IR（`onsa_core`）

```rust
pub struct Module { types: Vec<TypeDef>, consts: Vec<ConstDef>, fns: Vec<FnDef>, flows: Vec<FlowMeta> }
pub struct FnDef {
    name: QualName,                       // dsp.voice.tick の形。C では __ 区切り
    params: Vec<Param>,                   // Param { local, mode: Borrow|Inout|Move, ty }
    ret: Ty, sret: bool,                  // 集成体を返すなら sret = true（§12.7）
    rt: bool, locals: Vec<Local>, body: Block,
    decl: Option<DefId>,                  // 元の宣言。`__eq`・`__ord`・`__drop` と flow の生成する関数は None（S-911）
    hoisted: Vec<LocalId>,                // 記憶域を関数の高さに置く局所変数（R-481。下の注）
}
pub enum Stmt { Let(LocalId, Expr), Assign(Place, Expr), Expr(Expr),
                If(Expr, Block, Block), While(Expr, Block), ForRange { local: LocalId, lo: Expr, hi: Expr, body: Block, inclusive: bool },
                Alias(LocalId, Place),  // 場所の参照。添字はこの文で一度評価して検査する。局所変数の kind は Alias { write }
                // Let の局所変数の kind が Unowned なら、Copy でない値を所有せずに名付ける（末尾が場所の読み。dump は `let unowned`）
                Break(u32), Continue(u32),  // 的のループまでにまたぐループの本体の数（降下は 0、正規化が条件の `while true` の分を足す。dump は `break 1`）
                Return(Option<Expr>),
                Exits(Vec<Block>),  // 腕を順に走らせ、Leave で抜けた腕の後は走らせない（一般の match。dump は `exits { … } or { … }`）
                Leave,             // 囲む最も内の Exits を抜ける（dump は `leave`）
                Drop { place: Place, when: Sure|IfLive, via: Option<FnId> } }  // 場所の値を終える。IfLive は根が生きている状態だけで終え、消えた・未定義・部分（経路の `Move` と、上書きでない経路の `Drop` の後。V-11）では何もしない。上書きの対（`Drop(p)` の次の文が同じ字の `Assign(p, …)`。添字の Bounds は比べない）の `Drop` は根の状態を変えない。対でない経路の `Drop` は根を部分にする。`inout` の引数と書き込みの別名の全体の `Drop` は、呼び出し側と参照先の場所を消さない。via は Parts の型の生成した `__drop`（V-12）
pub enum Expr { Lit(Lit, Ty), Local(LocalId), Const(ConstId),
                Unary(UnOp, Ty, Box<Expr>), Binary(BinOp, NumTy, Overflow, Box<Expr>, Box<Expr>),  // Overflow: Checked|Wrap|Sat
                Cmp(CmpOp, Ty, ..), Cast(Ty, Ty, ..), Call(FnId, Vec<Arg>), Prim(PrimId, Vec<Expr>),
                Field(Box<Expr>, u32), Index(Box<Expr>, Box<Expr>, Bounds),  // Bounds: Checked は境界検査付き、Known は範囲の内と決まった添字（区間の段が示したもの（§9.2）と process のサンプルループの入出力（S-196）。dump は `xs[known i]`）
                Struct(Ty, Vec<(u32, Expr)>), Array(Vec<Expr>),  // Struct: （欄の番号, 式）を書いた順に（§3.5）
                Repeat(Box<Expr>, u32), Tuple(Vec<Expr>),
                IfExpr(..), Switch(Box<Expr>, Vec<(Tag, Block)>),  // enum のタグで分岐。束縛は Field で取り出す
                Move(Place), Dup(Place),  // 場所の値。Move は Copy でない型で、場所はその後に消える。Dup は Copy でない Dup の型（V-12）
                Panic(MsgId) }
pub enum Place { Local(LocalId), Field(Box<Place>, u32), Index(Box<Place>, Expr, Bounds),
                 Payload(Box<Place>, u32, u32) }  // 列挙子（tag）のペイロードの欄。読むだけ。違う tag どうしは重なる（`paths::disjoint`）
```

（略記。今の定義は `crates/onsa_core/src/ir.rs`）

- 型は `Module.tys`（`Types`）の id の `CTy` で引く。`Types` は一段の `TyKind` を一度ずつ intern し、組込みの型は固定の id、struct と enum は `Module.types` を指す（W8-14 A1a）。型ごとの大きさ・並び・ビューを持つか・Copy かは `Module.facts`（`design/03-types.md` の「大きさと配置」の項）。
  降下は降ろせない型（この版の `Str`・Shared を含む型など）の代わりの型を作らない: そういう型を束縛か式の型に持つ単位は降下せず、E0200 を出す（束縛の段 `lower/body/mod.rs::bind_tys`、S-67 の判断、W8-16 B1）。

- 全ての式に型が付く。ジェネリクスは無い（単相化済み）。レートは無い（flow は降下済み）。
- `hoisted` は局所変数の記憶域の高さ（R-481、R-484、S-1118 (2)）。スコープ（`IfExpr`・`Switch` の腕と、`If`・`While`・`ForRange` のブロック）の外へ出る値（腕の値と、外の場所への代入）が届くビューの根のうち、そのスコープが宣言した局所変数と、`Let` のスコープの外の `Drop` の根（腕の一時、W8-04）を、`LocalId` の昇順で並べる。
  ブロック式は中の局所変数の寿命を閉じない。`Let` は腕の中のままで、バックエンドは記憶域を関数の頭に置き、`Let` を代入にする。判定は `lower/storage.rs` の一か所で、降下の `fold` の後に関数ごとに一度行う。
- 範囲の内と示せる配列の添字を `Known` にするのは区間の段（`bounds.rs`）の一か所で、`fold` の直後に関数ごとに一度行う（§9.2、S-1264）。降下は `process` のサンプルループのほかに `Known` を作らない。その後に正規化の段（`crates/onsa_core/src/order/`、`order::normalize`）、`storage`・`moves` の順に関数ごとに一度ずつ行う。正規化の後には `fold` をもう一度当て、正規化が作った形のうち畳んでも文が残らないもの（効果の無い被演算子の比較、文の自己代入、空の `for`）を畳む（R-540、S-288）。文の自己代入は Core の畳みが消し、腕とブロックの値が代入先そのものの形は C の後端が書かない（R-539）。
- `Prim` は `std.math` の `target` 宣言と組込みのメンバ（`trunc_sat_from`、`to_bits`、`Span.len` など）。`Prim` の一覧は `onsa_sema::prim` に置き（`onsa_core::prim` が再輸出する）、各バックエンドはこの一覧に対して対応表（`supports`）を持つ（表の欠けはテストで検出、`design/06-placement.md` の「`Prim` の表」の行）。
- `verify(Module)` は、常に（release も）段の境目ごとに走らせる（降下と正規化の後、ターゲットの pass の後）。失敗は内部エラー（終了コード 101、診断コード無し。S-67）で、破った規則の番号、関数名、Core の位置を報告し、その関数の Core のダンプを不具合の報告用に残す（レビュー R-82）。検証器は D-15 に従い、Core の構造から性質を確かめる。
  規則は次の一覧で全てである。規則ごとに、その規則だけを破った Core を手で作って検証器が拒むことを確かめる否定のテストを置く。Core の形を変えるときは、一覧・検証器・テストを一緒に直す。
  V-09・V-10・V-24・V-30 と V-13 の代入の分は、正規化した Core にだけ当てる。Core は自分の形（`Module::form`: 降下の後は `Lowered`、正規化の後は `Normal`）を持ち、段の境目の検証（定数の段を含む）はその形で行う（W8-03 C4a、2026-11-30）。正規化を外した Core（差分テストの `LowerOptions::skip_normalize`）は `Lowered` のまま。
  正規化は全ての関数を書き終える。受け持てない Core（名付けの型が引けない場所、場所でも視点でもない `inout` を取る、平らにしていない子のブロック）は `order::Halt` で内部エラー（`LowerFailure::Order`、終了コード 101）とする。

| 番号 | 規則 | 出典 |
|---|---|---|
| V-01 | 式の型が、式の種類ごとの規則と一致する（定数の初期化式を含む）。テストの関数は引数が無く値が `()`（§11.8） | T3-2、W8-02 |
| V-02 | プリミティブの引数の数・モード・型と結果の型が、`Prim` の表のシグネチャ（`onsa_core::prim::sig`。std の `target` 宣言と数とモードを単体テストで突き合わせる）と一致する | R-82、R-79 |
| V-03 | `Cast` は §3.3 の表で許される変換だけ（表は sema と共有する） | R-82 |
| V-04 | ローカルは、スコープの中で定義してから使う。分岐の腕と `If`・`While`・`ForRange` のブロック、`Logic` の右辺と `While` の条件と `Panic` の表示する値の中で定義したものは外で使えない（ブロック式は寿命と同じく名前のスコープも閉じない）。ただし `hoisted` の局所変数の全体の `Drop(_, IfLive)` は外でもよい（読みと書きは不可）。代入では定義にならない | R-82、R-06、W8-02、W8-04 |
| V-05 | 代入先と `inout` の引数は、書き込める場所である（借用で受け取った引数には書けない。見るのは場所の根で、`inout` の引数に渡したビューの局所変数（`Span` の `Let`）は元の場所に解き（`alias::written`）、ビューの局所変数を通した代入は sema の検査に頼る） | R-82 |
| V-06 | `rt` の関数から呼べるのは、`rt` の関数と、表で rt とされたプリミティブだけ（`rt` は std の宣言の行から引く）。`rt` の関数は `Drop` を持たない（生成した `__drop` は `rt` でない） | R-82、R-79 |
| V-07 | `Break(n)` / `Continue(n)` は、囲むループの本体を内から数えて n+1 番目のループのもので、そのループがある（ループの条件と `for` の反復元は本体の外で、外のループのもの。§7。的は検証器の歩きの一か所で解く）。`Leave` は `Exits` の腕の終わりに立つ（腕のブロックの最後の文か、そう立つ `If` のブロックの最後の文。どちらも値の無いブロック）。だからループをまたがない | T3-2、R-554 |
| V-08 | `Switch` は網羅的で、腕のタグは範囲の内で重ならない | T3-2 |
| V-09 | 書き込みを持つ式（`effects::Own::Writes`）と文の形（`Block`・`IfExpr`・`Switch`）は、文の位置（`walk::stand` が `Root` の子: `Let`・`Assign`・`Expr`・`Return` の式とブロックの値）にだけある（正規形の R1）。`panic` の表示する値も木の位置である。だから正規形のループの条件に `Break`・`Continue` は無い（条件の中の抜けは、正規化が条件を `while true` の本体に出して `Break(n)` で書く）。定数の初期化式は見ない | R-81、W8-03、R-554 |
| V-10 | 数えの単位（木）ごとに、効果の節点（`effects::own` が `Pure` でない節点と、検査付きの添字の段）は一つまで（正規形の R2）。木を始めるのは文とブロックの値と、`walk::stand` が `Own` の子（`if` 式の条件、`switch` の対象、宛先のリテラルの集成体を返す呼び出しの要素）で、文の条件・`Logic` の右辺・`for` の両端（正規形では V-24 で原子）は文の木にある。宛先のリテラルの他の要素はリテラルの木にあり、集成体を返す呼び出しの要素の前にその木の効果の節点があってはならない（C は呼び出しを初期化子の前に出し、初期化子の中の順は決めない）。文の形は、中に効果の節点・検査の段・ループと抜け・形の中で宣言しない場所への書き込みがあれば 1 と数える。代入は値と場所を一つの木で数え、値は要素の木をまたいで 1 まで。`panic` の表示する値と定数の初期化式は見ない | R-81、W8-03 |
| V-11 | 所有する局所変数（`LocalKind::Value` で型が Copy でない。`move`・`inout` の引数を含み、借用の引数を除く）は、ありうる状態の集合（生きている・消えた・未定義・部分）を持つ。読みと場所の根（代入の宛先の経路、`inout` の引数、`Alias` の参照先、`Move`・`Dup`・`Drop` の経路）は生きている状態だけで行う。全体の `Move` と `Drop(_, Sure)` は生きている状態で行い消えたにし、`Drop(_, IfLive)` は局所変数の全体にだけ置きどの状態でも消えたにし、経路の `Move`・`Drop` は根を部分にする（部分は中身を見ず、どの要求も満たす）。破棄の種類のある型の `Let` は生きていない状態だけで行い、`Let` と全体への `Assign` は生きているにする。`Move`・`Dup`・`Drop` の根は所有する局所変数（書き込みの別名は解いた根）。合流は届いて終わった道の和で、`Return`・`Panic`・`Break`・`Continue`・`Leave` の後は届かない。ループの頭は入口と、本体の終わりと `continue` の道が残した状態の和（一度で決まる）。ループの後は条件で抜ける道（リテラルの真の条件には無い）と `break` の和。スコープが閉じる所とそこを抜ける跳びでは、そのスコープの局所変数（破棄の種類のある `hoisted` を除く）は未定義になる。`inout` の引数は出口で生きている。所有しない局所変数（`LocalKind::Unowned`）は `Let` だけで定義し（全体の代入の宛先にならない）、型は Copy でなく、初期化式の末尾は全て場所の読み。値を取る位置（`move` の引数と値を置く位置。所有しない局所変数の `Let` の値を除く。ブロックと腕の値は親の位置を継ぐ）では、届く所で、所有する局所変数と所有しない局所変数を裸で読まない（`Move` で取る） | R-81、W8-04 |
| V-12 | `Drop(p, …)` の `p` の型の破棄の種類（型の事実の表の `drop`）が `None` でなく、`Parts` の型には生成した `__drop` の関数（`via`。宣言を持たず、引数一つ `move` でその型、値は `()`）を持ち、他の種類には持たない。`Move(p)` の型は Copy でなく、`Dup(p)` の型は Copy でない Dup（`RefCount` の型）である | R-81、W8-04 |
| V-13 | 集成体を作る式は宛先を持ち、宛先は構築に使う値と重ならない（判定は §5.2 と同じ関数）。W8-03 からは代入の値の根のリテラルが代入先を読まないことを見る（宛先の全体は W8-05） | R-81、S-76、W8-03 |
| V-14 | `sret` の印は返り値の型と一致し、`sret` の関数は返り値の置き場所のローカルを持ち、NRVO の記録はそれと一致する | R-81、R-80 |
| V-15 | ターゲットの pass の後: 記録した配置の性質（オフセットはアラインメントの倍数、フィールドは重ならない、大きさは最後のフィールドの終わり以上でアラインメントの倍数、bulk 領域には `@mem(bulk)` のフィールドだけ） | R-80、R-82 |
| V-16 | ターゲットの pass の後: flow のメタデータ（入力、出力、パラメータ）が、`State` / `Params` の型と生成した関数のシグネチャと一致する | R-82 |
| V-17 | flow の `init` は、状態の全てのフィールドを設定する。設定しないのは、flow の計画（§3.5）が「段の順で読む前に必ず書かれる」と記録したフィールドだけ | R-92 |
| V-18 | `hoisted` の局所変数は、本体のどこかの `Let` で定義し、本体の一番上の `Let` では定義しない（引数と `ForRange` の変数は `Let` を持たず、NRVO の局所変数は一番上の `Let`） | R-481 |
| V-19 | 欠番（V-25 の前半に移した） | |
| V-20 | ID（`FnId`・`ConstId`・`TypeId`・`LocalId`・`MsgId`・`CTy`）と、欄・組の要素・列挙子・`Payload` の番号が範囲の内で（`Switch` の腕のタグは V-08）、型の表の部分の `CTy` は自分より前にあり、型の事実の表（`Module.facts`）が型の表の全ての型を覆い、フィールドを読む型と構造体のリテラルの型が `Opaque` でない | R-82、W8-02 |
| V-21 | `Alias` の局所変数（`LocalKind::Alias`）は一つの `Alias` の文だけで定義し、`write: false` なら代入・`inout` の引数・`write: true` の `Alias` の根にならない。V-05・V-28 は別名を参照先の場所（`alias::resolve`）で見る。別名を通さずに書いた場所と、その後の別名の使いの場所（別名を根とする最も外の `Field`・`Index` の鎖の場所。鎖の無い使いは参照先の全体）が重なれば（`paths::disjoint`）、その使いを拒む（sema の E0702 と同じ比べ方。構造化した制御の上の一回の歩きで、道の届かない所（`Return`・`Panic`・`Break`・`Continue`・`Leave` の後）は見ない。合流は届いて終わった腕ごとに書いた場所の和、`Exits` とループの後は抜けた道ごとの和。ループの戻りの辺（本体の終わりと `continue`）の書きが、ループの前に名付けた別名のそのループの中の使いの場所と重なることも拒む）。呼び出しの `inout` の引数が書く場所は、呼び先の表（V-29）で狭める | R-81、W8-03、R-554 |
| V-22 | 式と文の入れ子の深さ（節点は `Block`・文・式・`Place`、関数の本体と定数の初期化式が 1）が `CORE_DEPTH_LIMIT`（1400）以下。降下の直後と各段の検証の頭で、明示のスタックで数える。§2.5 の深さの内の正しいプログラムは、定数の値の入れ子（宣言の鎖に比例、R-319 の残り）が上限を超えない限り通る（超えれば内部エラー。利用者の判断） | R-319、W8-02 |
| V-23 | `Panic` の表示する値（`shown`）は、空か二つで、二つなら `origin` が `Assert`。各値は繰り返せる（`effects::repeatable`: 書き込み・呼び出し・効果のある `Prim`・文の形を含まない）。表示する値は比べの後に読み直す（S-1261） | S-1261、W8-03 |
| V-24 | `ForRange` の端（`lo`・`hi`）はリテラル・定数・値の局所変数（`LocalKind::Value`）で、端の局所変数は本体の中で代入・`inout` の引数・`write: true` の `Alias` の参照先（`alias::resolve` の後の根）・`let`・内側の `ForRange` の変数の根にならない（端は輪の前に一度だけ評価する、§3.5・S-188） | S-188、W8-03 |
| V-25 | 範囲の内と決まった添字（`Bounds::Known`）は、flow に生成した `process`（`FlowFns::process`、名前で比べない）のサンプルループ（`ForRange`）の中にあるか、区間の段（`bounds.rs`）が範囲の内と示せる（検証器は段と同じ関数で示し直す） | S-196、S-1264 |
| V-26 | 書き位置の記録（`FlowMeta.states` の `below: N`）を持つ欄への書き込み（その欄で終わる場所への代入、その型の構造体のリテラルのその欄の要素）は区間が N 未満で、その欄そのものを `inout` の引数にしない（W8-07 までは `Zeroed` を 0 と数える）。区間の段はその欄の読みを `[0, N−1]` とみなす（型の全ての値がこれで保たれる。Core の外から状態を書く者の義務は R-536） | S-1264 |
| V-28 | `ForRange` の変数は、本体の中で代入・`inout` の引数・`let`・内側の `ForRange` の根にならない（V-25 の区間の前提） | S-1264 |
| V-29 | 関数ごと・`inout` の引数ごとの、本体が書きうる場所の表（`Module::writes`。引数からの段の並びか全体。正規化の前に一度作る）は本体の書き込みを覆う: 本体の各書き込み（`Assign` の場所と、呼び出しの `inout` の引数の書く場所。引数が場所そのもので呼び先が関数なら呼び先の表を継ぐ。別名と視点は解く）は、根が `inout` の引数ならその引数の表のある行の下にある。根が `inout` の引数でない局所変数で、型が視点を含むか場所の分からないものへの書き込みがあれば、全ての `inout` の引数の表が全体である。正規化と V-21 はこの表を同じ口（`writes::Writes::call`）で読む | R-538、W8-03 |
| V-30 | 代入の値の中の外へ見える書き込み（値の中で宣言した局所変数を除く。呼び出しの書く場所は V-29 の表）は、場所の添字が読む場所と重ならない（`paths::disjoint`）。場所の分からない根（`writes::unknown`）の書き込みと読みは全てと重なる | W8-03 |
| V-31 | 場所として読む子（射影 `Field`・`Index`・`Payload`・`Tag`・`SpanOf` の基、`Switch` の対象、呼び出しの借用の引数で集成体の型のもの）は、局所変数か定数を底とする `Field`・`Index`・`Payload` の鎖（C はこれらを左辺値で読む。他の式は正規化がその前の `let __t` に名付ける、N6）。宛先と `inout` の引数、`panic` の表示する値と定数の初期化式は見ない | W8-03 |

正規形の R3（評価順に並べる）と R4（条件の内側に出す）の順は、Core から元の順序が分からないので検証器では確かめない（V-30 は R3 のうち代入の値と場所の重なりだけを見る）。評価順の期待値付きテスト（§3.5 の oracle の生成器 `tools/evalorder.py` の事例と、C の `[[test.host]]` の `panic_message`・`panic_line`）と、正規化の前後の Core を解釈器で走らせて記録を比べる差分テスト（`onsa_tests` の `normalized.rs` と `tests/interp.rs`。インタプリタと C の差分テストは同じ正規化の後の Core を読むので、正規化の誤りを見ない）で押さえる（R-81）。
- テキスト形式 `onsa dump --core`（隠しコマンド）を持ち、golden テストにも使う。
- 追記（2026-10-05、レビュー R-92）: Core は「任意の型の、全てのビットが 0 の値」（`Zeroed`）を持たない。役割ごとに明示の形にする。
  (1) 後で全てを書く配列（`array.from_fn`、`par` の複製の結果）は、長さと「添字から要素を作る本体」を持つ「添字で配列を作る式」で表し、各要素を宛先に一度だけ作る（R-81 の結果の置き場所と所有の規則に合う。Affine の要素でも仮の値を上書きしない）。
  (2) flow の状態の初期値は、`init` が全てのフィールドを意味のある値で設定する（遅延と `prev` の初期値、省略時は `T.default()`（S-29、S-49）、書き込みの位置は 0、`_poisoned` は `false`、`_sample_rate` は引数）。
  段の順で読む前に必ず書かれるフィールド（`sample` から読まれる `block` の `let`、巻き上げた部分式）は flow の計画にその性質を記録し、Core では設定しないと明示する（言語からは観測できないので、バックエンドは決定的にするために 0 のビットで埋めてよい）。
  「型の既定値（`T.default()`）が全て 0 のビットか」は Core の型の情報として一度だけ決め（組込みの数・`Bool` と、それらだけを並べた derive の既定値は「全て 0」、手書きの `impl Default` は明示の値で設定する）、バックエンドは `memset` にまとめてよい。`T.ZERO`（`AnyNum` の加法の単位元）とは別のもので、初期値には使わない。
  インタプリタは、型の合わない値を黙って 0 として扱わず、内部エラーにする（検証器の V-02 をすり抜けたときの備え）。
