# ChatGPT によるコピー削減の提案（せんとれさんが 2026-12-14 にチャネルへ貼った本文）

元リンク: https://chatgpt.com/s/t_6b1f724f51b48191b9f5e6da816816e3
（ページ上の図・表の一部は貼り付け時に崩れているため、貼られたテキストのまま保存）

---

dev ブランチのCバックエンドとCore IRの実装を改めて読みました。

結論から言うと、私なら Destination Passing Style（DPS）の徹底と、記憶域の合体（Storage Coalescing） を中心に改善します。

Onsaは既にコピー削減のための基盤をかなり持っています。

仕組み	現在の実装
集成体の戻り値を出力ポインタで受け取る	sret
戻り値の記憶域に直接構築する	NRVO / ret_local
配列を宛先に直接構築する	Build
分岐ごとに宛先へ書き込む	assign_to()
読み書きの重複判定	alias / paths / writes
集成体のコピー箇所の検出	lower/moves.rs
コピーの監査	onsa audit –memory

GitHub +4

したがって、単純にsretを導入する、ポインタで渡す、NRVOを実装するといった一般的な対策では不十分です。

むしろ、既存のコピー削減機構が局所的にしか働かないところを、どう関数全体に広げるかが重要だと思います。

1. NRVOを一般化する

最初に手を入れるなら、lower/result.rs￼ です。

現在の nrvo() は、すべてのreturn経路が同一のローカル変数を返す場合に、その変数を戻り値の記憶域に配置しています。判定が単純で安全なのは良いのですが、最適化できる範囲が狭いです。GitHub

例えば、以下のようなCore IRを考えます（説明用の疑似コードです）。

let a = make_array();
let b = a;
let c = b;
return c;

現状のNRVOだけでは、概念的には次のようなCコードになります。

void f(Array* out) {
    Array a;
    make_array(&a);
    Array b = a;
    *out = b;
}

しかし、a と b がその後使われないなら、理想的にはこうできます。

void f(Array* out) {
    make_array(out);
}

現在の方式で残り得るコピー

Storage Coalescing適用後

重要なのは、言語上の変数と物理的な記憶域を分離することです。

LocalId -> StorageId

という対応関係を持たせれば、Core上は別の変数でも、互いの生存期間やアクセスが干渉しない場合は同じ記憶域を利用できます。

これはNRVOの一般化と考えられます。

2. Liveness Analysisによるコピー削減

今回の問題に対する本命はこれだと思います。

OnsaのCoreには Move がありますが、Copy型に対しては、値を読み出した後に元の変数が不要になるかどうかという情報が直接表現されていません。

しかし、Copy可能であることと、実際にコピーする必要があることは別です。

例えば、

let a = make_buffer();
let b = a;
process(b);

この場合、a がそれ以降使われず、a を参照するビューも残っていなければ、b のために記憶域を新しく確保する必要はありません。

一方、

let a = make_buffer();
var b = a;
modify(inout b);
process(a);

この場合はコピーが必要です。

この違いを関数単位の後方データフロー解析で判定します。

実装する際には次の情報が必要です。

* ローカル変数の最終使用箇所
* 分岐・ループを含む生存期間
* AliasやSpanを経由した間接的な使用
* 部分的な読み書き
* Closureによる捕捉

既存の alias、paths、writes が利用できるので、一から解析基盤を構築する必要はないと思います。

最初は集成体のローカル変数全体だけを対象にし、Aliasやビューを持つものを除外する保守的な実装でも十分価値があります。

3. Destination Passingをさらに伝播させる

現在の emit/fns/dest.rs￼ は既にかなり良い構造になっています。

assign_to() が最終的な宛先を受け取り、関数呼び出しや分岐、Build に伝播させています。GitHub

ただし、分岐内部に名前付きの変数が入ると、その変数からのコピーが残り得ます。

return if cond {
    let a = generate_a();
    a
} else {
    let b = generate_b();
    b
};

理想的なCコードは、

void generate(Array* out, bool cond) {
    if (cond) {
        generate_a(out);
    } else {
        generate_b(out);
    }
}

です。

現在の ret_local は戻り値に対応するローカル変数を一つ選ぶ構造ですが、この例では分岐ごとに異なる変数を out に対応させたいわけです。

記憶域の合体を導入すれば、

storage(a) = out
storage(b) = out

という形で、既存のNRVOの制約を緩和できます。

同様の考え方を構造体のフィールドやenumのpayloadにも拡張できると思います。

4. Mode::Move のC ABIを見直す

これは結構気になった箇所です。

ir.rs￼ の ￼Mode::by_address()￼ では、現在このような判定をしています。

match self {
    Mode::Inout => !matches!(tys.kind(ty), TyKind::Span(_)),
    Mode::Borrow => tys.is_aggregate(ty),
    Mode::Move => false,
}

つまり、集成体であっても Move はC上では値渡しになります。GitHub

例えば、256要素のF32配列を受け渡す場合を考えます。

void consume(Array1024 x);

所有権の移動が必要なだけなら、内部ABIを次のようにする余地があります。

void consume(Array1024* x);

呼び出し元で元の記憶域を再利用できるなら、コピーは不要です。

もちろん、単純に Mode::Move の by_address() を変更するだけではいけません。この関数はalias判定や宛先への直接構築の安全性にも利用されているためです。

私なら、意味論上の引数モードと、バックエンド上の引数の渡し方を分離します。

enum Passing {
    Scalar,
    ByValue,
    BorrowPtr,
    MutPtr,
    OwnedPtr,
}

大きな集成体の Move を OwnedPtr で扱い、呼び出し元の値がまだ必要な場合だけコピーを作ります。

公開C ABIは維持し、内部関数から導入するのがよいと思います。

5. restrict を活用する

生成されるCコードでは、ポインタの非alias性をCコンパイラに十分伝えられていない可能性があります。

例えば、

void transform(Array* out, const Array* src);

これではCコンパイラは原則として、out と src が重複する可能性を考慮します。

void transform(
    Array* restrict out,
    const Array* src
);

安全にこのようなコードを生成できれば、ロード・ストアの順序変更やレジスタへの値の保持などが容易になります。

Onsaでは既にV-13で、集成体を構築する宛先と、構築中に読み出す記憶域の重複を検査しています。GitHub

この保証をC側の最適化にも活用できる可能性があります。

ただし、SpanやClosureを経由する参照、外部からの呼び出し、ポインタの派生関係も考慮する必要があります。restrict の契約違反は未定義動作になるため、保証できる内部関数に限定すべきです。

実装コストに対して効果が期待できる施策ですが、実際の効果は生成コードとアセンブリで確認した方がよいでしょう。

6. Alias解析の精度を上げる

onsa_core/src/paths.rs￼ を見ると、現在の経路表現は次のようになっています。

pub enum Step {
    Field(u32),
    Index,
    Payload(u32, u32),
}

配列のインデックスについては、異なる添字でも保守的に重複するものとして扱います。GitHub

例えば、

buffers[0] = transform(buffers[1]);

buffers[0] と buffers[1] が重複しないことは明らかですが、現在の経路表現だけでは区別できません。

その結果、次のような一時変数が必要になるケースがあると考えられます。

Buffer temp;
transform(&temp, &buffers.a[1]);
buffers.a[0] = temp;

理想的には、

transform(&buffers.a[0], &buffers.a[1]);

で済みます。

最小限の拡張案

pub enum Step {
    Field(u32),
    Index,
    ConstIndex(u32),
    Payload(u32, u32),
}

まずは定数インデックスだけを区別します。

将来的には既存の bounds の区間解析を利用して、

IndexRange {
    min: u32,
    max: u32,
}

のような範囲による非重複判定も可能です。

ただし、現行の paths は言語の検査規則にも関係しているため、最適化専用の精密な判定を別に持ち、既存の言語規則を変えない方がよいかもしれません。

DSPでは多チャンネル処理、ポリフォニックなボイス管理、複数のフィルター状態など、集成体の配列を頻繁に扱うので、特に効果がありそうです。

7. コピー数ではなく、コピーの実行コストを監査する

既存の lower/moves.rs￼ にはコピー箇所とバイト数を集計する仕組みがあります。これは最適化の基盤として非常に有用です。

一方、現状の静的なコピー箇所の集計だけでは、実行時の影響は分かりません。GitHub

例えば、48kHz、ブロックサイズ64の場合、同じ1KiBのコピーでも実行位置によって負荷が大きく異なります。

コピーされるデータ量の比較

1回1,024 bytes・48kHz・64 samples/block

sample rate

49.152 MB/s

block rate

0.768 MB/s

64倍

同じコピー命令でも実行頻度によって負荷が異なる

コピー負荷シミュレーター

サンプルレート48 kHz

1回のコピーサイズ1 KiB

1回の処理あたりのコピー回数

2回

ボイス数

8

ブロックサイズ

163264128

sample rate

786.43

MB/s

block rate

12.29

MB/s

論理的なコピー量の概算。読み出しと書き込みを合計したデータ転送量はその2倍。キャッシュやCコンパイラによるコピー除去は考慮していません。

onsa audit --memory を拡張して、呼び出し頻度やループの反復回数を考慮したコピーコストを表示できると、最適化の優先順位を決めやすくなると思います。

8. どのコンパイル段階で最適化するべきか

私なら、Cコード生成器の中で場当たり的にコピーを消すのではなく、Coreの正規化後に記憶域を決定するパスを追加します。

Core Lowering

Constant Folding / Bounds

Order Normalization

Liveness Analysis

追加・拡張する処理

Destination Propagation

追加・拡張する処理

Storage Coalescing

追加・拡張する処理

Storage / Alias Verification

追加・拡張する処理

Memory Audit

C / WASM Backend

ただし、いきなりSSA形式やCFGベースの新しいIRに全面移行する必要はないと思います。

現在の構造化されたCore IRを維持しながら、記憶域割り当ての情報を別テーブルとして持つ方法が、Onsaの実装規模には適していると思います。

実装の優先順位

改善項目	期待効果	実装難度
安全な restrict の付与	中	低〜中
定数インデックスの非重複判定	中〜高	低〜中
Copy propagation	高	中
NRVOの一般化	高	中
Liveness Analysis	高	中〜高
Storage Coalescing	非常に高い	高
Move引数の内部ABI変更	高	高
集成体の部分的なスカラー化（SROA）	高	高

今回はソースコードの静的調査であり、実際に問題が発生しているOnsaプログラムのコンパイルや、生成Cコードのベンチマークまでは行っていません。効果の評価は設計上の見込みです。

個人的にOnsaと相性が良いと思う方向性

Onsaは、意味論上は集成体を値として扱いつつ、物理的には可能な限り記憶域を共有する言語にするとよいと思います。

MLIRのBufferizationにも近い考え方ですが、そのような大規模な基盤を導入する必要はありません。

値の独立性を保証することと、記憶域を独立させることを切り離す。

ここが重要です。

ユーザーやLLMにコピーを避けるための特殊なコードを書かせたり、inout を多用させたりするのは、Onsaの監査しやすさという思想からすると、あまり望ましくありません。

値セマンティクスで素直に記述したプログラムが、手書きのポインタベースのCに近いコードへ変換されることを目指すのがよいと思います。

必要であれば、次のことができます。

* NRVO一般化の詳細手順を教えて
* Liveness分析の具体的な実装方法を教えて
* Destination Passing伝播のコード例を教えて
