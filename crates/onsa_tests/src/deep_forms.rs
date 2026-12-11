//! The forms that go deep (spec §2.5; R-592): one list of the shapes of
//! source that nest to the depth limit of 256, for the nets under the limit
//! of the Core's depth (V-22, `onsa_core::CORE_DEPTH_LIMIT`) and the stack
//! (`onsa_diag::stack::STACK_SIZE`).
//!
//! A [`Form`] is one level of source (`wrap`), the innermost text (`inner`),
//! and what the function around it needs (a parameter list, a result, a
//! prelude of functions and types). [`Form::source`] makes a one-function
//! package of it nested `n` times, [`combined`] one package of every form (a
//! function `f_<name>` each), and [`fit`] finds the `n` that reaches the limit.
//! The tests of the shared list are in `tests/verify.rs`
//! (`every_deep_form_at_the_source_limit_stays_within_the_core_line`).
//!
//! A form is added by one entry of [`FORMS`]; the net takes it in with no
//! other change. The measure of the Core depth ([`core_depth`]) counts nodes
//! as V-22 does.

/// The depth limit of source (§2.5).
pub const SOURCE_LIMIT: usize = 256;

/// The line of the net: the Core of a form may take this many nodes for each
/// level of its source, and [`BASE_NODES`] besides (R-592: the limit of V-22 is
/// 16 a level; the line is one under the most the forms need now).
pub const LINE_NODES_A_LEVEL: usize = 12;
/// The nodes a function takes besides its levels.
pub const BASE_NODES: usize = 128;

/// A function or a flow.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Fn,
    Flow,
}

/// A part of the package the forms share: declarations (and the `use` lines
/// they need), written once in a package of many forms.
#[derive(Clone, Copy, Debug)]
pub struct Prelude {
    pub name: &'static str,
    pub uses: &'static str,
    pub text: &'static str,
}

const LP: Prelude = Prelude {
    name: "lp",
    uses: "",
    text: "pub flow lp(x: F32 at sample) -> F32 at sample {\n  x * 0.5 + prev~(x) * 0.5\n}\n",
};
const IDU: Prelude = Prelude { name: "idu", uses: "", text: "fn idu(a: U32) -> U32 { a }\n" };
const IDI: Prelude = Prelude { name: "idi", uses: "", text: "fn idi(a: I32) -> I32 { a }\n" };
const ID2: Prelude = Prelude { name: "id2", uses: "", text: "fn id2(a: U32) -> I32 { 1 }\n" };
const IDB: Prelude = Prelude { name: "idb", uses: "", text: "fn idb(a: Bool) -> Bool { a }\n" };
const IDK: Prelude = Prelude { name: "idk", uses: "", text: "rt fn idk(a: U32) -> U32 { a }\n" };
const IDBT: Prelude = Prelude { name: "idbt", uses: "", text: "rt fn idbt(a: Bool) -> Bool { a }\n" };
const C2: Prelude = Prelude { name: "c2", uses: "", text: "fn c2(c: Bool) -> U32 { 1 }\n" };
const H: Prelude = Prelude { name: "h", uses: "", text: "fn h() {}\n" };
const BUMP: Prelude =
    Prelude { name: "bump", uses: "", text: "fn bump(inout k: U32) -> Bool {\n  k = k + 1\n  k > 3\n}\n" };
const SUM2: Prelude =
    Prelude { name: "sum2", uses: "", text: "pub rt fn sum2(xs: [F32; 2]) -> F32 {\n  xs[0] + xs[1]\n}\n" };
const TRYG: Prelude = Prelude { name: "tryg", uses: "", text: "pub fn tryg(a: I32) -> Option[I32] {\n  Some(a)\n}\n" };
const QENUM: Prelude =
    Prelude { name: "qenum", uses: "", text: "pub enum Q {\n  A(Buf[F32], U32),\n  B(U32, Buf[F32]),\n}\n" };
const MKQ: Prelude = Prelude { name: "mkq", uses: "", text: "fn mkq() -> Q uses {Alloc} { Q.A(Buf.zeroed(1), 0) }\n" };
const FXD: Prelude = Prelude {
    name: "fxd",
    uses: "use std.text.FixedStr\n",
    text: "pub enum R {\n  A(U32),\n  C(Buf[F32]),\n  D,\n}\n\nfn mk() -> (R, FixedStr[4]) uses {Alloc} {\n  (R.D, \"abc\")\n}\n",
};

/// One form: its source for `n` levels is `Form::source`.
#[derive(Clone, Copy)]
pub struct Form {
    /// The name, also the function `f_<name>` of [`combined`].
    pub name: &'static str,
    pub kind: Kind,
    /// The parameter list and the result type (`""`: none).
    pub params: &'static str,
    pub ret: &'static str,
    pub prelude: &'static [Prelude],
    /// The innermost text, and one level around `e` (the `i`-th, from 0).
    pub inner: &'static str,
    pub wrap: fn(e: &str, i: usize) -> String,
    /// The body around the nest of `n` levels.
    pub body: fn(nest: &str, n: usize) -> String,
    /// Declarations of this form alone, that depend on `n`.
    pub decls: fn(n: usize) -> String,
}

fn whole(nest: &str, _: usize) -> String {
    nest.to_string()
}

fn no_decls(_: usize) -> String {
    String::new()
}

const D: Form = Form {
    name: "",
    kind: Kind::Fn,
    params: "",
    ret: "",
    prelude: &[],
    inner: "x",
    wrap: |e, _| e.to_string(),
    body: whole,
    decls: no_decls,
};

const FLOW_P: &str = "x: F32 at sample, c: Bool at sample, k: U32 at sample";
const FLOW_R: &str = "F32 at sample";
const FLOW: Form = Form { kind: Kind::Flow, params: FLOW_P, ret: FLOW_R, prelude: &[LP], ..D };
const FLOW_X: Form = Form { params: "x: F32 at sample", ..FLOW };
const FLOW_XC: Form = Form { params: "x: F32 at sample, c: Bool at sample", ..FLOW };
const KC: Form = Form { params: "k: U32, c: Bool, x: I32", ret: "I32", ..D };
const CX: Form = Form { params: "c: Bool, x: I32", ret: "I32", ..D };
const KCU: Form = Form { params: "k: U32, c: Bool", ret: "", inner: "h()", prelude: &[H], ..D };
const OPT: Form = Form { params: "k: U32, c: Bool, x: Option[I32]", ret: "Option[I32]", ..D };
const QU: Form = Form { params: "q: Q, x: U32", ret: "U32", prelude: &[QENUM], ..D };
const ARR: fn(usize) -> String = |n| {
    // The nested array type of `n` levels, of one `I32` at the bottom.
    format!("{}I32{}", "[".repeat(n), "; 1]".repeat(n))
};

/// Every form. The first group is the break side's of W8-06 U9 (about 70
/// shapes, those that run: the guarded arm of a refutable pattern, a subject
/// that is a call or is no place, a `FixedStr` literal pattern, an owned
/// `Buf`, a position of a statement, a branch, a loop, a closure, an index, a
/// right operand, a block, a flow), the second the forms the Core's depth was
/// first measured on (`tests/verify.rs`, W8-02 to W8-03), the third the six of
/// the stack measure of `tests/interp_stack.rs`.
pub static FORMS: &[Form] = &[
    // ---- a guarded arm of a refutable pattern: the arm's test and the guard
    Form { name: "guard2", wrap: |e, _| format!("match k {{\n 0 if c => {e},\n _ => 1,\n }}"), ..KC },
    Form {
        name: "oo3g",
        params: "o: Option[Option[Option[I32]]], x: I32",
        wrap: |e, i| format!("match o {{\n Some(Some(Some(v{i}))) if v{i} > 0 => {e},\n _ => 1,\n }}"),
        ..KC
    },
    Form {
        name: "tupg",
        params: "t: (Option[I32], (U32, Bool)), x: I32",
        wrap: |e, i| format!("match t {{\n (Some(v{i}), (0, true)) if v{i} > 0 => {e},\n _ => 1,\n }}"),
        ..KC
    },
    Form {
        name: "variant_bind",
        params: "o: Option[I32], x: I32",
        wrap: |e, i| format!("match o {{\n Some(v{i}) if v{i} > 0 => {e},\n _ => 1,\n }}"),
        ..KC
    },
    Form {
        name: "g3",
        wrap: |e, _| format!("match k {{\n 0 if c => 5,\n 1 if c => 6,\n 2 if c => {e},\n _ => 1,\n }}"),
        ..KC
    },
    Form {
        name: "choiceg",
        params: "t: (I32, I32), x: I32",
        wrap: |e, i| format!("match t {{\n (v{i}, 0) | (v{i}, 1) | (v{i}, 2) if v{i} > 0 => {e},\n _ => 1,\n }}"),
        ..KC
    },
    // ---- where the nest is: in the guard, in the subject
    Form { name: "inguard", wrap: |e, _| format!("match k {{\n 0 if ({e}) > 0 => 3,\n _ => 1,\n }}"), ..KC },
    Form {
        name: "subject_of_match",
        params: "k: U32, x: U32",
        ret: "U32",
        wrap: |e, _| format!("match {e} {{\n 0 => x,\n _ => x,\n }}"),
        ..D
    },
    // ---- the subject: a call, a sum, a tuple, a `Some` (no place)
    Form {
        name: "callsubj",
        prelude: &[IDU],
        wrap: |e, _| format!("match idu(k) {{\n 0 if c => {e},\n _ => 1,\n }}"),
        ..KC
    },
    Form {
        name: "callsubj_nog",
        prelude: &[IDU],
        wrap: |e, _| format!("match idu(k) {{\n 0 => {e},\n _ => 1,\n }}"),
        ..KC
    },
    Form { name: "binsubj", wrap: |e, _| format!("match k + 1 {{\n 0 if c => {e},\n _ => 1,\n }}"), ..KC },
    Form { name: "tupsubj", wrap: |e, _| format!("match (k, c) {{\n (0, true) if c => {e},\n _ => 1,\n }}"), ..KC },
    Form {
        name: "optsubj",
        prelude: &[C2],
        wrap: |e, i| format!("match Some(k) {{\n Some(v{i}) if v{i} > c2(c) => {e},\n _ => 1,\n }}"),
        ..KC
    },
    Form {
        name: "bindcall",
        prelude: &[IDU],
        params: "k: U32, x: I32",
        wrap: |e, i| format!("match idu(k) {{\n v{i} if v{i} > 0 => {e},\n _ => 1,\n }}"),
        ..KC
    },
    Form {
        name: "choicecall",
        prelude: &[IDU],
        params: "k: U32, x: I32",
        wrap: |e, _| format!("match idu(k) {{\n 0 | 1 | 2 if k > 0 => {e},\n _ => 1,\n }}"),
        ..KC
    },
    // ---- an arm with no guard, and arms that leave
    Form { name: "arm_noguard", wrap: |e, _| format!("match k {{\n 0 => {e},\n _ => 1,\n }}"), ..KC },
    Form { name: "arm_return", wrap: |e, _| format!("match k {{\n 0 => {e},\n _ => {{ return 1 }},\n }}"), ..KC },
    Form {
        name: "retarm",
        wrap: |e, _| format!("match k {{\n 0 if c => {e},\n 1 if c => {{ return 3 }},\n _ => {{ return 1 }},\n }}"),
        ..KC
    },
    // ---- a pattern of a `FixedStr` literal, with and with no guard
    Form {
        name: "fxd",
        params: "c: Bool, x: U32",
        ret: "U32",
        prelude: &[FXD],
        wrap: |e, _| format!("match mk() {{\n (R.D, \"abc\") if c => {e},\n _ => 1,\n }}"),
        ..D
    },
    Form {
        name: "fxd_nog",
        params: "c: Bool, x: U32",
        ret: "U32",
        prelude: &[FXD],
        wrap: |e, _| format!("match mk() {{\n (R.D, \"abc\") => {e},\n _ => 1,\n }}"),
        ..D
    },
    Form {
        name: "fxd_bind",
        params: "c: Bool, x: U32",
        ret: "U32",
        prelude: &[FXD],
        wrap: |e, i| format!("match mk() {{\n (R.C(b{i}), \"abc\") if b{i}.len() > 0 => {e},\n _ => 1,\n }}"),
        ..D
    },
    Form {
        name: "fxdp",
        params: "v: (R, FixedStr[4]), c: Bool, x: U32",
        ret: "U32",
        prelude: &[FXD],
        wrap: |e, _| format!("match v {{\n (R.D, \"abc\") if c => {e},\n _ => 1,\n }}"),
        ..D
    },
    Form {
        name: "fxdp_nog",
        params: "v: (R, FixedStr[4]), c: Bool, x: U32",
        ret: "U32",
        prelude: &[FXD],
        wrap: |e, _| format!("match v {{\n (R.D, \"abc\") => {e},\n _ => 1,\n }}"),
        ..D
    },
    // ---- a type that is dropped: an owned or borrowed `Buf`
    Form {
        name: "qown",
        params: "move q: Q, x: U32",
        wrap: |e, i| format!("match q {{\n Q.A(b{i}, m{i}) if b{i}.len() > m{i} => {e},\n _ => 1,\n }}"),
        ..QU
    },
    Form {
        name: "qborrow",
        wrap: |e, i| format!("match q {{\n Q.A(b{i}, m{i}) if b{i}.len() > m{i} => {e},\n _ => 1,\n }}"),
        ..QU
    },
    Form {
        name: "choice_buf",
        wrap: |e, i| {
            format!("match q {{\n Q.A(b{i}, m{i}) | Q.B(m{i}, b{i}) if b{i}.len() > m{i} => {e},\n _ => 1,\n }}")
        },
        ..QU
    },
    Form {
        name: "qcall",
        params: "x: U32",
        prelude: &[QENUM, MKQ],
        wrap: |e, i| format!("match mkq() {{\n Q.A(b{i}, m{i}) if b{i}.len() > m{i} => {e},\n _ => 1,\n }}"),
        ..QU
    },
    Form {
        name: "qcallch",
        params: "x: U32",
        prelude: &[QENUM, MKQ],
        wrap: |e, i| {
            format!("match mkq() {{\n Q.A(b{i}, m{i}) | Q.B(m{i}, b{i}) if b{i}.len() > m{i} => {e},\n _ => 1,\n }}")
        },
        ..QU
    },
    // ---- a position of a statement
    Form { name: "unitg", wrap: |e, _| format!("match k {{\n 0 if c => {e},\n _ => h(),\n }}"), ..KCU },
    Form {
        name: "unitgif",
        wrap: |e, _| format!("if c {{ match k {{\n 0 if c => {e},\n _ => h(),\n }} }} else {{ h() }}"),
        ..KCU
    },
    Form {
        name: "stmtcall",
        prelude: &[H, IDU],
        wrap: |e, _| format!("match idu(k) {{\n 0 if c => {e},\n _ => h(),\n }}"),
        ..KCU
    },
    // ---- `if`, `else if`, `?`, a block
    Form { name: "ifelse", wrap: |e, _| format!("if c {{ {e} }} else {{ 1 }}"), ..CX },
    Form {
        name: "elseif",
        params: "c: Bool, d: Bool, x: I32",
        wrap: |e, _| format!("if c {{ 2 }} else if d {{ {e} }} else {{ 1 }}"),
        ..CX
    },
    Form { name: "ifcall", prelude: &[IDB], wrap: |e, _| format!("if idb(c) {{ {e} }} else {{ 1 }}"), ..CX },
    Form {
        name: "ifcall_and",
        prelude: &[IDB],
        wrap: |e, _| format!("if idb(c) && idb(c) {{ {e} }} else {{ 1 }}"),
        ..CX
    },
    Form { name: "try", params: "x: Option[I32]", ret: "Option[I32]", wrap: |e, _| format!("Some(({e})?)"), ..D },
    Form { name: "try_arm", wrap: |e, _| format!("match k {{\n 0 if c => Some(({e})?),\n _ => None,\n }}"), ..OPT },
    Form {
        name: "try_chain",
        params: "x: I32",
        ret: "Option[I32]",
        prelude: &[TRYG],
        wrap: |e, _| format!("tryg({e})?"),
        body: |nest, _| format!("Some({nest})"),
        ..D
    },
    Form {
        name: "letblk",
        wrap: |e, i| format!("match k {{\n 0 if c => {{ let a{i} = {e}\n a{i} }},\n _ => 1,\n }}"),
        ..KC
    },
    Form {
        name: "blocks",
        params: "",
        ret: "I32",
        inner: "1",
        wrap: |e, i| format!("{{ let a{i} = {e}\n a{i} }}"),
        ..D
    },
    Form {
        name: "bindvar",
        prelude: &[IDU],
        wrap: |e, i| {
            format!("match idu(k) {{\n 0 if c => {{ var q{i} = {e}\n q{i} = q{i} + 1\n q{i} }},\n _ => 1,\n }}")
        },
        ..KC
    },
    // ---- loops
    Form {
        name: "for_index",
        params: "n: I32, x: I32",
        ret: "I32",
        wrap: |e, i| format!("{{ var r{i} = 0\n for j{i} in 0 ..< n {{ r{i} = ({e}) + j{i} }}\n r{i} }}"),
        ..D
    },
    Form {
        name: "for2",
        params: "n: U32, x: I32",
        ret: "I32",
        wrap: |e, i| format!("{{ var r{i} = 0\n for _ in 0 ..< n {{ r{i} = {e} }}\n r{i} }}"),
        ..D
    },
    Form {
        name: "whilem",
        wrap: |e, i| {
            format!("{{ var r{i} = 0\n while c {{ r{i} = match k {{ 0 if c => {e}, _ => 1 }}\n break }}\n r{i} }}")
        },
        ..KC
    },
    Form {
        name: "loopbrk2",
        wrap: |e, i| {
            format!(
                "{{ var r{i} = 0\n while true {{\n match k {{ 0 if c => {{ r{i} = {e}\n break }}, _ => {{ break }} }}\n }}\n r{i} }}"
            )
        },
        ..KC
    },
    // ---- an aggregate, a call, a method, a closure, an index, a right operand
    Form { name: "tuple", wrap: |e, _| format!("match k {{\n 0 if c => ({e}, 1).0,\n _ => 1,\n }}"), ..KC },
    Form {
        name: "callarg",
        prelude: &[IDI],
        wrap: |e, _| format!("match k {{\n 0 if c => idi({e}),\n _ => 1,\n }}"),
        ..KC
    },
    Form {
        name: "closure",
        wrap: |e, i| format!("match k {{\n 0 if c => (fn(a{i}: I32) -> I32 {{ a{i} + ({e}) }}).(1),\n _ => 1,\n }}"),
        ..KC
    },
    Form { name: "closure_alone", wrap: |e, i| format!("(fn(a{i}: I32) -> I32 {{ {e} }}).(1)"), ..KC },
    Form {
        name: "closure_match",
        prelude: &[IDU],
        wrap: |e, i| format!("(fn(a{i}: I32) -> I32 {{ match idu(k) {{ 0 if c => {e}, _ => a{i} }} }}).(1)"),
        ..KC
    },
    Form {
        name: "idx",
        prelude: &[IDU],
        wrap: |e, _| format!("[{e}, 2, 3][match idu(k) {{ 0 if c => 1, _ => 2 }}]"),
        ..KC
    },
    Form {
        name: "binrhs",
        prelude: &[IDU, ID2],
        wrap: |e, _| format!("id2(k) + (match idu(k) {{ 0 if c => {e}, _ => 2 }})"),
        ..KC
    },
    Form {
        name: "andmatch",
        params: "k: U32, c: Bool, x: Bool",
        ret: "Bool",
        wrap: |e, _| format!("match k {{\n 0 if c => c && ({e}),\n _ => false,\n }}"),
        ..D
    },
    Form {
        name: "logic_writes",
        params: "c: Bool, x: U32",
        ret: "Bool",
        prelude: &[BUMP],
        inner: "(c && c)",
        wrap: |e, _| format!("c && (bump(inout k) && {e})"),
        body: |nest, _| format!("var k = x\n  {nest}"),
        ..D
    },
    Form {
        name: "while_heads",
        params: "x: U32",
        ret: "U32",
        prelude: &[BUMP],
        inner: "(bump(inout k))",
        wrap: |e, _| format!("({{\n  while {e} {{}}\n  bump(inout k)\n}})"),
        body: |head, _| format!("var k = x\n  while {head} {{}}\n  k"),
        ..D
    },
    // ---- a flow: `match~`, `if~`, `prev~`, `par~`, a call
    Form { name: "flow_calls", wrap: |e, _| format!("lp~({e})"), ..FLOW },
    Form { name: "mtilde_arm", wrap: |e, _| format!("match~ k {{\n 0 => {e},\n _ => lp~(x),\n }}"), ..FLOW },
    Form { name: "mtildeg", wrap: |e, _| format!("match~ k {{\n 0 if c => {e},\n _ => lp~(x),\n }}"), ..FLOW },
    Form {
        name: "mtildeg2",
        wrap: |e, _| format!("match~ k {{\n 0 if c => {e},\n 1 if c => lp~(x),\n _ => lp~(x),\n }}"),
        ..FLOW
    },
    Form {
        name: "mtilde_bind",
        wrap: |e, i| format!("match~ k {{\n v{i} if v{i} > 0 => {e},\n _ => lp~(x),\n }}"),
        ..FLOW
    },
    Form { name: "iftilde", wrap: |e, _| format!("if~ c {{ {e} }} else {{ lp~(x) }}"), ..FLOW_XC },
    Form {
        name: "mtilde_in_if",
        wrap: |e, _| format!("if~ c {{ match~ k {{\n 0 if c => {e},\n _ => lp~(x),\n }} }} else {{ lp~(x) }}"),
        ..FLOW
    },
    Form { name: "prevx", wrap: |e, _| format!("match~ k {{\n 0 if c => prev~({e}),\n _ => lp~(x),\n }}"), ..FLOW },
    Form { name: "prev_chain", wrap: |e, _| format!("prev~({e})"), ..FLOW_X },
    Form {
        name: "par_sums",
        prelude: &[LP, SUM2],
        inner: "lp~(lp~(lp~(x)))",
        wrap: |e, i| format!("sum2(par~ i{i} in 0 ..< 2 {{ lp~({e}) }})"),
        ..FLOW_X
    },
    Form {
        name: "mtcall",
        prelude: &[LP, IDK],
        wrap: |e, _| format!("match~ idk(k) {{\n 0 if c => {e},\n _ => lp~(x),\n }}"),
        ..FLOW
    },
    Form {
        name: "mtcall_nog",
        prelude: &[LP, IDK],
        wrap: |e, _| format!("match~ idk(k) {{\n 0 => {e},\n _ => lp~(x),\n }}"),
        ..FLOW
    },
    Form {
        name: "iftcall",
        prelude: &[LP, IDBT],
        wrap: |e, _| format!("if~ idbt(c) {{ {e} }} else {{ lp~(x) }}"),
        ..FLOW_XC
    },
    // ---- the forms of the stack measure (`tests/interp_stack.rs`)
    Form { name: "wrapping_add", params: "x: I32", ret: "I32", wrap: |e, _| format!("x +% ({e})"), ..D },
    Form {
        name: "if_chain",
        params: "x: I32",
        ret: "I32",
        wrap: |e, _| format!("if x > 0 {{ {e} }} else {{ x }}"),
        ..D
    },
    Form { name: "tuple_field", params: "x: I32", ret: "I32", wrap: |e, _| format!("({e}, 0).0"), ..D },
    Form { name: "call_chain", params: "x: I32", ret: "I32", prelude: &[IDI], wrap: |e, _| format!("idi({e})"), ..D },
    Form {
        name: "literal",
        params: "x: I32",
        ret: "I32",
        wrap: |e, _| format!("[{e}]"),
        body: |nest, _| format!("let xs = {nest}\n  glit(xs)"),
        decls: |n| format!("fn glit(_: {}) -> I32 {{ 0 }}\n", ARR(n)),
        ..D
    },
    Form {
        name: "literal_index",
        params: "x: I32",
        ret: "I32",
        wrap: |e, _| format!("[{e}]"),
        body: |nest, n| format!("let xs = {nest}\n  xs{}", "[0]".repeat(n)),
        ..D
    },
];

/// The source that is `n` wraps of `form`, as one function `f_<name>` (a
/// flow for [`Kind::Flow`]) with the declarations the form has of its own.
pub fn function(form: &Form, n: usize) -> String {
    let nest = (0..n).fold(form.inner.to_string(), |e, i| (form.wrap)(&e, i));
    let body = (form.body)(&nest, n);
    let (keyword, alloc) = (
        if form.kind == Kind::Flow { "flow" } else { "fn" },
        form.params.contains("Buf") || form.prelude.iter().any(|p| p.text.contains("Buf")),
    );
    let effects = if alloc { " uses {Alloc}" } else { "" };
    let ret = if form.ret.is_empty() { String::new() } else { format!(" -> {}", form.ret) };
    format!("{}pub {keyword} f_{}({}){ret}{effects} {{\n  {body}\n}}\n", (form.decls)(n), form.name, form.params)
}

/// A package of `parts`, each a form and its number of wraps: the `use` lines,
/// the preludes (each once, in the order of the forms), and the functions.
pub fn package(parts: &[(&Form, usize)]) -> String {
    let mut seen: Vec<&str> = Vec::new();
    let (mut uses, mut preludes, mut functions) = (String::new(), String::new(), String::new());
    for (form, n) in parts {
        for p in form.prelude {
            if !seen.contains(&p.name) {
                seen.push(p.name);
                if !uses.contains(p.uses) {
                    uses += p.uses;
                }
                preludes += p.text;
            }
        }
        functions += &function(form, *n);
    }
    let uses = if uses.is_empty() { uses } else { uses + "\n" };
    format!("{uses}{preludes}{functions}")
}

/// `form` alone, `n` wraps.
pub fn source(form: &Form, n: usize) -> String {
    package(&[(form, n)])
}

/// The deepest item of `src` in levels (§2.5, `onsa dump --levels`).
pub fn levels_of(src: &str) -> usize {
    let levels = onsa_syntax::parse(onsa_diag::FileId(0), src).levels;
    levels.iter().copied().max().unwrap_or(0) as usize
}

/// The levels of the source of a form: `base + per * n` for `n` wraps.
#[derive(Clone, Copy, Debug)]
pub struct Fit {
    pub base: usize,
    pub per: usize,
    /// The most wraps in [`SOURCE_LIMIT`] levels (a form of two levels a wrap
    /// whose base is odd stops one under).
    pub n: usize,
}

impl Fit {
    pub fn levels(&self, n: usize) -> usize {
        self.base + self.per * n
    }
}

/// The levels of `form` by wraps, from three small sources (linear: the
/// third is checked). Parses, so it runs on the stack of a command
/// (`onsa_diag::stack::run`).
pub fn fit(form: &Form) -> Fit {
    let at = |n| levels_of(&source(form, n));
    let (a, b, c) = (at(4), at(8), at(16));
    let per = (b - a) / 4;
    assert!(per >= 1 && a >= 4 * per && c == a + 12 * per, "{}: {a}, {b} and {c} levels at 4, 8 and 16", form.name);
    let base = a - 4 * per;
    Fit { base, per, n: (SOURCE_LIMIT - base) / per }
}

/// The nodes on the deepest path from a Core node down, as V-22 counts them
/// (`onsa_core::verify::depth`: a block, a statement, an expression and a
/// place are one each).
pub fn core_depth(c: onsa_core::walk::Child<'_>) -> u32 {
    use onsa_core::walk::{Child, Eval, Part, Role, block_children, expr_children, place_children, stmt_children};
    let mut d = 0;
    let mut go = |c| d = d.max(core_depth(c));
    match c {
        Child::Expr(e, ..) => expr_children(e, &mut go),
        Child::Place(p, role) => place_children(p, role, &mut go),
        Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| match p {
            Part::Stmt(s) => {
                let mut ds = 0;
                stmt_children(s, &mut |c| ds = ds.max(core_depth(c)));
                d = d.max(ds + 1);
            }
            Part::Value(v, _) => d = d.max(core_depth(Child::Expr(v, Eval::Always, Role::Read))),
        }),
    }
    d + 1
}

/// The Core depth of the deepest body among the functions of `module` named
/// `name` or `name.<…>` (what a flow lowers to), or `None` with none.
pub fn fn_core_depth(module: &onsa_core::Module, name: &str) -> Option<u32> {
    let own = format!("{name}.");
    module
        .fns
        .iter()
        .filter(|f| f.name == name || f.name.starts_with(&own))
        .filter_map(|f| f.body.as_ref())
        .map(|body| {
            use onsa_core::walk::{Child, Eval, Scope};
            core_depth(Child::Block(body, Scope::Opens, Eval::Always))
        })
        .max()
}
