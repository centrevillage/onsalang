//! The inputs of a part read at the stage of the argument, and the twin that says what it comes to (W10-11 U3t/t; S-1286, §11.3): a seed makes one program with a part `w`, whose input `v` is declared at `sample`, `sample / 2`, `sample / 4` or `block`,
//! called by `fa` with a constant, a value of `init` or one of `block` (a chain of `when~`, `reset_if~`, `.down~(2)`, and a `par~` or a part that calls it between), and `fb`, which calls `w2`, the same body with the input declared at the stage of the argument and `let v = q at <the clock of
//! the declaration>` at its head (§11.3: the input is read so). Every flow that `fb` reaches is declared at the stage it is given (a part that `fb` calls with a value of `block` for an input declared at `block` is not read again), so a stage that the evaluator gives
//! wrongly in `fa` and not in `fb` shows. The tests run `fa` and `fb` over the same calls (0 frames, a call cut in three with a `reset`, the values of `init` and `block` that make the poison `100 / (v - K)` panic): the outputs and where each panics have to be the same.
//! No part with a chain `.up~(M).down~(N)` is made: it gathers the input of its head (§11.9) and a condition inside it by the declared clock (S-1421), so the twin does not have its values (`tests/spec/flow_part/` has them by hand).

use std::collections::BTreeSet;

use super::twin::Rng;

/// The clock an input is declared at: how it is written, how `fb` reads it back, and its tag.
const CLKS: [(&str, &str); 4] =
    [("sample", "c_sample"), ("(sample / 2)", "c_half"), ("(sample / 4)", "c_quarter"), ("block", "c_block")];
/// The arguments: the text, the stage of `fb`'s input (`init`, `block`) and the tag; one of `block` for an input of `block` is E0815.
const ARGS: [(&str, &str, &str); 7] = [
    ("2", "init", "a_const"),
    ("1", "init", "a_const"),
    ("ni", "init", "a_init"),
    ("(ni + 1)", "init", "a_init"),
    ("nb", "block", "a_block"),
    ("(nb + 1)", "block", "a_block"),
    ("(nb * 2)", "block", "a_block"),
];
/// The forms of the body, by the tag: what each does with the input (`V` is the input as a value of `sample`, `K` the number that makes the poison panic, `H` the helper flow of events).
const FORMS: [(&str, &str); 9] = [
    ("f_plain", "X * F32.round_from(V)"),
    ("f_prev", "prev~(X) * F32.round_from(V)"),
    ("f_delay", "F32.round_from(prev~(D) at sample) + X"),
    ("f_loop", "let n = prev~(^n) + F32.round_from(v)\n  (n at sample) + X"),
    ("f_tick", "let t = F32.round_from(sample_tick()) + F32.round_from(v)\n  (t at sample) * X"),
    ("f_cond", "if ((v != 0) at sample) { X * F32.round_from(100 / (V - K)) } else { X }"),
    ("f_poison", "X * F32.round_from(100 / (V - K))"),
    ("f_match", "match~ V {\n    k => X * F32.round_from(100 / (k - K)) + prev~(X),\n  }"),
    ("f_event", "let m = H\n  (F32.round_from(acci~(m)) + F32.round_from(V)) * X"),
];
/// The modifiers of the call, with the condition each reads: a signal, a value of `block`.
const MODS: [(&str, &str); 5] = [
    ("when~(c)", "m_when"),
    ("when~(nb > 1)", "m_when"),
    ("reset_if~(r)", "m_reset"),
    ("reset_if~(nb == 2)", "m_reset"),
    ("when~(!c)", "m_when"),
];

pub struct Plan {
    clk: usize,
    arg: usize,
    form: usize,
    k: u32,
    mods: Vec<usize>,
    down: bool,
    par: bool,
    nest: bool,
}

pub fn plan(rng: &mut Rng) -> Plan {
    let clk = rng.below(4);
    let arg = rng.below(if clk == 3 { 4 } else { 7 });
    Plan {
        clk,
        arg,
        form: rng.below(FORMS.len()),
        k: rng.below(3) as u32,
        mods: (0..rng.below(3)).map(|_| rng.below(MODS.len())).collect(),
        down: rng.chance(15),
        par: rng.chance(20),
        nest: rng.chance(30),
    }
}

/// The body of the part: `h` the helper that gives events from the input (`em`, or `em2` that takes the input at the stage `fb` gives it, `q`: a value read `at` the clock of the declaration is slower than what `em2` declares, E0815). `prev~` of the input ticks with it, so a delay of a tick is of the input itself and one of `sample` of the input read at `sample`.
fn body(p: &Plan, h: &str) -> String {
    let call = if h == "em" { "em~(v)" } else { "em2~(q)" };
    let d = if p.clk == 1 || p.clk == 2 { "v" } else { "v at sample" };
    FORMS[p.form]
        .1
        .replace('X', "(x at sample)")
        .replace('V', "(v at sample)")
        .replace('D', d)
        .replace('K', &p.k.to_string())
        .replace('H', call)
}

/// The call of the part: the flow `w` of `fa` or `w2` of `fb` (or the part `mid` that holds it), its chain and `par~`.
fn call(p: &Plan, name: &str, rot: bool) -> String {
    let mut arg = ARGS[p.arg].0.to_string();
    arg = if p.par { format!("({arg} + j)") } else { arg };
    arg = if rot { format!("({arg} + 1)") } else { arg };
    // A condition of a signal is faster than the rate of `.down~(2)` (E0815, §11.10): only one of `block` is under it.
    let chain: String =
        p.mods.iter().filter(|m| !p.down || MODS[**m].0.contains("nb")).map(|m| format!(".{}", MODS[*m].0)).collect();
    let xa = if p.down { "F32.round_from(nb)" } else { "x" };
    let one = format!("{name}~({xa}, {arg}){chain}");
    let one = if p.down { format!("({one}.down~(2)) at sample") } else { one };
    if p.par { format!("let rr = par~ j in 0 ..< 2 {{ {one} }}\n  rr[0] + rr[1] * 2.0") } else { one }
}

/// The program of a plan: the flows, `fa` and `fb`, and their tests. With `rot` the argument of `fb` is one more (a mutant that the asserts of the twins have to catch).
pub fn program(rng: &mut Rng, p: &Plan, rot: bool) -> String {
    let (clock, stage) = (CLKS[p.clk].0, if ARGS[p.arg].1 == "init" { "init" } else { "block" });
    let sig =
        "(x: F32 at sample, nb: U32 at block, ni: U32 at init, c: Bool at sample, r: Bool at sample) -> F32 at sample";
    let helpers = format!(
        "flow accf(x: F32 at sample) -> F32 at sample {{\n  let n = prev~(^n) + x\n  n\n}}\nflow acci(e: U32 at event) -> U32 at sample {{\n  let n = prev~(^n) + e\n  n\n}}\n\
         flow em(c: U32 at {clock}) -> U32 at event {{\n  Some(c)\n}}\nflow em2(q: U32 at {stage}) -> U32 at event {{\n  let c = q at {clock}\n  Some(c)\n}}\n"
    );
    let xc = if p.down { "block" } else { "sample" };
    let w = format!("flow w(x: F32 at {xc}, v: U32 at {clock}) -> F32 at sample {{\n  {}\n}}\n", body(p, "em"));
    let w2 = format!(
        "flow w2(x: F32 at {xc}, q: U32 at {stage}) -> F32 at sample {{\n  let v = q at {clock}\n  {}\n}}\n",
        body(p, "em2")
    );
    let mid = format!(
        "flow mid(x: F32 at {xc}, u: U32 at {clock}) -> F32 at sample {{\n  w~(x, u)\n}}\nflow mid2(x: F32 at {xc}, uq: U32 at {stage}) -> F32 at sample {{\n  w2~(x, uq)\n}}\n"
    );
    let (ca, cb) = if p.nest { ("mid", "mid2") } else { ("w", "w2") };
    let (a, b) = (call(p, ca, false), call(p, cb, rot));
    format!("{helpers}{w}{w2}{mid}pub flow fa{sig} {{\n  {a}\n}}\npub flow fb{sig} {{\n  {b}\n}}\n{}", tests(rng))
}

/// The tests: for the values of `ni` and `nb` that make the poison panic and not, `fa` and `fb` (tests `a<n>` and `b<n>`) with a call of 0 frames, and with a call cut in three (one of 0 frames) and a `reset`.
fn tests(rng: &mut Rng) -> String {
    let xs =
        |rng: &mut Rng| (0..6).map(|_| rng.pick(&["-1.0", "0.5", "1.0", "2.0", "3.0"])).collect::<Vec<_>>().join(", ");
    let bools = |rng: &mut Rng| (0..6).map(|_| ["true", "false"][rng.below(2)]).collect::<Vec<_>>().join(", ");
    let (x, c, r) = (xs(rng), bools(rng), bools(rng));
    let mut t = String::new();
    for (n, (ni, nb)) in [(0, 0), (1, 2), (2, 1), (3, 3), (0, 2)].into_iter().enumerate() {
        for (kind, cuts) in [("f0", [(0, 0), (0, 0), (0, 0)]), ("f6", [(0, 2), (2, 2), (2, 6)])] {
            for f in ["fa", "fb"] {
                t += &format!(
                    "test \"{}{n}_{kind}\" {{\n  let x: [F32; 6] = [{x}]\n  let c: [Bool; 6] = [{c}]\n  let r: [Bool; 6] = [{r}]\n",
                    &f[1..]
                );
                t += &format!("  var o: [F32; 6] = [-1.0; 6]\n  var s = {f}.init({f}.Config {{ ni: {ni} }}, 8.0)\n");
                for (m, (from, to)) in cuts.iter().enumerate() {
                    t += &if m == 2 && kind == "f6" { format!("  {f}.reset(inout s)\n") } else { String::new() };
                    let b = if m == 1 { nb ^ 1 } else { nb };
                    t += &format!(
                        "  {f}.process(inout s, {f}.Params {{ nb: {b} }}, {f}.In {{ x: x.slice({from}, {to}), c: c.slice({from}, {to}), r: r.slice({from}, {to}) }}, inout o.slice({from}, {to}))\n"
                    );
                }
                t += "}\n";
            }
        }
    }
    t
}

/// The forms of a plan, for the table of what the seeds hold.
pub fn tags(p: &Plan) -> BTreeSet<&'static str> {
    let mut tags = BTreeSet::from([CLKS[p.clk].1, ARGS[p.arg].2, FORMS[p.form].0]);
    tags.extend(p.mods.iter().map(|m| MODS[*m].1));
    tags.extend(p.down.then_some("down"));
    tags.extend(p.par.then_some("par"));
    tags.extend(p.nest.then_some("nest"));
    tags.insert(if ARGS[p.arg].1 == "init" { "s_init" } else { "s_block" });
    tags
}

/// The program of a seed (with `rot`, the mutant of `fb`), and the forms it holds.
pub fn make(seed: u64, rot: bool) -> (String, BTreeSet<&'static str>) {
    let mut rng = Rng::new(seed);
    let p = plan(&mut rng);
    (program(&mut rng, &p, rot), tags(&p))
}
