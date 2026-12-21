//! The stores and the reads of the hoisted fields (§11.3, W7-05 U1): the
//! function of a stage writes the fields of its stage, a field at `param`
//! reads one at `init`, and the later stages read the fields.

/// §11.3–4: the stage of the value, including through `at`. The constant
/// pair is computed by an initializer and neither event nor sample is kept.
#[test]
fn vdelay_splits_at_the_stage_of_its_distance() {
    let m = crate::tests::core(
        "pub flow f(x: F32 at sample, d: F32 at init, b: F32 at param, e: F32 at event) -> F32 at sample {
  let a = vdelay~(x, d at sample, 8)
  let c = vdelay~(x, b * sample_rate(), 8)
  let m = vdelay~(x, e, 8)
  let n = vdelay~(x, x, 8)
  let t = vdelay~(x, 1.25, 8)
  a + c + m + n + t
}",
    );
    for (stage, expected) in
        [("init", &["a"][..]), ("__ctl", &["c"][..]), ("__tick", &["m", "n"][..]), ("reset", &[][..])]
    {
        let body = crate::dump::dump_item(&m, &format!("t.f.{stage}"));
        assert_eq!(body.matches(".dc: F32").count(), expected.len(), "{body}");
        for name in expected {
            at(&body, &format!("let {name}.dc: F32"));
        }
    }
    // Lowering precedes constant evaluation. The tuple is made by a clock initializer.
    at(&crate::dump::dump(&m), "const t.f.__vd4: (U32, F32) = t.f.__vd4.__init()");
    at(&crate::dump::dump_item(&m, "t.f.__vd4.__init"), "let t.dc: F32");
}

/// The function `t.f.<phase>` of `src`, as in the dump of the Core.
fn phase(src: &str, phase: &str) -> String {
    crate::dump::dump_item(&crate::tests::core(src), &format!("t.f.{phase}"))
}

/// The place of `what` in `text`, which holds it once.
fn at(text: &str, what: &str) -> usize {
    assert_eq!(text.matches(what).count(), 1, "`{what}` once in:\n{text}");
    text.find(what).unwrap_or_default()
}

/// `init` writes the field of `make(a)`, `ctl` the fields at `param` at the
/// places of their `let`s and those of the output last (S-1159), the one of
/// `make(a) * level` reading the one of `make(a)`; `tick` reads the fields
/// and calls no function that is not `rt` (R-17).
#[test]
fn each_stage_writes_its_fields_and_the_later_ones_read_them() {
    let src = "pub fn make(v: F32) -> F32 { v * 2.0 }
pub flow f(x: F32 at sample, a: F32 at init, level: F32 at param) -> F32 at sample {
  let h = x * (level + 1.0)
  let k = level * 3.0
  h + x * (make(a) * level) + k * x
}";
    let d = crate::dump::dump(&crate::tests::core(src));
    assert!(
        d.contains(
            "{ k: F32, h._hoist_0: F32, _out._hoist_0: F32, _out._hoist_1: F32, _poisoned: Bool, _initialized: Bool }"
        ),
        "{d}"
    );
    let init = phase(src, "init");
    assert!(init.contains("s.3 = t.make(cfg.0)\n"), "{init}");
    let ctl = phase(src, "__ctl");
    let (h, k, out) = (at(&ctl, "s.1 = (p.0 + 1.0:F32)\n"), at(&ctl, "s.0 = k\n"), at(&ctl, "s.2 = (s.3 * p.0)\n"));
    assert!(h < k && k < out, "{ctl}");
    let tick = phase(src, "__tick");
    assert!(tick.contains("let h: F32 = (x * s.1)\n"), "{tick}");
    assert!(tick.contains("((h + (x * s.2)) + (s.0 * x))"), "{tick}");
    assert!(!tick.contains("make") && !tick.contains("s.3"), "{tick}");
}

/// The argument of a delay is hoisted in its `let`, and the store of the
/// delay reads its field; the argument of an instance at `param` is read at
/// `param`, and is not hoisted.
#[test]
fn the_store_of_a_delay_reads_the_field_of_its_argument() {
    let src = "pub flow lp(x: F32 at sample, g: F32 at param) -> F32 at sample { x * g }
pub flow f(x: F32 at sample, level: F32 at param) -> F32 at sample {
  let k = prev~((level * 2.0) at sample)
  k + lp~(x, level + 1.0) * x
}";
    let ctl = phase(src, "__ctl");
    assert!(ctl.contains("s.2 = (p.0 * 2.0:F32)\n"), "{ctl}");
    assert!(ctl.contains("t.lp.Params { g: (p.0 + 1.0:F32) }"), "{ctl}");
    let tick = phase(src, "__tick");
    assert!(tick.contains("s.0 = s.2\n"), "{tick}");
    assert!(!tick.contains("2.0:F32"), "{tick}");
}

/// S-1157: `ctl` writes a guarded field under its condition read at `param`
/// (its field, written first): an `if`, the left of `&&` and of `||` (its
/// negation), and the arm of a `match` that binds what it reads (the C
/// judges each binding, R-523: no read for nothing); a checked
/// constant (S-888 (c′)) is read there for its panic. `tick` reads.
#[test]
fn a_guarded_field_is_written_under_its_condition() {
    let src =
        "pub flow f(x: F32 at sample, n: I32 at param, o: Option[F32] at param, k: F32 at param) -> F32 at sample {
  let p = if n != 0 { x * F32.from(100 / n) } else { x }
  let q = n > 2 && x > F32.from(10 / n)
  let r = n < 2 || x > F32.from(20 / n)
  let m = match o { Some(v) => v * k + x, None => x }
  let t = if n == 0 { panic(\"bad n\") } else { x }
  p + m + t + (if q || r { 1.0 } else { 0.0 })
}";
    let ctl = phase(src, "__ctl");
    let want = [
        "  s.1 = (p@11.0 != 0:I32)\n  if s.1 {\n    s.2 = round.I32.F32((100:I32 / p@11.0))\n  }\n",
        "  s.3 = (p@11.0 > 2:I32)\n  if s.3 {\n    s.4 = round.I32.F32((10:I32 / p@11.0))\n  }\n",
        "  s.5 = (p@11.0 < 2:I32)\n  if (!s.5) {\n    s.6 = round.I32.F32((20:I32 / p@11.0))\n  }\n",
        "  switch p@11.1 {\n    Some => {\n      let v: F32 = payload(p@11.1, Some, 0)\n      s.7 = (v * p@11.2)\n    }\n",
        "  s.8 = (p@11.0 == 0:I32)\n  if s.8 {\n    const t.f.__k0\n  }\n",
    ];
    assert!(phase(src, "__k0.__init").contains("panic(\"bad n\")"));
    for w in want {
        assert!(ctl.contains(w), "{w}\nin\n{ctl}");
    }
    let tick = phase(src, "__tick");
    assert!(tick.contains("(x * s.2)") && tick.contains("(s.7 + x)"), "{tick}");
    assert!(!tick.contains("100:I32"), "{tick}");
}

/// S-1140: a field of the body of a `par~` is of each replica: the stage
/// writes it in a loop over the replicas, of the nested one too, one at
/// `param` reading one at `init` of its replica, and `tick` reads it of the
/// replica it lowers. A replica with hoisted fields only gets no loop to
/// set, reset or run its nodes.
#[test]
fn the_fields_of_the_body_of_a_par_are_written_and_read_in_each_replica() {
    let src = "pub fn make(v: F32) -> F32 { v * 2.0 }
pub rt fn pair(xs: [F32; 2]) -> F32 { xs[0] + xs[1] }
pub flow f(x: F32 at sample, level: F32 at param) -> F32 at sample {
  let a = par i in 0 ..< 2 { pair(par j in 0 ..< 2 { x * make(F32.from(i + j)) }) }
  let b = par i in 0 ..< 2 { x * (level * F32.from(i)) }
  a[0] + b[1]
}";
    let d = crate::dump::dump(&crate::tests::core(src));
    // S-1175: a `par~` whose body holds no node is named as one with no name.
    assert!(d.contains("type t.f.a.par_0.par_0.__State = struct { _hoist_0: F32 }"), "{d}");
    assert!(d.contains("type t.f.a.par_0.__State = struct { par_0: [t.f.a.par_0.par_0.__State; 2] }"), "{d}");
    assert!(d.contains("type t.f.b.par_0.__State = struct { _hoist_0: F32, _hoist_1: F32 }"), "{d}");
    let init = phase(src, "init");
    // The argument of `make` with the check of `i + j` is taken before the
    // call (the normal form, R2).
    let nested = "for i@4 in 0:U32..2:U32 {\n    for j in 0:U32..2:U32 {\n      let __t: F32 = round.U32.F32((i@4 + j))\n      s.0[known i@4].0[known j].0 = t.make(__t)\n";
    assert!(init.contains(nested), "{init}");
    assert!(init.contains("for i@6 in 0:U32..2:U32 {\n    s.1[known i@6].1 = round.U32.F32(i@6)\n"), "{init}");
    assert_eq!(init.matches("for ").count(), 3, "{init}");
    let ctl = phase(src, "__ctl");
    assert!(ctl.contains("for i@6 in 0:U32..2:U32 {\n    s.1[known i@6].0 = (p.0 * s.1[known i@6].1)\n"), "{ctl}");
    assert_eq!(ctl.matches("for ").count(), 1, "{ctl}");
    let tick = phase(src, "__tick");
    // The values of the `par`s are `Build`s, each of a variable of its own (`Replicas::build`).
    let (a, b) = ("(x * s.0[known __i@8].0[known __j].0)", "(x * s.1[known __i@12].0)");
    assert!(tick.contains(a) && tick.contains(b), "{tick}");
    assert!(!tick.contains("make") && !tick.contains("round"), "{tick}");
    assert!(!phase(src, "reset").contains("for "), "the replicas have no node");
}

/// §11.3, S-1094 (1): `ctl` writes the field of a guard of `match~` while
/// the arms before it are not taken and its pattern matches, and the field
/// of an arm body under no condition (every arm body is evaluated, R-14).
#[test]
fn the_field_of_a_guard_of_match_tilde_is_guarded_and_that_of_a_body_is_not() {
    let src = "pub flow acc(x: F32 at sample) -> F32 at sample { x + prev~(x) }
pub flow f(x: F32 at sample, o: Option[I32] at param, n: I32 at param) -> F32 at sample {
  match~ o {
    Some(_) if n > 7 => acc~(x),
    Some(v) if v > 100 / n => acc~(x),
    Some(_) => acc~(x) * F32.from(200 / n),
    None => x,
  }
}";
    let ctl = phase(src, "__ctl");
    let open = "if ((__arm == 4:U32) && (tag(p.0) == 1:U8)) {\n";
    let first = at(&ctl, &format!("{open}    s.4 = (p.1 > 7:I32)\n"));
    let second = at(&ctl, &format!("{open}    let v: I32 = payload(p.0, Some, 0)\n    s.5 = (v > (100:I32 / p.1))\n"));
    let body = at(&ctl, "\n  s.6 = round.I32.F32((200:I32 / p.1))\n");
    assert!(first < second && second < body, "{ctl}");
}

/// W7-16 U6a2: a field in an argument a chain of `.down~` gathers, which
/// the function of the ring lowers and reads, is written by the function
/// of its stage before the call: in a field of that stage (the call lifted
/// with `at`) or of a slower one, in a `let` of that stage or a slower
/// one, and in a `par~` (its replica's). The ring is written of the field
/// the slower function writes; the lowering checks that every field read
/// is written ([`super::HoistUses`]).
#[test]
fn a_field_in_an_argument_a_chain_gathers_is_written_at_its_stage() {
    let head = "flow cnt(i0: U32 at param) -> U32 at sample {
  let n = (i0 + prev~(^n)) % 997
  n
}
flow g2(a: U32 at (sample * 2)) -> U32 at sample { a[0] * 10 + a[1] }
flow g4(a: U32 at (sample * 4)) -> U32 at sample { a[0] + a[1] + a[2] + a[3] }
";
    let bodies = [
        "g2~((h + 1) at sample).down~(2) at sample",
        "g4~((h + 1) at sample).down~(4) at sample",
        "let r = g2~((h + 1) at sample).down~(2)\n  r at sample",
        "let r = g4~((h + 1) at sample).down~(4)\n  r at sample",
        "let ys = par~ i in 0 ..< 2 { g2~((h + 1) at sample).down~(2) at sample }\n  ys[0] + ys[1]",
    ];
    for body in bodies {
        let src =
            format!("{head}pub flow f(p: U32 at param) -> U32 at sample {{\n  let h = cnt~(p).down~(2)\n  {body}\n}}");
        let m = crate::tests::core(&src);
        let tick = crate::dump::dump_item(&m, "t.f.__tick");
        let ring = tick.lines().find(|l| l.contains(")] = ")).unwrap_or_default();
        // Of a replica, in `tick` its value is a `Build` of the variable `__i` (`Replicas::build`).
        let read = ring.rsplit(" = ").next().unwrap_or_default().replace("[known __i]", "[known i]");
        assert!(read.starts_with("s."), "{body}: no ring written of a field in:\n{tick}");
        let slow = crate::dump::dump_item(&m, "t.f.__tick_2");
        let write = at(&slow, &format!("{read} = (h + 1:U32)\n"));
        let call = slow.find("t.g2.__tick(").or(slow.find("t.g4.__tick(")).unwrap_or(usize::MAX);
        assert!(write < call, "{body}: the field written after the call:\n{slow}");
    }
}

/// S-1197: a field read of a name of a tick is written at each tick, before
/// the conditions on its path and once, in a loop over the replicas of the
/// `par` that holds it; what is computed beside it, under them.
#[test]
fn a_field_read_of_a_name_is_written_under_no_condition() {
    let src = "pub struct D: Default { vel: F32, on: Bool }
flow lp(x: F32 at sample) -> F32 at sample { x + prev~(x) }
pub flow f(x: F32 at sample, g: Bool at sample, i: I32 at init) -> F32 at sample {
  let k = prev~(^k at (sample / 4)) + 1.0
  let s = D { vel: k, on: k > 1.0 }
  let a = if i > 0 { (if g { s.vel at sample } else { x }) + ((s.vel * 3.0) at sample) } else { x }
  let b = if g { par j in 0 ..< 3 { (s.vel at sample) * x } } else { par j in 0 ..< 3 { x } }
  let c = if~ g { lp~(x) } else if x > 0.0 && (s.on at sample) { lp~(x) } else { x }
  let d = match~ g { true if (s.on at sample) => lp~(x), _ => x }
  a + b[0] + c + d
}";
    let slow = phase(src, "__tick_4");
    let free = "  s@11.7 = s@4.0\n";
    let held = "  if s@11.6 {\n    s@11.8 = (s@4.0 * 3.0:F32)\n  }\n";
    let each = "  for j@9 in 0:U32..3:U32 {\n    s@11.2[known j@9].0 = s@4.0\n  }\n";
    at(&slow, &format!("{free}{held}{each}  s@11.9 = s@4.1\n  s@11.10 = s@4.1\n  s@11.1 = k\n"));
    assert_eq!(slow.matches("if ").count(), 1, "{slow}");
}

/// S-1197: the field read of a name in a guard of a `match~`, beside a part
/// computed there, is written once, before the guarded one.
#[test]
fn a_field_read_beside_a_guarded_part_of_a_guard_is_written_once() {
    let src = "pub struct D: Default { vel: F32, q: F32 }
flow lp(x: F32 at sample) -> F32 at sample { x + prev~(x) }
pub flow f(x: F32 at sample) -> F32 at sample {
  let k = prev~(^k at (sample / 4)) + 1.0
  let s = D { vel: k + 10.0, q: k }
  let r = sample_rate()
  match~ r > 2.0 { true if ((s.q * 2.0) at sample) > 3.0 && (s.vel at sample) > 12.0 => lp~(x), _ => lp~(x + 1.0) }
}";
    let slow = phase(src, "__tick_4");
    assert_eq!((slow.matches(" = s@2.0\n").count(), slow.matches("* 2.0:F32)\n").count()), (1, 1), "{slow}");
}

/// R-595: a hoisted part that reads a later `let` (`^y`, `FlowInfo::late`)
/// in the first argument of the innermost of nested delays is written once
/// at the end of its stage, not once of each delay around it: in `init` of a
/// `let` at `init` (`k`, the `at sample` on the `let` or on the part), in
/// `__ctl` of one at `param`; so are the late `init` of a delay and the `d` of
/// a `vdelay~` there. In an arm of `match~`, the binding it reads is chosen
/// there, before it.
#[test]
fn a_late_part_in_nested_delays_is_written_once() {
    let flow = |t: &str, q: &str, y: &str| {
        format!(
            "pub flow f(x: {t} at sample, k: {t} at init, bl: {t} at param) -> {t} at sample {{
  let q = {q}
  let y: {t} = {y}
  q
}}"
        )
    };
    for depth in 2..=4 {
        let (open, close) = ("prev~(".repeat(depth - 1), ")".repeat(depth - 1));
        let mut srcs = [("k at sample", "100 / ^y"), ("k", "(100 / ^y) at sample"), ("bl at sample", "100 / ^y")]
            .map(|(y, part)| flow("U32", &format!("prev~(x + {open}{part}{close})"), y))
            .to_vec();
        srcs.push(flow("U32", &format!("prev~(x + {open}prev~(x, 100 / ^y){close})"), "k"));
        srcs.push(flow("F32", &format!("prev~(x + {open}vdelay~(x, (100.0 / ^y) at sample, 8){close})"), "bl"));
        let arm =
            flow("U32", &format!("prev~(x + (match~ bl {{ v => {open}100 / (v + ^y){close} }}))"), "bl at sample");
        srcs.push(arm.clone());
        for src in &srcs {
            let m = crate::tests::core(src);
            let mut parts = 0;
            for f in ["init", "__ctl", "__tick"] {
                let text = crate::dump::dump_item(&m, &format!("t.f.{f}"));
                assert!(!text.is_empty(), "no `{f}` of:\n{src}");
                let lines: Vec<&str> = text.lines().map(str::trim).collect();
                for l in lines.iter().filter(|l| l.starts_with("s.") && l.contains(" = ")) {
                    assert_eq!(lines.iter().filter(|k| *k == l).count(), 1, "`{l}` twice in `{f}` of:\n{src}\n{text}");
                }
                parts += lines.iter().filter(|l| l.contains("(100")).count();
                if *src == arm && f == "__ctl" {
                    let (bind, part) = (at(&text, "__bind.v = v\n"), at(&text, "(__bind.v + y)"));
                    assert!(bind < part, "{text}");
                }
            }
            assert_eq!(parts, 1, "{src}");
        }
    }
}

/// A line of the dump with the numbers of its temporaries (`__t@8`) taken out: the two writes of one place of a
/// part computed twice differ only by them.
fn numbered_alike(line: &str) -> String {
    let mut out = String::new();
    let mut digits = false;
    for c in line.chars() {
        let skip = c.is_ascii_digit() && (digits || out.ends_with('@'));
        digits = skip;
        if !skip {
            out.push(c);
        }
    }
    out
}

/// R-595, S-1326 (the same, in more forms): a late part in nested delays is
/// written once in a `par~` (inside a `par~`, and beside a `match~`), in the
/// arms of a `match~` of two arms, in an `if~`, in a delay with `.when~` or
/// `.reset_if~`, at a slower clock (`at (sample / 4)`) and at the clock of an event
/// (`^d` of `gen_ev~`): no line
/// `s.N = …` stands twice in a function of one of the stages.
#[test]
fn a_late_part_is_written_once_in_a_par_a_branch_a_modifier_and_a_slow_clock() {
    let flow = |lets: &str, y: &str, out: &str| {
        format!(
            "pub flow f(x: U32 at sample, j: U32 at init, bl: U32 at param) -> U32 at sample {{
{lets}  let {y}
  {out}
}}"
        )
    };
    let q = |q: &str| flow(&format!("  let q = {q}\n"), "y: U32 = bl at sample", "q + (y - y)");
    let par = "par~ i in 0 ..< 2";
    let srcs = vec![
        q(&format!("prev~(x + ({par} {{ prev~(x + (100 / (i + ^y + 1))) }})[1])")),
        q(&format!("prev~(x + ({par} {{ prev~(prev~(100 / (i + ^y + 1))) }})[1])")),
        q(&format!(
            "prev~(x + ({par} {{ prev~(x + (par~ k in 0 ..< 2 {{ prev~(prev~(100 / (i + k + ^y + 1))) }})[1]) }})[1])"
        )),
        flow(
            &format!("  let ps = {par} {{ prev~(x + (match~ bl {{ v => prev~(prev~(100 / (v + i + ^y))) }})) }}\n"),
            "y: U32 = bl at sample",
            "ps[0] + ps[1] + (y - y)",
        ),
        q("prev~(x + (match~ bl { v if v > 3 => prev~(100 / (v + ^y + 1)), _ => prev~(2 + ^y) }))"),
        q("prev~(x + (if~ prev~(prev~(100 / (^y + 1))) > 3 { prev~(100 / (^y + 2)) } else { 7 }))"),
        q("prev~(x + prev~(prev~(100 / (^y + 1)), 3).when~(x > 1))"),
        q("prev~(x + prev~(prev~(100 / (^y + 1)), 3).reset_if~(x == 3))"),
        flow(
            "  let q = prev~(x + (prev~(prev~(100 / (^y4 + 1))) at sample))\n",
            "y4: U32 = bl at (sample / 4)",
            "q + ((y4 at sample) - (y4 at sample))",
        ),
        "flow gen_ev(x: U32 at sample) -> U32 at event { if x % 3 != 0 { Some(x) } else { None } }
pub flow f(x: U32 at sample, j: U32 at init, bl: U32 at param) -> U32 at sample {
  let p = prev~(x + (prev~(prev~(100 / (^d + 1))) at sample))
  let d = gen_ev~(x)
  p
}"
        .to_string(),
    ];
    for src in &srcs {
        let m = crate::tests::core(src);
        let mut written = 0;
        for f in ["init", "__ctl", "__tick", "__tick_4"] {
            let text = crate::dump::dump_item(&m, &format!("t.f.{f}"));
            let lines: Vec<String> = text.lines().map(|l| numbered_alike(l.trim())).collect();
            for l in lines.iter().filter(|l| l.starts_with("s.") && l.contains(" = ")) {
                written += 1;
                assert_eq!(lines.iter().filter(|k| *k == l).count(), 1, "`{l}` twice in `{f}` of:\n{src}\n{text}");
            }
        }
        assert!(written > 0, "nothing is written in:\n{src}");
    }
}
