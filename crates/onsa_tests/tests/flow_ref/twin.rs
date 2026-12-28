//! Shared programs and comparison of the evaluator and interpreter for pairs of flows.

use std::collections::BTreeSet;

use onsa_diag::stack;
use onsa_driver::PackageInput;
use onsa_tests::case::repo_root;
use onsa_tests::flow_ref::interp_host::Wrappers;
use onsa_tests::pending::Pending;

use super::shrink::{LIMITS, MISSING_PANIC, OUT_OF_STAGES, UNEXPECTED_PANIC, class_of, shrink, without_a_line};
use super::{Compared, Tally, compare_one, failures, tally_case};

/// splitmix64, as `sweep.rs` of the CLI tests writes it (a seed means a program).
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x2545_F491_4F6C_DD1D).wrapping_add(0x9E37_79B9_7F4A_7C15))
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    pub fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        *self.pick_in(xs)
    }

    pub fn pick_in<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }
}

pub const HEADER: &str = "pub flow acc(x: F32 at sample) -> F32 at sample {
  let y = x + prev~(^y)
  y
}
pub flow shift(x: F32 at sample, n: U32 at init) -> F32 at sample { x + F32.from(n) }
pub flow scale(x: F32 at sample, k: F32 at param) -> F32 at sample { x * k }
pub flow twice(x: F32 at sample) -> F32 at sample { x * 2.0 }
pub rt fn sum2(a: [F32; 2]) -> F32 { a[0] + a[1] }
";
pub const SIGNATURE: &str = "(x: F32 at sample, k: U32 at param, ki: I32 at param, n: U32 at init)";

const XS: &[&str] = &["-1.0", "-0.5", "0.0", "0.25", "0.5", "1.0", "2.0"];

/// The program of the flows `fa` and `fb` (their bodies and their type; with `elems`, the type is the array of the copies of a
/// `par`, which two flows `ga` and `gb` add up), after `head`, and its tests.
pub fn program(rng: &mut Rng, head: &str, (fa, fb, out): (&str, &str, &str), elems: Option<usize>) -> String {
    let flows = format!(
        "pub flow fa{SIGNATURE} -> {out} at sample {{\n  {fa}\n}}\npub flow fb{SIGNATURE} -> {out} at sample {{\n  {fb}\n}}\n"
    );
    let sum = |f: &str| {
        let terms: Vec<_> = (0..elems.unwrap_or(0)).map(|c| format!("r[{c}] * {}.0", 2 * c + 1)).collect();
        format!(
            "pub flow g{f}{SIGNATURE} -> F32 at sample {{\n  let r = f{f}~(x, k, ki, n)\n  {}\n}}\n",
            terms.join(" + ")
        )
    };
    let adds = if elems.is_some() { sum("a") + &sum("b") } else { String::new() };
    let named = if elems.is_some() { ("ga", "gb") } else { ("fa", "fb") };
    format!("{head}{flows}{adds}{}", tests(rng, elems, named))
}

/// The tests of a program (`channels` is the length of the array of a `par`): `render` of `fa` and `fb` on a grid of the
/// `param` and `init` inputs; and `process` of `flows` (`fa` and `fb`, or for a `par` the flows that add up its array, which
/// the evaluator does not take as a planar buffer) over three parts of the input (a part may be empty, each into a buffer of
/// its own) with the inputs changing, and a `reset` before the last.
pub fn tests(rng: &mut Rng, channels: Option<usize>, flows: (&str, &str)) -> String {
    let xs = |rng: &mut Rng| (0..6).map(|_| rng.pick(XS)).collect::<Vec<_>>().join(", ");
    let (chans, at) = (channels.unwrap_or(1), |c: usize| channels.map_or(String::new(), |_| format!("[{c}]")));
    let mut t = format!("test \"render\" {{\n  let xs: [F32; 6] = [{}]\n", xs(rng));
    for (n, k) in [(0, 0), (0, 2), (1, 1), (1, 3), (2, 0), (2, 1)] {
        let ki = rng.below(5) as i32 - 2;
        for f in ["fa", "fb"] {
            let (config, params) = (format!("{f}.Config {{ n: {n} }}"), format!("{f}.Params {{ k: {k}, ki: {ki} }}"));
            t += &format!("  let {f}{n}{k} = {f}.render({config}, {params}, xs, 8.0)\n");
        }
        for (i, c) in (0..6).flat_map(|i| (0..chans).map(move |c| (i, c))) {
            t += &format!("  assert fa{n}{k}.out{0}[{i}] == fb{n}{k}.out{0}[{i}]\n", at(c));
        }
    }
    t += &format!("}}\ntest \"chunks\" {{\n  let xs: [F32; 6] = [{}]\n", xs(rng));
    for n in [0, 1, 2] {
        let (a, b) = (rng.below(7), rng.below(7));
        let spans = [(0, a.min(b)), (a.min(b), a.max(b)), (a.max(b), 6)];
        let params: Vec<String> = (spans.iter())
            .map(|_| format!("k: {}, ki: {}", rng.pick(&[0, 1, 2, 3, 5]), rng.below(6) as i32 - 2))
            .collect();
        for (f, s, o) in [(flows.0, "sa", "oa"), (flows.1, "sb", "ob")] {
            t += &format!("  var {s}{n} = {f}.init({f}.Config {{ n: {n} }}, 8.0)\n");
            for (m, ((from, to), p)) in spans.iter().zip(&params).enumerate() {
                t += &if m == 2 { format!("  {f}.reset(inout {s}{n})\n") } else { String::new() };
                t += &format!("  var {o}{n}_{m}: [F32; {0}] = [0.0; {0}]\n", to - from);
                t += &format!(
                    "  {f}.process(inout {s}{n}, {f}.Params {{ {p} }}, xs.slice({from}, {to}), inout {o}{n}_{m})\n"
                );
            }
        }
        for (m, (from, to)) in spans.iter().enumerate() {
            (0..to - from).for_each(|i| t += &format!("  assert oa{n}_{m}[{i}] == ob{n}_{m}[{i}]\n"));
        }
    }
    t + "}\n"
}

/// How a seed makes a program (with the mutant of `fb` when `rot`), and the forms that the program holds.
pub type Maker = fn(u64, bool) -> (String, BTreeSet<&'static str>);
/// A family of twins: its name (the failure says how to run it again) and how its seeds make programs.
pub type Family = (&'static str, Maker);

/// What a run of seeds came to, summed.
#[derive(Debug, Default)]
pub struct Stats {
    pub programs: usize,
    pub tests: usize,
    pub evaluated: usize,
    pub asserts: usize,
    pub compared: usize,
    pub compared_asserts: usize,
}

/// A program run on the evaluator and, unless `rot`, through the interpreter: what was counted, and what is wrong with it.
fn one(pending: &Pending, wrappers: &Wrappers, path: &str, src: &str, rot: bool) -> (Tally, Compared, Vec<String>) {
    let input = PackageInput::single_file(path, src);
    let (mut t, mut c) = (Tally::default(), Compared::default());
    tally_case(&mut t, pending, wrappers, (path, path), input.clone());
    let mut why = failures(&t);
    let left = t.waiting + t.unavailable.values().sum::<usize>() + t.skipped.values().sum::<usize>();
    why.extend((left > 0).then(|| format!("{left} tests were not evaluated: {:?} {:?}", t.unavailable, t.skipped)));
    if !rot && why.is_empty() {
        compare_one(&mut c, wrappers, path, input);
        why.append(&mut c.failures);
        why.extend(
            (!c.unprintable.is_empty() || c.panicked > 0)
                .then(|| format!("not printed {:?}, panicked {}", c.unprintable, c.panicked)),
        );
    }
    (t, c, why)
}

/// The seeds run on the evaluator and, unless `rot`, through the interpreter: the numbers, and a message (the family, the seed,
/// the forms the program holds, the kind of failure, the program shrunk, how to run it again) for each seed with anything wrong. What
/// the generator makes has to be read, evaluated and printed: a form that the checker, the evaluator or the printer does not
/// take is the generator's failure, never dropped. Only the first three failures of a part are shrunk.
/// The seeds of a `heavy_` run are cut into parts run side by side ([`in_parts`]), joined in the order of the seeds.
pub fn run(seeds: Vec<u64>, family: Family, rot: bool) -> (Stats, Vec<String>) {
    let (mut s, mut bad) = (Stats::default(), Vec::new());
    for (p, b) in in_parts(seeds, |part| run_part(part, family, rot)) {
        (s.programs, s.tests, s.evaluated, s.asserts) =
            (s.programs + p.programs, s.tests + p.tests, s.evaluated + p.evaluated, s.asserts + p.asserts);
        (s.compared, s.compared_asserts) = (s.compared + p.compared, s.compared_asserts + p.compared_asserts);
        bad.extend(b);
    }
    (s, bad)
}

/// `f` on parts of `seeds` in threads side by side, one part for each 25 seeds up to the cores (the seeds of the gate are one
/// part), the results in the order of the seeds: the `heavy_` runs of hundreds of seeds are the longest of the gate item.
pub fn in_parts<T: Send>(seeds: Vec<u64>, f: impl Fn(Vec<u64>) -> T + Sync) -> Vec<T> {
    let cores = std::thread::available_parallelism().map_or(1, usize::from);
    let size = seeds.len().div_ceil((seeds.len() / 25).clamp(1, cores)).max(1);
    let f = &f;
    std::thread::scope(|sc| {
        let parts: Vec<_> = seeds.chunks(size).map(|c| c.to_vec()).map(|c| sc.spawn(move || f(c))).collect();
        parts.into_iter().map(|h| h.join().unwrap_or_else(|p| std::panic::resume_unwind(p))).collect()
    })
}

fn run_part(seeds: Vec<u64>, (family, make): Family, rot: bool) -> (Stats, Vec<String>) {
    stack::run(move || {
        let (pending, wrappers) =
            (Pending::load(&repo_root()).expect("the list of things pending"), Wrappers::default());
        let (mut s, mut bad) = (Stats::default(), Vec::new());
        for seed in seeds {
            let (src, tags) = make(seed, rot);
            let path = format!("seed_{seed}.onsa");
            let (t, c, why) = one(&pending, &wrappers, &path, &src, rot);
            (s.programs, s.tests, s.evaluated, s.asserts) =
                (s.programs + 1, s.tests + t.tests, s.evaluated + t.evaluated, s.asserts + t.asserts);
            (s.compared, s.compared_asserts) = (s.compared + c.ran, s.compared_asserts + c.asserts);
            if !why.is_empty() {
                let class = class_of(&why[0]);
                let kind = |m: &String| one(&pending, &wrappers, &path, m, rot).2.first().map(|w| class_of(w));
                let small =
                    (!rot && bad.len() < 3).then(|| shrink(src, class, LIMITS, |s: &String| without_a_line(s), kind));
                bad.push(report(family, Some(seed), &tags, class, &why, small.as_ref().map(|(s, n)| (s.as_str(), *n))));
            }
        }
        (s, bad)
    })
}

/// The message of a failing seed (`None` is a form written by hand): its family and forms, the kind of failure and its text,
/// the program (shrunk, after `tries` candidates), and the command that runs the seed again.
pub fn report(
    family: &str,
    seed: Option<u64>,
    tags: &BTreeSet<&str>,
    class: &str,
    why: &[String],
    shown: Option<(&str, usize)>,
) -> String {
    let (head, again) = match seed {
        Some(s) => (
            format!("seed {s}"),
            format!(
                "ONSA_FLOW_GEN={s}..{} cargo test -p onsa_tests --test flow_ref -- --ignored heavy_{family} --nocapture",
                s + 1
            ),
        ),
        None => ("a form written by hand".to_string(), "cargo test -p onsa_tests --test flow_ref".to_string()),
    };
    // What the plan finds wrong is not what `onsa test` shows of the program: a scene that panics is a test that failed.
    let plan = [UNEXPECTED_PANIC, MISSING_PANIC, OUT_OF_STAGES].contains(&class).then_some(
        "(a failure by the plan does not come again in `onsa test`: it shows a test that panicked as failed, not what the plan says of it)\n",
    );
    let program = shown.map_or("(shown for the first three failures only)".to_string(), |(src, tries)| {
        format!("{}the program, shrunk in {tries} tries:\n{src}", plan.unwrap_or_default())
    });
    format!(
        "{head} ({family}), forms {tags:?}, failure `{class}`: {}\n{program}\nrun it again: {again}",
        why.join("\n")
    )
}
