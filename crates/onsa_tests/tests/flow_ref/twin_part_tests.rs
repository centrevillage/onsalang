//! The stage of a part (§11.3, S-1286). Compare the twins on the evaluator, then replay its calls in the interpreter and C.

use std::collections::BTreeSet;

use onsa_driver::PackageInput;
use onsa_tests::Mode;
use onsa_tests::case::{self, repo_root};
use onsa_tests::flow_ref::flow::PanicAt;
use onsa_tests::flow_ref::interp_host::Wrappers;
use onsa_tests::flow_ref::walk::{Event, Expect, Panic, TestRun, Verdict, run_case, run_case_with};

use super::twin_part::make;
use super::twin_tests::heavy_seeds;

/// The directory of the hand-written cases of the stage of a part.
const CASES: &str = "tests/spec/flow_part/";

/// The cases of `CASES` that are tests: their paths and inputs.
fn cases() -> Vec<(String, PackageInput)> {
    let (cases, errors) = case::collect(&repo_root());
    assert!(errors.is_empty(), "{errors:?}");
    let setup = |c: &case::Case| c.setup.as_ref().unwrap_or_else(|e| panic!("{}: {e}", c.path)).clone();
    let list = onsa_tests::pending::Pending::load(&repo_root()).unwrap();
    let mine = cases.into_iter().filter(|c| c.path.starts_with(CASES)).filter_map(|c| case::unlisted(&list, c));
    let mine = mine.map(|c| (c.path.clone(), setup(&c)));
    mine.filter(|(_, s)| s.test.mode == Mode::Test).map(|(p, s)| (p, s.input)).collect()
}

/// What each test of each case came to on the evaluator that reads the inputs at the stage of the argument: every one has to be evaluated, with its asserts and marks holding, and the interpreter gives the same values and panics at the same stage and place.
#[test]
fn the_hand_cases_of_the_stage_of_a_part_hold_on_the_evaluator_that_reads_it() {
    let (tests, bad) = onsa_diag::stack::run(|| {
        let (wrappers, mut bad, mut tests) = (Wrappers::default(), Vec::new(), 0);
        for (path, input) in cases() {
            match run_case(input.clone(), &wrappers) {
                Err(e) => bad.push(format!("{path}: not read: {e}")),
                Ok(run) => {
                    tests += run.tests.len();
                    bad.extend(super::compare::compare_case(&path, input, &run).failures);
                    for r in run.tests {
                        match r.verdict {
                            Verdict::Ok => {}
                            v => bad.push(format!("{path}: \"{}\": {v:?}", r.name)),
                        }
                    }
                }
            }
        }
        (tests, bad)
    });
    assert!(tests > 0, "no test was run");
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// What a test did, with the name of its flow left out: where it panicked, and each call with what it was given and gave.
fn signature(t: &TestRun) -> String {
    let calls: Vec<String> = (t.events.iter())
        .map(|e| match e {
            Event::Init { state, config, .. } => format!("init {state} {config:?}"),
            Event::Process { state, run } => {
                format!("process {state} {:?} {:?} {:?}", run.params, run.inputs, run.outs)
            }
            Event::Reset { state } => format!("reset {state}"),
            Event::Render { run, .. } => format!("render {:?} {:?}", run.params, run.outs),
        })
        .collect();
    format!("{:?} | {}", t.panic, calls.join("; "))
}

/// Replay exactly the calls of the twins, including zero frames and resets. Poison reports a panic by the status of that call.
fn replay_c(seed: u64, src: &str, tests: &[TestRun]) {
    use onsa_driver::{Loaded, ManifestForm, ManifestSource, analyze_loaded, build_analyzed};
    use onsa_tests::flow_ref::value::Value;
    use onsa_tests::{c, capi};

    let src = src
        .replace("pub flow", "@export\npub flow")
        .replace("nb: U32 at param", "@param(min: 0, max: 3, default: 0) nb: U32 at param");
    let mut input = PackageInput::single_file("m.onsa", src);
    input.manifest = Some(ManifestSource {
        path: "onsa.toml".into(), form: ManifestForm::File,
        text: "[package]\nname = \"m\"\nedition = \"2026\"\n[export]\nprefix = \"t_\"\n[targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\npanic = \"poison\"\n".into(),
    });
    let mut loaded = Loaded::from_input(input).unwrap();
    let a = analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "seed {seed}: {:?}", a.diagnostics);
    let out = build_analyzed(&loaded, &a, "host").unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
    let mut d = c::driver_preamble(&[&out.unit.flows[0].header]);
    d += "void part_panic(const char *m, const char *f, uint32_t l) { (void)m; (void)f; (void)l; }\n";
    d += "int main(void) { if (!onsa_driver_signals()) return 2;\n";
    let (mut data, mut expected) = (Vec::new(), Vec::new());
    for t in tests {
        let Event::Init { written: Some(f), config, sample_rate, .. } = &t.events[0] else { panic!("expected init") };
        let api = out.unit.flows.iter().find(|a| a.flow == format!("m.{f}")).unwrap();
        let Value::Int(_, ni, _) = config[0].1 else { panic!("expected ni") };
        d += "{\n";
        d += &capi::storage(api, "mem", "bulk");
        let ty = capi::state_type(api);
        d += &format!("{ty} *s = ({ty}*)mem;\n");
        let init = capi::init(&mut d, api, "s", "bulk", &|_| ni.to_string(), &sample_rate.to_string());
        let fail = format!("{{ fprintf(stderr, \"{} line %d\\n\", __LINE__); return 1; }}", t.name);
        d += &format!("if ({init} != {}) {fail}\n", u8::from(t.panic.is_some() && t.events.len() == 1));
        for ev in &t.events[1..] {
            if let Event::Reset { .. } = ev {
                d += &capi::reset(api, "s");
                continue;
            }
            let Event::Process { run, .. } = ev else { panic!("expected process") };
            let Value::Int(_, nb, _) = run.params[0].1 else { panic!("expected nb") };
            let n = run.inputs[0].1.len();
            let params = capi::params_type(api).unwrap();
            d += &format!("{{ {params} p = {{ {nb} }}; float out[{}] = {{0}};\n", n.max(1));
            for (name, values) in &run.inputs {
                let ty = &api.process_args.iter().find(|a| a.name == *name).unwrap().c_type;
                d += &format!("{ty} {name}[{}]; onsa_driver_need({name}, {n} * sizeof({ty}));\n", n.max(1));
                for v in values {
                    match v {
                        Value::F32(x) => data.extend(x.to_ne_bytes()),
                        Value::Bool(x) => data.push(u8::from(*x)),
                        _ => panic!("unexpected input"),
                    }
                }
            }
            let call = capi::process(api, "s", "&p", None, &|x| Some(x.name.clone()), &n.to_string());
            d += &format!("if ({call} != {}) {fail}\n", u8::from(run.outs.is_none()));
            if let Some(ys) = &run.outs {
                assert_eq!(ys.len(), n);
                d += &format!("onsa_driver_write(out, {n} * sizeof(float));\n");
                for y in ys {
                    let Value::F32(y) = y else { panic!("expected F32") };
                    expected.extend(y.to_ne_bytes());
                }
            }
            d += "}\n";
        }
        d += "}\n";
    }
    d += "return 0; }\n";
    let c::Check::Unit(cc) = c::item("c-clang").unwrap().check else { unreachable!() };
    let dir = c::scratch_dir("onsa_test", "part");
    let exe = c::compile_driver(&cc, &out, &dir, "part.c", &d, "part_panic", &[], None).unwrap();
    let got = c::run_program(&exe, &[], cc.runner, data, std::time::Duration::from_secs(10)).unwrap();
    c::keep_or_remove(&dir, "twins");
    assert_eq!(got.status.and_then(|s| s.code()), Some(0), "seed {seed}: {}", got.stderr);
    assert_eq!(got.stdout, expected, "seed {seed}");
}

/// What the seeds of a run came to: the pairs of tests, those that panic and where, and the forms the programs hold.
#[derive(Debug, Default)]
struct Pairs {
    pairs: usize,
    differ: usize,
    panics: BTreeSet<&'static str>,
    quiet: usize,
    tags: BTreeSet<String>,
    bad: Vec<String>,
}

/// The programs of `seeds` (with `rot`, the mutant of `fb`) on the evaluator that reads the stages of the arguments: every test has to be evaluated, and the tests `a<n>` and `b<n>` give the same.
fn run_seeds(seeds: &[u64], rot: bool) -> Pairs {
    assert!(!seeds.is_empty(), "no seed was run");
    let seeds = seeds.to_vec();
    onsa_diag::stack::run(move || {
        let (wrappers, mut out) = (Wrappers::default(), Pairs::default());
        for seed in seeds {
            let (src, tags) = make(seed, rot);
            out.tags.extend(tags.iter().map(|t| t.to_string()));
            let input = PackageInput::single_file(format!("seed_{seed}.onsa"), &src);
            let run = match run_case_with(input.clone(), &wrappers, Expect::Evaluator) {
                Ok(run) => run,
                Err(e) => {
                    out.bad.push(format!("seed {seed} {tags:?}: not read: {e}\n{src}"));
                    continue;
                }
            };
            if let Some(t) = run.tests.iter().find(|t| t.verdict != Verdict::Ok) {
                out.bad.push(format!("seed {seed} {tags:?}: \"{}\": {:?}\n{src}", t.name, t.verdict));
                continue;
            }
            if !rot {
                let cmp = super::compare::compare_case(&format!("seed {seed}"), input, &run);
                assert!(cmp.ran == 20 && cmp.failures.is_empty() && cmp.unprintable.is_empty(), "seed {seed}: {cmp:?}");
                replay_c(seed, &src, &run.tests);
            }
            for a in run.tests.iter().filter(|t| t.name.starts_with('a')) {
                let b = run.tests.iter().find(|b| b.name[1..] == a.name[1..] && b.name.starts_with('b'));
                let Some(b) = b else { continue };
                out.pairs += 1;
                let stage = match a.panic {
                    Some(Panic::Call(PanicAt::Init)) => Some("init"),
                    Some(Panic::Call(PanicAt::Param)) => Some("param"),
                    Some(Panic::Call(PanicAt::Sample(_))) => Some("sample"),
                    _ => None,
                };
                out.quiet += usize::from(a.panic.is_none());
                if let Some(stage) = stage {
                    out.panics.insert(stage);
                    // The forms that a panic of each stage is seen in.
                    out.tags.extend(
                        ["nest", "par", "down", "m_when", "m_reset"]
                            .iter()
                            .filter(|t| tags.contains(*t))
                            .map(|t| format!("{t}&{stage}")),
                    );
                }
                if signature(a) != signature(b) {
                    out.differ += 1;
                    out.bad.push(format!(
                        "seed {seed} {tags:?}: \"{}\" differs from its twin:\n  {}\n  {}\n{src}",
                        a.name,
                        signature(a),
                        signature(b)
                    ));
                }
            }
        }
        out
    })
}

/// The seeds of the gate: chosen again when a change of the generator moves what they make and `COVER` breaks.
const GATE: [u64; 15] = [12, 17, 128, 6, 13, 4, 50, 3, 8, 10, 23, 36, 42, 61, 72];
/// The forms the seeds of the gate hold: every clock of the input and both stages of the argument (a constant, a value of `init`, one of `param`), every form of the body, both kinds of modifier, a call under `.down~(2)`, in a `par` and
/// through a flow between, and a panic of each stage in the call that has each of them.
const COVER: &str = "c_sample c_half c_quarter c_block a_const a_init a_block s_init s_block f_plain f_prev f_delay f_loop f_tick f_cond f_poison f_match f_event \
    m_when m_reset down par nest nest&init nest&param nest&sample par&init par&param par&sample down&init down&param down&sample m_when&init m_when&param m_when&sample m_reset&param";

#[test]
fn the_twins_of_the_gate_seeds_agree_on_the_evaluator_interpreter_and_c() {
    let p = run_seeds(&GATE, false);
    assert!(p.bad.is_empty(), "{}", p.bad.join("\n\n"));
    assert_eq!((p.pairs, p.differ), (GATE.len() * 10, 0), "{p:?}");
    assert!(
        p.quiet > 0 && p.panics == BTreeSet::from(["init", "param", "sample"]),
        "a pair that panics in each stage and one that does not: {p:?}"
    );

    let missing: Vec<_> = COVER.split_whitespace().filter(|t| !p.tags.contains(*t)).collect();
    assert!(missing.is_empty(), "the seeds of the gate do not hold {missing:?}: choose them again");
}

#[test]
fn a_mutant_of_the_twin_is_caught_in_every_seed_of_the_gate() {
    // `rot` gives `fb` an argument one more: the outputs or where they panic differ in some test of each program.
    let caught: Vec<u64> = GATE.iter().copied().filter(|s| run_seeds(&[*s], true).differ > 0).collect();
    assert_eq!(caught, GATE.to_vec());
}

#[test]
#[should_panic(expected = "no seed was run")]
fn a_run_of_no_seed_fails() {
    run_seeds(&[], false);
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_part_twins() {
    let p = run_seeds(&heavy_seeds(300), false);
    assert!(p.bad.is_empty() && p.pairs > 0, "{}", p.bad.join("\n\n"));
}
