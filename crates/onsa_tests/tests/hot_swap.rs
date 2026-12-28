//! tools §2, S-1522. Swap running audition flows in C and WASM. The callers return
//! raw state and output bytes so the same assertions cover both implementations.
use onsa_driver::flow_plan::{FlowPlan, Head, Kind, Link};
use onsa_driver::{AuditionForm, Loaded, PackageInput, StateMap, audition, flow_plan, state_map};
use onsa_sema::flow::{Counter, Part};
use onsa_tests::c;
use serde::Deserialize;
use serde_json::json;
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Cases {
    #[serde(default)]
    common: String,
    case: Vec<Case>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    name: String,
    from: String,
    old: String,
    new: Option<String>,
    expect: Expect,
}

#[derive(Deserialize, PartialEq)]
#[serde(rename_all = "lowercase")]
enum Expect {
    Same,
    Fresh,
    Counts,
    None,
}

fn round_trip(p: &FlowPlan) -> FlowPlan {
    let q: FlowPlan = serde_json::from_slice(&serde_json::to_vec(p).unwrap()).unwrap();
    q.check_indices().unwrap();
    q
}

fn table(case: &Case, a: &FlowPlan, b: &FlowPlan, errors: &mut Vec<String>) -> Option<StateMap> {
    let map = state_map(a, b);
    if map.is_none() != (case.expect == Expect::None) {
        let got = if map.is_none() { "None" } else { "Some" };
        errors.push(format!("{} ({}): unexpected {got}", case.name, case.from));
    }
    assert_eq!(json!(map), json!(state_map(&round_trip(a), &round_trip(b))), "{}", case.name);
    if let Some(m) = &map {
        assert_eq!((&m.from, &m.to), (&a.id, &b.id));
        for c in &m.copies {
            assert!(!c.old_bulk && !c.new_bulk);
            assert!(c.old.checked_add(c.size).unwrap() <= a.bodies[0].fast);
            assert!(c.new.checked_add(c.size).unwrap() <= b.bodies[0].fast);
        }
    }
    map
}

#[derive(Clone, Copy)]
enum Count {
    Exact(u64),
    Elapsed(u64), // No root tick. A guard may have counted frames before the swap.
    Multiple(u64),
}

// Walk from outside in (Core lower/flow/chain.rs). A when counts only the
// frames it let through. A replica has no tick of its own, so pass the driver on.
fn counts(p: &FlowPlan, body: usize, base: u32, state: &[u8], driver: Option<Count>, ran: &mut Vec<usize>) {
    use Count::{Elapsed, Exact, Multiple};
    let b = &p.bodies[body];
    let read = |kind| {
        let at = (base + b.rows.iter().find(|r| r.kind == kind)?.offset) as usize;
        Some(u64::from(u32::from_le_bytes(state[at..at + 4].try_into().unwrap())))
    };
    let mut parent = driver;
    if b.counter == Counter::Tick || (body == 0 && b.counter == Counter::Process) {
        let tick = read(Kind::Tick).unwrap();
        if body != 0 {
            match driver.expect("missing driver count") {
                Exact(n) | Elapsed(n) => assert_eq!(tick, n, "body {body} at byte {base}"),
                Multiple(n) => assert_eq!(tick % n, 0, "body {body} at byte {base}"),
            }
        }
        parent = Some(Exact(tick));
    }
    for (i, row) in b.rows.iter().enumerate() {
        if matches!(row.kind, Kind::Piece(_, Part::Ran)) {
            ran.extend((0..row.size).map(|i| (base + row.offset + i) as usize));
        }
        let Kind::Node(head, chain) = &row.kind else { continue };
        if row.ready.is_some_and(|at| state[(base + at) as usize] == 0) {
            continue;
        }
        let (child, n) = match head {
            Head::Child(id) => (*id, 1),
            Head::Par { body, count, .. } => (*body, *count),
            _ => continue,
        };
        let mut t = parent;
        for link in chain.iter().rev() {
            match link {
                // An uncounted branch can pause. Only the phase at a sample boundary is known.
                Link::When(g) | Link::Branch(g) => {
                    t = match read(Kind::Piece(i, Part::Count(*g))) {
                        Some(n) => {
                            if let Some(Exact(limit)) = t {
                                assert!(n <= limit, "body {body} at byte {base}, guard {g}: {n} > {limit}");
                            }
                            Some(Exact(n))
                        }
                        None if matches!(link, Link::Branch(_)) => Some(Multiple(1)),
                        None => t.filter(|c| matches!(c, Multiple(_))),
                    };
                }
                Link::Boundary { ratio, .. } => {
                    let r = ratio.n().unwrap();
                    // Phase zero runs too (lower/flow/phases.rs, drive).
                    let scale = |v: u64| if ratio.slower_than_body() { v.div_ceil(r) } else { v * r };
                    t = t.map(|v| match v {
                        Exact(n) => Exact(scale(n)),
                        Elapsed(n) => Elapsed(scale(n)),
                        Multiple(n) => Multiple(scale(n)),
                    });
                }
                Link::ResetIf => {}
            }
        }
        for j in 0..n {
            counts(p, child, base + row.offset + j * p.bodies[child].fast, state, t, ran);
        }
    }
}

struct Pair {
    old: FlowPlan,
    new: FlowPlan,
}

fn take<'a>(trace: &mut &'a [u8], size: usize) -> &'a [u8] {
    let (bytes, rest) = trace.split_at_checked(size).expect("incomplete trace");
    *trace = rest;
    bytes
}

fn snapshot<'a>(trace: &mut &'a [u8], plan: &FlowPlan, elapsed: u64, ran: &mut Vec<usize>) -> &'a [u8] {
    let bytes = take(trace, plan.bodies[0].fast as usize);
    // With no root tick (e.g. up(4) around down(4)), the outer count
    // starts at init and is just the number of frames processed since.
    counts(plan, 0, 0, bytes, Some(Count::Elapsed(elapsed)), ran);
    bytes
}

fn sample<'a>(trace: &mut &'a [u8], plan: &FlowPlan, elapsed: u64) -> &'a [u8] {
    snapshot(trace, plan, elapsed, &mut vec![]);
    take(trace, 4)
}

fn check(cases: &[Case], plans: &[Pair], mut trace: &[u8]) {
    assert_eq!(cases.len(), plans.len());
    let mut compared = 0;
    for (case, Pair { old, new }) in cases.iter().zip(plans) {
        eprintln!("{} ({})", case.name, case.from);
        // Separate single-step run for the old prefix. The swap itself follows one block.
        for t in 1..=12 {
            sample(&mut trace, old, t);
        }
        for n in [11, 12] {
            let mut ran = vec![];
            let a = snapshot(&mut trace, old, n, &mut ran);
            let b = snapshot(&mut trace, new, 0, &mut vec![]);
            if case.new.is_none() && case.expect == Expect::Same {
                assert_eq!(a.len(), b.len(), "state size at {n}");
                for (i, (x, y)) in a.iter().zip(b).enumerate() {
                    assert!(x == y || ran.contains(&i), "state at {n}, byte {i}: {x} != {y}");
                }
            }
            let mut swapped = vec![];
            for t in n..n + 40 {
                let a = sample(&mut trace, old, t + 1);
                let b = sample(&mut trace, new, t + 1 - n);
                if case.expect == Expect::Same {
                    assert_eq!(a, b, "swap at {n}, sample {t}");
                    compared += 1;
                } else if case.expect == Expect::Fresh {
                    swapped.push(b);
                }
            }
            for (i, b) in swapped.into_iter().enumerate() {
                let fresh = sample(&mut trace, new, i as u64 + 1);
                assert_eq!(fresh, b, "fresh at {n}, sample {i}");
                compared += 1;
            }
        }
    }
    assert!(trace.is_empty());
    assert!(compared > 0);
}

type Files = Vec<(String, Vec<u8>)>;

fn build(form: AuditionForm, common: &str, source: &str) -> (FlowPlan, Files) {
    let input = PackageInput::single_file("m.onsa", format!("{common}\n{source}"));
    let mut loaded = Loaded::from_input(input).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    let out = audition(&loaded, &a, "f", form).unwrap();
    let p = flow_plan(&a, &out.module, out.module.exports.flows[0].1).unwrap();
    assert_eq!(p.bodies[0].bulk, 0);
    (p, out.files)
}

fn c_map(map: Option<StateMap>) -> String {
    let Some(m) = map else { return "(Map){0}".into() };
    let ready = |flags: &[u32]| {
        let offsets = flags.iter().map(|x| format!(",{x}")).collect::<String>();
        format!("(unsigned[]){{{}{offsets}}}", flags.len())
    };
    let mut rows = String::new();
    for c in &m.copies {
        let bound = c.below.map_or(-1, i64::from);
        write!(rows, "{{{},{},{},{bound},{}}},", c.old, c.new, c.size, ready(&c.ready)).unwrap();
    }
    format!("(Map){{\"{}\",\"{}\",(Copy[]){{{rows}{{0}}}},{}}}", m.from, m.to, m.copies.len())
}

fn run_c(dir: &Path, cases: &Cases) -> Vec<String> {
    fs::create_dir_all(dir).unwrap();
    let mut cc = Command::new("cc");
    cc.current_dir(dir).args(c::CFLAGS).args(["-O0", "-I.", "driver.c"]);
    let mut headers = String::new();
    let mut driver = include_str!("hot_swap/driver.c").to_owned();
    let mut main = String::from("int main(void) {\n guards();\n");
    let mut plans = vec![];
    let mut errors = vec![];
    for (i, case) in cases.case.iter().enumerate() {
        let mut version = |name: &str, src: &str| {
            let (p, files) = build(AuditionForm::C, &cases.common, src);
            // Every audition exports play_f. Give each version a distinct prefix at link time.
            let upper = name.to_uppercase();
            let rename = |s: &str| s.replace("play_", &format!("{name}_")).replace("PLAY_", &format!("{upper}_"));
            for (file, bytes) in files {
                if file.starts_with("onsa") {
                    if !dir.join(&file).exists() {
                        fs::write(dir.join(file), bytes).unwrap();
                    }
                    continue;
                }
                let file = rename(&file);
                fs::write(dir.join(&file), rename(&String::from_utf8(bytes).unwrap())).unwrap();
                if file.ends_with(".c") {
                    cc.arg(file);
                } else {
                    writeln!(headers, "#include \"{file}\"").unwrap();
                }
            }
            writeln!(driver, "FLOW({name}, {name}_f, {upper}_F, \"{}\");", p.id).unwrap();
            p
        };
        let old = version(&format!("a{i}"), &case.old);
        let new = version(&format!("b{i}"), case.new.as_ref().unwrap_or(&case.old));
        let map = c_map(table(case, &old, &new, &mut errors));
        writeln!(main, " trial(a{i}, b{i}, {map}, {});", u8::from(case.expect == Expect::Fresh)).unwrap();
        plans.push(Pair { old, new });
    }
    fs::write(dir.join("headers.h"), headers).unwrap();
    fs::write(dir.join("driver.c"), format!("{driver}\n{main} return 0;\n}}\n")).unwrap();
    let out = cc.args(["-lm", "-o", "run"]).output().unwrap();
    assert!(out.status.success(), "cc: {}", c::head(&String::from_utf8_lossy(&out.stderr)));
    let out = Command::new(dir.join("run")).output().unwrap();
    assert!(out.status.success(), "C: {}", out.status);
    check(&cases.case, &plans, &out.stdout);
    fs::remove_dir_all(dir).unwrap();
    errors
}

fn run_wasm(cases: &Cases) -> Vec<String> {
    let mut plans = vec![];
    let mut errors = vec![];
    let mut trials = vec![];
    let version = |src| {
        let (p, files) = build(AuditionForm::Wasm, &cases.common, src);
        let data = json!({"id": p.id, "wasm": files[0].1});
        (p, data)
    };
    for case in &cases.case {
        let (old, a) = version(&case.old);
        let (new, b) = version(case.new.as_ref().unwrap_or(&case.old));
        let fresh = case.expect == Expect::Fresh;
        trials.push(json!({"old": a, "new": b, "map": table(case, &old, &new, &mut errors), "fresh": fresh}));
        plans.push(Pair { old, new });
    }
    let mut node = Command::new("node")
        .args(["-e", include_str!("hot_swap/wasm.js")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin.take().unwrap().write_all(&serde_json::to_vec(&trials).unwrap()).unwrap();
    let out = node.wait_with_output().unwrap();
    assert!(out.status.success(), "node: {}", out.status);
    check(&cases.case, &plans, &out.stdout);
    errors
}

#[test]
fn hot_swap() {
    onsa_diag::stack::run(|| {
        let cases: Cases = toml::from_str(include_str!("hot_swap/cases.toml")).unwrap();
        assert!(!cases.case.is_empty());
        // Exercise both callers even if a plan pair gave an unexpected Some or None.
        let c = run_c(&c::scratch_dir("onsa_test", "hot_swap"), &cases);
        let wasm = run_wasm(&cases);
        assert!(c.is_empty() && wasm.is_empty(), "C: {c:?}\nWASM: {wasm:?}");
    });
}
