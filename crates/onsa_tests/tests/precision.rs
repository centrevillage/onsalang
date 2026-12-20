//! The precision of the transcendental functions of `std.math` written in
//! Onsa (`std/math/soft.onsa`, the port of musl, D-11, W9-01) against the
//! tables of correctly rounded values (D-12, `tests/precision/FORMAT.md`,
//! made by `tools/gen_precision_tables.py`): the target of spec §13.4 is
//! 2 ULP for F32 and F64.
//! `host_libm` checks the same tables and Annex F through the normal C build
//! on the host (S-1431, S-1442), independently of the interpreter settings.
//!
//! The file is read as a package of one module (spec §15.1), so the
//! functions that are not `pub` are found by `<module>.<name>` (the module
//! is the name of the file). Each function runs in the interpreter at every
//! point of its table; a test per function, so that they run in parallel.
//!
//! How a distance is counted (`ulps`, S-1344): a value maps to a signed integer,
//! `+x` to the magnitude of its bits and `-x` to minus it, so neighbouring
//! floats are 1 apart, subnormals are counted in the steps of the smallest
//! subnormal, `-min_subnormal` and `+min_subnormal` are 2 apart, and `+0`
//! and `-0` are both 0: the sign of a zero result is not counted in the
//! tables (they hold no input `-0`; the results that C99 Annex F gives,
//! the sign of a zero among them, are checked bit for bit by `SPECIAL`,
//! S-1343). An infinity maps to the magnitude of MAX + 1,
//! the next point of the lattice past MAX (2^(emax+1)): an infinity got for
//! an expected finite value is counted so. An expected infinity is in a
//! table only when the exact value is at least 2^(emax+1) + 2 ulp(MAX)
//! (FORMAT.md), where no finite value is within 2 ULP: the result must then
//! be that infinity, and anything else is unbounded. A NaN got is unbounded
//! (the tables hold no NaN).
//!
//! Nothing passes by running nothing: a missing or empty table, a function
//! not found or of another type, and an error of the source fail.
//!
//! For development: `ONSA_PRECISION_SOURCE` names the `.onsa` file to read
//! (relative to the root of the repository, or absolute) in place of
//! `std/math/soft.onsa`, and `ONSA_PRECISION_ONLY` keeps only the comma
//! separated functions (`expf,exp`); the tests of the others pass without
//! running. Without them every function is required. The gate does not
//! pass them to its items (`tools/gate.py`, `DEV_ENV`).

use std::path::{Path, PathBuf};

use onsa_interp::{Interp, Value};

/// The target of spec §13.4 (F32 and F64).
const TARGET_ULP: u64 = 2;
const MAGIC: &[u8] = b"ONSAPREC";
const VERSION: u32 = 1;
/// The failing points a message shows.
const SHOWN: usize = 8;

/// (table, F32 name, F64 name, arity): the names of the functions are
/// musl's.
const FUNCTIONS: [(&str, &str, &str, usize); 9] = [
    ("exp", "expf", "exp", 1),
    ("exp2", "exp2f", "exp2", 1),
    ("log", "logf", "log", 1),
    ("log2", "log2f", "log2", 1),
    ("sin", "sinf", "sin", 1),
    ("cos", "cosf", "cos", 1),
    ("tan", "tanf", "tan", 1),
    ("tanh", "tanhf", "tanh", 1),
    ("pow", "powf", "pow", 2),
];

fn root() -> PathBuf {
    let up = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    up.canonicalize().unwrap_or(up)
}

struct Table {
    wide: bool,
    arity: usize,
    /// Each record: the arguments, then the expected value (bits).
    records: Vec<Vec<u64>>,
}

fn read_table(path: &Path) -> Result<Table, String> {
    let data = std::fs::read(path)
        .map_err(|e| format!("{}: {e} (make it with tools/gen_precision_tables.py)", path.display()))?;
    parse_table(&data).map_err(|e| format!("{}: {e}", path.display()))
}

/// A table of `tests/precision/FORMAT.md`; one without a record is an error.
fn parse_table(data: &[u8]) -> Result<Table, String> {
    if data.len() < 24 || &data[..8] != MAGIC {
        return Err("not a table".into());
    }
    let word = |i: usize| u32::from_le_bytes(data[8 + 4 * i..12 + 4 * i].try_into().unwrap());
    let (version, width, arity, count) = (word(0), word(1), word(2) as usize, word(3) as usize);
    if version != VERSION || !(width == 32 || width == 64) || !(arity == 1 || arity == 2) {
        return Err(format!("version {version}, width {width}, arity {arity}"));
    }
    let size = width as usize / 8;
    let body = &data[24..];
    if body.len() != count * (arity + 1) * size {
        return Err(format!("{} bytes for {count} records", body.len()));
    }
    if count == 0 {
        return Err("no point".into());
    }
    let words: Vec<u64> = body
        .chunks(size)
        .map(|c| match size {
            4 => u32::from_le_bytes(c.try_into().unwrap()) as u64,
            _ => u64::from_le_bytes(c.try_into().unwrap()),
        })
        .collect();
    Ok(Table { wide: width == 64, arity, records: words.chunks(arity + 1).map(<[u64]>::to_vec).collect() })
}

fn sign_bit(wide: bool) -> u64 {
    if wide { 1 << 63 } else { 1 << 31 }
}

fn inf_bits(wide: bool) -> u64 {
    if wide { 0x7ff0_0000_0000_0000 } else { 0x7f80_0000 }
}

fn is_nan(b: u64, wide: bool) -> bool {
    b & !sign_bit(wide) > inf_bits(wide)
}

fn is_inf(b: u64, wide: bool) -> bool {
    b & !sign_bit(wide) == inf_bits(wide)
}

/// The signed integer of a float that is not a NaN (see the module doc).
fn ordered(b: u64, wide: bool) -> i128 {
    let mag = (b & !sign_bit(wide)) as i128;
    if b & sign_bit(wide) != 0 { -mag } else { mag }
}

/// The distance in ULP of `got` from `want` (bits); `None` is unbounded.
fn ulps(want: u64, got: u64, wide: bool) -> Option<u64> {
    if is_nan(got, wide) || is_nan(want, wide) {
        return None;
    }
    if is_inf(want, wide) {
        return (got == want).then_some(0);
    }
    Some(u64::try_from((ordered(want, wide) - ordered(got, wide)).unsigned_abs()).unwrap_or(u64::MAX))
}

fn show(b: u64, wide: bool) -> String {
    if wide {
        format!("{:e} ({b:#018x})", f64::from_bits(b))
    } else {
        format!("{:e} ({b:#010x})", f32::from_bits(b as u32))
    }
}

fn value(b: u64, wide: bool) -> Value {
    if wide { Value::F64(f64::from_bits(b)) } else { Value::F32(f32::from_bits(b as u32)) }
}

/// The names `ONSA_PRECISION_ONLY` keeps (`None`: all); a name that is no
/// function fails.
fn only() -> Option<Vec<String>> {
    let v = std::env::var("ONSA_PRECISION_ONLY").ok()?;
    let names: Vec<String> = v.split(',').map(str::trim).filter(|s| !s.is_empty()).map(String::from).collect();
    let known = |n: &str| FUNCTIONS.iter().any(|(_, a, b, _)| *a == n || *b == n);
    let unknown: Vec<&String> = names.iter().filter(|n| !known(n)).collect();
    assert!(unknown.is_empty(), "ONSA_PRECISION_ONLY names no function: {unknown:?}");
    assert!(!names.is_empty(), "ONSA_PRECISION_ONLY is empty");
    Some(names)
}

fn source() -> PathBuf {
    match std::env::var("ONSA_PRECISION_SOURCE") {
        Ok(p) if Path::new(&p).is_absolute() => PathBuf::from(p),
        Ok(p) => root().join(p),
        Err(_) => root().join("std/math/soft.onsa"),
    }
}

/// The result of one function over its table.
struct Measured {
    points: usize,
    /// (ULP, point) of the worst point; `None` ULP is unbounded.
    worst: Option<(Option<u64>, String)>,
    over: usize,
    failures: Vec<String>,
}

/// Runs `body` with the interpreter of the source (`source()`) and the name
/// of its module, on the stack of a command (R-05, rules/common.md 3.4: the
/// polynomials nest deep).
fn with_interp<R: Send>(body: impl FnOnce(&Interp, &str) -> Result<R, String> + Send) -> Result<R, String> {
    let path = source();
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file = path.file_name().and_then(|f| f.to_str()).ok_or("a source without a file name")?.to_string();
    let module = file.strip_suffix(".onsa").ok_or_else(|| format!("{file}: not a `.onsa` file"))?.to_string();
    onsa_diag::stack::run(move || {
        let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file(file.as_str(), text))
            .map_err(|e| format!("{e:?}"))?;
        let analyzed = onsa_driver::analyze_loaded(&mut loaded).map_err(|e| e.render(&loaded.sources))?;
        if !analyzed.diagnostics.is_empty() {
            return Err(onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
        }
        let core = onsa_driver::lower_core(&analyzed).map_err(|e| e.render(&loaded.sources))?;
        body(&Interp::new(&core), &module)
    })
}

fn measure(name: &str, table: &Table) -> Result<Measured, String> {
    let wide = table.wide;
    let arity = table.arity;
    let records = &table.records;
    with_interp(|interp, module| {
        let full = format!("{module}.{name}");
        let f = interp.fn_by_name(&full).ok_or_else(|| format!("no function `{full}` in {}", source().display()))?;
        let mut m = Measured { points: 0, worst: None, over: 0, failures: vec![] };
        for rec in records {
            let (args, want) = (&rec[..arity], rec[arity]);
            let point = || {
                let xs: Vec<String> = args.iter().map(|&a| show(a, wide)).collect();
                format!("{name}({}) want {}", xs.join(", "), show(want, wide))
            };
            let (d, got) = match interp.call(f, args.iter().map(|&a| value(a, wide)).collect()) {
                Ok(Value::F32(y)) if !wide => (ulps(want, y.to_bits() as u64, wide), show(y.to_bits() as u64, wide)),
                Ok(Value::F64(y)) if wide => (ulps(want, y.to_bits(), wide), show(y.to_bits(), wide)),
                Ok(v) => return Err(format!("`{full}` returned {v:?}, not an {}", if wide { "F64" } else { "F32" })),
                Err(e) => (None, format!("a failure: {e:?}")),
            };
            m.points += 1;
            let worse = match &m.worst {
                None => true,
                Some((w, _)) => match (d, w) {
                    (None, _) => w.is_some(),
                    (Some(_), None) => false,
                    (Some(a), Some(b)) => a > *b,
                },
            };
            let shown = format!("{} got {got} ({})", point(), d.map_or("unbounded".into(), |d| format!("{d} ULP")));
            if worse {
                m.worst = Some((d, shown.clone()));
            }
            if d.is_none_or(|d| d > TARGET_ULP) {
                m.over += 1;
                if m.failures.len() < SHOWN {
                    m.failures.push(shown);
                }
            }
        }
        Ok(m)
    })
}

fn check(table_name: &str, wide: bool) {
    let &(_, f32_name, f64_name, arity) =
        FUNCTIONS.iter().find(|(t, ..)| *t == table_name).expect("a function of the list");
    let name = if wide { f64_name } else { f32_name };
    if let Some(names) = only() {
        if !names.iter().any(|n| n == name) {
            println!("{name}: not in ONSA_PRECISION_ONLY");
            return;
        }
    }
    let path = root().join(format!("tests/precision/{table_name}.{}.bin", if wide { "f64" } else { "f32" }));
    let table = read_table(&path).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!((table.wide, table.arity), (wide, arity), "{}: of another type or arity", path.display());
    let m = measure(name, &table).unwrap_or_else(|e| panic!("{name}: {e}"));
    assert_eq!(m.points, table.records.len());
    let (worst_ulp, worst_at) = m.worst.expect("a point");
    let summary = format!(
        "{name}: {} points, worst {} at {worst_at}, {} over {TARGET_ULP} ULP",
        m.points,
        worst_ulp.map_or("unbounded".into(), |d| format!("{d} ULP")),
        m.over
    );
    println!("{summary}");
    assert!(m.over == 0, "{summary} (target of spec §13.4); the first ones:\n  {}", m.failures.join("\n  "));
}

macro_rules! precision_tests {
    ($($test:ident: $table:literal, $wide:literal;)*) => {
        $(
            #[test]
            fn $test() {
                check($table, $wide);
            }
        )*
    };
}

precision_tests! {
    expf: "exp", false;
    exp: "exp", true;
    exp2f: "exp2", false;
    exp2: "exp2", true;
    logf: "log", false;
    log: "log", true;
    log2f: "log2", false;
    log2: "log2", true;
    sinf: "sin", false;
    sin: "sin", true;
    cosf: "cos", false;
    cos: "cos", true;
    tanf: "tan", false;
    tan: "tan", true;
    tanhf: "tanh", false;
    tanh: "tanh", true;
    powf: "pow", false;
    pow: "pow", true;
}

const INF: f64 = f64::INFINITY;
const NAN: f64 = f64::NAN;

/// The special values of C99 Annex F (F.9, S-1343): (table, arguments,
/// result), for F32 and F64 alike. A NaN result stands for any NaN (the sign
/// and payload are not given, §3.4); every other result is compared bit for
/// bit, so the sign of a zero counts. The tables of correctly rounded values
/// hold none of these inputs (D-12).
const SPECIAL: &[(&str, &[f64], f64)] = &[
    ("exp", &[0.0], 1.0),
    ("exp", &[-0.0], 1.0),
    ("exp", &[INF], INF),
    ("exp", &[-INF], 0.0),
    ("exp", &[NAN], NAN),
    ("exp", &[1000.0], INF),
    ("exp", &[-1000.0], 0.0),
    ("exp2", &[0.0], 1.0),
    ("exp2", &[-0.0], 1.0),
    ("exp2", &[INF], INF),
    ("exp2", &[-INF], 0.0),
    ("exp2", &[NAN], NAN),
    ("exp2", &[2000.0], INF),
    ("exp2", &[-2000.0], 0.0),
    ("log", &[0.0], -INF),
    ("log", &[-0.0], -INF),
    ("log", &[1.0], 0.0),
    ("log", &[-1.0], NAN),
    ("log", &[-INF], NAN),
    ("log", &[INF], INF),
    ("log", &[NAN], NAN),
    ("log2", &[0.0], -INF),
    ("log2", &[-0.0], -INF),
    ("log2", &[1.0], 0.0),
    ("log2", &[-1.0], NAN),
    ("log2", &[-INF], NAN),
    ("log2", &[INF], INF),
    ("log2", &[NAN], NAN),
    ("sin", &[0.0], 0.0),
    ("sin", &[-0.0], -0.0),
    ("sin", &[INF], NAN),
    ("sin", &[-INF], NAN),
    ("sin", &[NAN], NAN),
    ("cos", &[0.0], 1.0),
    ("cos", &[-0.0], 1.0),
    ("cos", &[INF], NAN),
    ("cos", &[-INF], NAN),
    ("cos", &[NAN], NAN),
    ("tan", &[0.0], 0.0),
    ("tan", &[-0.0], -0.0),
    ("tan", &[INF], NAN),
    ("tan", &[-INF], NAN),
    ("tan", &[NAN], NAN),
    ("tanh", &[0.0], 0.0),
    ("tanh", &[-0.0], -0.0),
    ("tanh", &[INF], 1.0),
    ("tanh", &[-INF], -1.0),
    ("tanh", &[NAN], NAN),
    // pow(±0, y)
    ("pow", &[0.0, -3.0], INF),
    ("pow", &[-0.0, -3.0], -INF),
    ("pow", &[0.0, -2.0], INF),
    ("pow", &[-0.0, -2.0], INF),
    ("pow", &[-0.0, -0.5], INF),
    ("pow", &[0.0, -INF], INF),
    ("pow", &[-0.0, -INF], INF),
    ("pow", &[0.0, 3.0], 0.0),
    ("pow", &[-0.0, 3.0], -0.0),
    ("pow", &[-0.0, 2.0], 0.0),
    ("pow", &[-0.0, 0.5], 0.0),
    ("pow", &[0.0, INF], 0.0),
    // pow(-1, ±inf), pow(1, y), pow(x, ±0)
    ("pow", &[-1.0, INF], 1.0),
    ("pow", &[-1.0, -INF], 1.0),
    ("pow", &[1.0, NAN], 1.0),
    ("pow", &[1.0, -INF], 1.0),
    ("pow", &[1.0, 3.5], 1.0),
    ("pow", &[NAN, 0.0], 1.0),
    ("pow", &[NAN, -0.0], 1.0),
    ("pow", &[INF, 0.0], 1.0),
    ("pow", &[-2.0, 0.0], 1.0),
    // a negative base
    ("pow", &[-2.0, 3.0], -8.0),
    ("pow", &[-2.0, 2.0], 4.0),
    ("pow", &[-8.0, 0.5], NAN),
    ("pow", &[-2.0, 1.5], NAN),
    // pow(x, ±inf)
    ("pow", &[0.5, -INF], INF),
    ("pow", &[-0.5, -INF], INF),
    ("pow", &[2.0, -INF], 0.0),
    ("pow", &[-2.0, -INF], 0.0),
    ("pow", &[0.5, INF], 0.0),
    ("pow", &[2.0, INF], INF),
    ("pow", &[-2.0, INF], INF),
    // pow(±inf, y)
    ("pow", &[-INF, -3.0], -0.0),
    ("pow", &[-INF, -2.0], 0.0),
    ("pow", &[-INF, -0.5], 0.0),
    ("pow", &[-INF, 3.0], -INF),
    ("pow", &[-INF, 2.0], INF),
    ("pow", &[-INF, 0.5], INF),
    ("pow", &[INF, -1.0], 0.0),
    ("pow", &[INF, -INF], 0.0),
    ("pow", &[INF, 0.5], INF),
    ("pow", &[INF, INF], INF),
    // a NaN otherwise
    ("pow", &[NAN, 1.0], NAN),
    ("pow", &[2.0, NAN], NAN),
];

fn special(wide: bool) {
    let failures = with_interp(|interp, module| {
        let mut failures = vec![];
        for &(table, args, want) in SPECIAL {
            let &(_, f32_name, f64_name, arity) =
                FUNCTIONS.iter().find(|(t, ..)| *t == table).expect("a function of the list");
            assert_eq!(args.len(), arity, "{table}{args:?}");
            let name = if wide { f64_name } else { f32_name };
            let full = format!("{module}.{name}");
            let f = interp.fn_by_name(&full).ok_or_else(|| format!("no function `{full}`"))?;
            let bits = |x: f64| if wide { x.to_bits() } else { (x as f32).to_bits() as u64 };
            let got = match interp.call(f, args.iter().map(|&a| value(bits(a), wide)).collect()) {
                Ok(Value::F32(y)) if !wide => y.to_bits() as u64,
                Ok(Value::F64(y)) if wide => y.to_bits(),
                Ok(v) => return Err(format!("`{full}` returned {v:?}")),
                Err(e) => {
                    failures.push(format!("{name}{args:?}: a failure: {e:?}"));
                    continue;
                }
            };
            let ok = if want.is_nan() { is_nan(got, wide) } else { got == bits(want) };
            if !ok {
                failures.push(format!("{name}{args:?} want {want:?} got {}", show(got, wide)));
            }
        }
        Ok(failures)
    })
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(failures.is_empty(), "special values (S-1343, C99 Annex F):\n  {}", failures.join("\n  "));
}

#[test]
fn special_values_f32() {
    special(false);
}

#[test]
fn special_values_f64() {
    special(true);
}

#[test]
fn the_distances() {
    let (one, w) = (1.0f32.to_bits() as u64, false);
    assert_eq!(ulps(one, one + 2, w), Some(2));
    assert_eq!(ulps(0, 0x8000_0000, w), Some(0), "+0 and -0");
    assert_eq!(ulps(1, 0x8000_0001, w), Some(2), "across zero");
    assert_eq!(ulps(0x7f7f_ffff, 0x7f80_0000, w), Some(1), "an infinity got for MAX");
    assert_eq!(ulps(0x7f80_0000, 0x7f7f_ffff, w), None, "MAX got for an expected infinity");
    assert_eq!(ulps(0x7f80_0000, 0x7f80_0000, w), Some(0));
    assert_eq!(ulps(0xff80_0000, 0x7f80_0000, w), None);
    assert_eq!(ulps(one, 0x7fc0_0000, w), None, "a NaN");
    let w = true;
    assert_eq!(ulps(1, 1u64 << 63 | 1, w), Some(2));
    assert_eq!(ulps(0x7fef_ffff_ffff_ffff, 0xffef_ffff_ffff_ffff, w), Some(0xffdf_ffff_ffff_fffe));
}

/// The tables under `tests/precision/` are those of `FUNCTIONS`, so that a table the generator adds is
/// measured here (`tools/gen_precision_tables.py` keeps its own list of functions).
#[test]
fn every_table_is_measured() {
    let dir = root().join("tests/precision");
    let mut found: Vec<String> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.expect("an entry").file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".bin"))
        .collect();
    found.sort();
    let mut want: Vec<String> =
        FUNCTIONS.iter().flat_map(|(t, ..)| [format!("{t}.f32.bin"), format!("{t}.f64.bin")]).collect();
    want.sort();
    assert_eq!(found, want, "the tables of tests/precision/ against FUNCTIONS");
}

#[test]
fn a_table_without_points_or_of_a_wrong_size_fails() {
    let head = |count: u32| {
        let mut d = MAGIC.to_vec();
        for w in [VERSION, 32, 1, count] {
            d.extend(w.to_le_bytes());
        }
        d
    };
    assert_eq!(parse_table(&head(0)).err().as_deref(), Some("no point"));
    let mut one = head(1);
    one.extend([0u8; 8]);
    let t = parse_table(&one).expect("a table of one point");
    assert_eq!((t.wide, t.arity, t.records), (false, 1, vec![vec![0, 0]]));
    assert!(parse_table(&one[..one.len() - 1]).is_err());
    assert!(parse_table(b"ONSAPRE").is_err());
}

/// §13.4: the names of the independent precision tables and their functions
/// agree with all and only the bindings of the interpreter.
#[test]
fn soft_names() {
    use onsa_core::FloatKind::{F32, F64};
    use onsa_core::prim::MathFn;
    let mut names = Vec::new();
    for f in MathFn::ALL.into_iter().chain([MathFn::Fmod]) {
        match (f.soft_name(F32), f.soft_name(F64)) {
            (Some(a), Some(b)) => names.push((f.name(), a, b, f.arity())),
            (None, None) => {}
            _ => panic!("{f:?} bound at only one width"),
        }
    }
    assert_eq!(names, FUNCTIONS);
}

fn math_wrapper(table: &str, name: &str, k: &str, arity: usize) -> String {
    let (params, args) = if arity == 1 { (String::new(), "") } else { (format!(", y: {k}"), ", y") };
    format!("fn via_{name}(x: {k}{params}) -> {k} {{ math.{table}(x{args}) }}\n")
}

fn bound_math() -> onsa_core::Module {
    let mut src = String::from("use std.math\n");
    for (table, single, double, arity) in FUNCTIONS {
        for (name, k) in [(single, "F32"), (double, "F64")] {
            src += &math_wrapper(table, name, k, arity);
            // Make each entry called from Rust reachable from an Onsa test too.
            let inputs = if arity == 1 { "1.0" } else { "1.0, 2.0" };
            src += &format!("test \"via_{name}\" {{ let _ = via_{name}({inputs}) }}\n");
        }
    }
    let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("m.onsa", src)).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    onsa_driver::lower_evaluated(&a, onsa_driver::Purpose::Test)
        .unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)))
}

#[test]
fn soft_roots_do_not_call_back() {
    use onsa_core::prim::{MathFn, Prim};
    use onsa_core::{ExprKind, FloatKind, FnId, Rule};
    onsa_diag::stack::run(|| {
        let mut m = bound_math();
        let roots: Vec<_> = m.soft.values().copied().collect();
        assert_eq!(roots.len(), FUNCTIONS.len() * 2);
        assert!(onsa_interp::unsupported(&m, &roots).is_empty());
        onsa_core::reach(&m, &roots).walk(&m, &mut |e| {
            if let ExprKind::Prim { prim: Prim::Math(f, _), .. } = e.kind {
                assert!(f.is_exact(), "{e:?}");
            }
        });
        let key = (MathFn::Pow, FloatKind::F32);
        for other in [(MathFn::Pow, FloatKind::F64), (MathFn::Sin, FloatKind::F32)] {
            m.soft.insert(key, m.soft[&other]);
            assert_eq!(onsa_core::verify(&m).unwrap_err().rule, Rule::V02);
        }
        m.soft.insert(key, FnId(u32::MAX));
        assert_eq!(onsa_core::verify(&m).unwrap_err().rule, Rule::V20);
    });
}

/// The primitives of a program lowered as for `onsa test`, against direct
/// calls of the port. Sample the tables with a fixed seed and include all of
/// Annex F. Compare even the sign of a zero, but no payload of a NaN.
#[test]
fn bound_math_matches_soft() {
    with_interp(|direct, module| {
        let m = bound_math();
        let bound = Interp::new(&m);
        for wide in [false, true] {
            let mut seed = 902_u32;
            let mut inexact = false;
            for (table, single, double, arity) in FUNCTIONS {
                let name = if wide { double } else { single };
                let f = direct.fn_by_name(&format!("{module}.{name}")).unwrap();
                let g = bound.fn_by_name(&format!("m.via_{name}")).unwrap();
                let compare = |xs: &[u64]| {
                    let args = || xs.iter().map(|&x| value(x, wide)).collect();
                    let bits = |v| match v {
                        Value::F32(y) if !wide => y.to_bits() as u64,
                        Value::F64(y) if wide => y.to_bits(),
                        _ => panic!("{name}: {v:?}"),
                    };
                    let want = bits(direct.call(f, args()).unwrap());
                    let got = bits(bound.call(g, args()).unwrap());
                    assert!(
                        got == want || is_nan(got, wide) && is_nan(want, wide),
                        "{name}{xs:x?}: {got:x} != {want:x}"
                    );
                    want
                };
                let width = if wide { "f64" } else { "f32" };
                let t = read_table(&root().join(format!("tests/precision/{table}.{width}.bin")))?;
                for _ in 0..64 {
                    seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                    let rec = &t.records[seed as usize % t.records.len()];
                    inexact |= compare(&rec[..arity]) != rec[arity];
                }
                for &(_, args, _) in SPECIAL.iter().filter(|(t, ..)| *t == table) {
                    compare(
                        &args
                            .iter()
                            .map(|&x| if wide { x.to_bits() } else { (x as f32).to_bits() as u64 })
                            .collect::<Vec<_>>(),
                    );
                }
            }
            assert!(inexact, "sample missed every difference from correct rounding");
        }
        Ok(())
    })
    .unwrap();
}

fn host_build() -> onsa_driver::BuildOutput {
    let mut src = String::from("use std.math\n");
    for (table, single, double, arity) in FUNCTIONS {
        for (name, k) in [(single, "F32"), (double, "F64")] {
            src += "@export pub ";
            src += &math_wrapper(table, name, k, arity);
        }
    }
    let input = onsa_driver::PackageInput {
        manifest: Some(onsa_driver::ManifestSource {
            path: "onsa.toml".into(),
            form: onsa_driver::ManifestForm::File,
            text: "[package]\nname = \"m\"\nedition = \"2026\"\n[export]\nprefix = \"p_\"\n\
                   [targets.host]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n"
                .into(),
        }),
        ..onsa_driver::PackageInput::single_file("m.onsa", src)
    };
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
    onsa_driver::build_analyzed(&loaded, &a, "host").unwrap()
}

fn run_host(out: &onsa_driver::BuildOutput, driver: String, input: Vec<u8>) -> Vec<u8> {
    use onsa_tests::c;
    let dir = c::scratch_dir("onsa_test", "libm");
    c::write_files(&dir, &out.files).unwrap();
    std::fs::write(dir.join("driver.c"), driver).unwrap();
    let mut cmd = std::process::Command::new("cc");
    cmd.current_dir(&dir).args(&out.settings.platform.cflags).arg(&out.files.last().unwrap().0);
    c::compile(cmd.args(["driver.c", "-o", "run", "-lm"]), "cc (libm)").unwrap();
    let done = c::run_program(&dir.join("run"), &[], c::Runner::Native, input, c::RUN_TIMEOUT).unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    assert!(done.status.is_some_and(|s| s.success()), "libm: {:?} {}", done.status, done.stderr);
    done.stdout
}

/// S-1442: tan(±14.92256510455152) on arm64 macOS only. A fix also passes.
fn host_limit(name: &str, wide: bool, args: &[u64]) -> u64 {
    if cfg!(all(target_os = "macos", target_arch = "aarch64"))
        && wide
        && name == onsa_core::prim::MathFn::Tan.name()
        && matches!(args, [0x402d_d85a_7410_f58e | 0xc02d_d85a_7410_f58e])
    {
        3
    } else {
        TARGET_ULP
    }
}

/// Compile all exports once. Only the loop lengths are known to cc; the
/// arguments and results travel on stdin and stdout in host byte order.
#[test]
fn host_libm() {
    use onsa_tests::{c, capi};
    let out = onsa_diag::stack::run(host_build);
    assert_eq!(out.unit.fns.len(), 18);
    let headers: Vec<_> = out.unit.headers.iter().map(|(n, _)| n.as_str()).collect();
    let mut driver = c::driver_preamble(&headers);
    driver += &format!("int main(void) {{\n  if (!onsa_driver_signals()) return {};\n", c::SETUP_EXIT);
    let mut input = Vec::new();
    let mut batches = Vec::new();
    for (table, single, double, arity) in FUNCTIONS {
        for (name, wide, width) in [(single, false, "f32"), (double, true, "f64")] {
            let mut t = read_table(&root().join(format!("tests/precision/{table}.{width}.bin"))).unwrap();
            assert_eq!((t.wide, t.arity), (wide, arity), "{name}");
            let points = t.records.len();
            let bits = |x: f64| if wide { x.to_bits() } else { (x as f32).to_bits() as u64 };
            for &(_, xs, want) in SPECIAL.iter().filter(|(f, ..)| *f == table) {
                assert_eq!(xs.len(), arity, "{name}");
                t.records.push(xs.iter().copied().chain([want]).map(bits).collect());
            }
            let count = t.records.len();
            assert!(count > points, "{name}: no Annex F points");
            for rec in &t.records {
                for &x in &rec[..arity] {
                    if wide {
                        input.extend(x.to_ne_bytes());
                    } else {
                        input.extend((x as u32).to_ne_bytes());
                    }
                }
            }
            let full = format!("m.via_{name}");
            let api = out.unit.fns.iter().find(|f| f.fn_ == full).unwrap_or_else(|| panic!("missing {full}"));
            let ty = api.ret.as_ref().unwrap();
            let args: Vec<_> = (0..arity).map(|i| capi::FnArg::Scalar(format!("x[{i}]"))).collect();
            let call = capi::call_fn(api, &args, "st", Some("y")).unwrap();
            driver += &format!(
                "  for (size_t i = 0; i < {count}; ++i) {{\n    {ty} x[{arity}], y; int st;\n    \
                 onsa_driver_need(x, sizeof x);\n    {call}\n    if (st) return {};\n    \
                 onsa_driver_write(&y, sizeof y);\n  }}\n",
                c::API_ERROR_EXIT
            );
            batches.push((name, t, points));
        }
    }
    driver += "  return 0;\n}\n";
    let output = run_host(&out, driver, input);
    let mut reply = output.as_slice();
    let mut failures = vec![];
    let mut special_points = 0;
    assert_eq!(batches.len(), out.unit.fns.len());
    for (name, t, points) in batches {
        let wide = t.wide;
        let mut measured = 0;
        for (i, rec) in t.records.iter().enumerate() {
            let (args, want) = (&rec[..t.arity], rec[t.arity]);
            let (bytes, rest) = reply
                .split_at_checked(if wide { 8 } else { 4 })
                .unwrap_or_else(|| panic!("{name}: short reply at {i}"));
            reply = rest;
            let got = if wide {
                u64::from_ne_bytes(bytes.try_into().unwrap())
            } else {
                u32::from_ne_bytes(bytes.try_into().unwrap()) as u64
            };
            let d = ulps(want, got, wide);
            let ok = if i < points {
                measured += 1;
                d.is_some_and(|n| n <= host_limit(name, wide, args))
            } else {
                special_points += 1;
                got == want || is_nan(want, wide) && is_nan(got, wide)
            };
            if !ok && failures.len() < SHOWN {
                let xs: Vec<_> = args.iter().map(|&x| show(x, wide)).collect();
                let distance = d.map_or("unbounded".into(), |n| format!("{n} ULP"));
                failures.push(format!(
                    "{name}({}) want {} got {} ({distance})",
                    xs.join(", "),
                    show(want, wide),
                    show(got, wide)
                ));
            }
        }
        assert_eq!(measured, points, "{name}");
    }
    assert_eq!(special_points, SPECIAL.len() * 2);
    assert!(reply.is_empty(), "{} extra bytes", reply.len());
    assert!(failures.is_empty(), "host libm (§13.4):\n  {}", failures.join("\n  "));
}
