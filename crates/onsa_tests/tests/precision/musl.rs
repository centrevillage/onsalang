//! The port against musl, bit for bit (RF-33): each function of
//! `std/math/soft.onsa`, run in the interpreter, against the C of musl 1.2.6
//! that it ports (`src/math`), at many points. The port promises the bits of
//! that C compiled on x86_64 without contraction (the head of soft.onsa), so
//! every difference is an error of the port, a difference of the build of
//! the C, or a gap of the spec; the tables of correctly rounded values
//! (`check`) measure the distance from the exact value, not this.
//!
//! Not run by `cargo test` or by the gate (ignored, and not named `heavy_`):
//! it needs a checkout of musl and a C compiler. Run it by name:
//!
//! ```text
//! ONSA_MUSL_SRC=/path/to/musl cargo test -p onsa_tests --test precision musl_bits -- --ignored --nocapture
//! ```
//!
//! - `ONSA_MUSL_SRC`: the root of musl 1.2.6 (its `VERSION` says so), for
//!   example `git clone --depth 1 --branch v1.2.6 https://git.musl-libc.org/git/musl`;
//!   relative to the root of the repository, or absolute.
//! - `ONSA_MUSL_POINTS`: random points a function (default [`POINTS`]), on
//!   top of the inputs of its two tables (`tests/precision/`) and of `SPECIAL`.
//! - `ONSA_MUSL_SEED`: the seed of the random points (default [`SEED`]); the
//!   points of a seed are the same on every machine and for every number of
//!   threads.
//! - `ONSA_MUSL_REPORT`: a file to write every differing point to, a line
//!   each (tab separated: function, arguments, musl, port, how they differ).
//! - `CC`: the C compiler (default `cc`); `RUST_TEST_THREADS`: the threads
//!   (default: the cores).
//! - `ONSA_PRECISION_ONLY` and `ONSA_PRECISION_SOURCE` as for the other tests
//!   of this file (`ONLY` keeps some functions; `SOURCE` names another port).
//!
//! The C: the files of [`MUSL_FILES`] with musl's own headers (`-nostdinc`,
//! the headers of the machine's architecture, `bits/alltypes.h` made as
//! musl's `tools/mkalltypes.sed` makes it), as musl builds them but for
//! `-ffp-contract=off` and without `__FP_FAST_FMA` (the port reads the C as
//! on x86_64 without FMA; on AArch64 the compiler defines it and musl's `log`
//! and `pow` would take their FMA paths). Every symbol they call must be one
//! they define (`nm`), so that none is taken from the machine's libm. The
//! driver reads the arguments from its standard input and writes musl's
//! results to its standard output: nothing is written to the disk but the
//! objects and the driver in a scratch directory, removed at the end.
//!
//! What counts: every bit, the sign of a zero too, but for the bits of a NaN
//! against another NaN (§3.4 gives neither the sign nor the payload of a NaN;
//! they are counted apart). The interpreter runs in the default mode, so
//! `strict-ftz` (S-1347, open) is not reached; a difference at a subnormal
//! input or result is marked so.

use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use onsa_interp::Value;

use super::{
    FUNCTIONS, SPECIAL, inf_bits, is_inf, is_nan, only, ordered, read_table, root, show, sign_bit, value, with_interp,
};

const MUSL_VERSION: &str = "1.2.6";
/// Random points a function, by default.
const POINTS: usize = 100_000;
const SEED: u64 = 33;
/// Points a job: a run of the driver, and of the port in one thread.
const CHUNK: usize = 20_000;
/// The differing points shown a function.
const SHOWN: usize = 10;

/// The files of musl's `src/math` compiled: the 18 functions and what they
/// call (the `nm` check of [`build`] fails when one is missing).
const MUSL_FILES: &[&str] = &[
    // F64
    "exp.c",
    "exp_data.c",
    "exp2.c",
    "log.c",
    "log_data.c",
    "log2.c",
    "log2_data.c",
    "pow.c",
    "pow_data.c",
    "sin.c",
    "cos.c",
    "tan.c",
    "__sin.c",
    "__cos.c",
    "__tan.c",
    "__rem_pio2.c",
    "__rem_pio2_large.c",
    "floor.c",
    "scalbn.c",
    "tanh.c",
    "expm1.c",
    "__math_oflow.c",
    "__math_uflow.c",
    "__math_xflow.c",
    "__math_invalid.c",
    "__math_divzero.c",
    // F32
    "expf.c",
    "exp2f.c",
    "exp2f_data.c",
    "logf.c",
    "logf_data.c",
    "log2f.c",
    "log2f_data.c",
    "powf.c",
    "powf_data.c",
    "sinf.c",
    "cosf.c",
    "tanf.c",
    "__sindf.c",
    "__cosdf.c",
    "__tandf.c",
    "__rem_pio2f.c",
    "tanhf.c",
    "expm1f.c",
    "__math_oflowf.c",
    "__math_uflowf.c",
    "__math_xflowf.c",
    "__math_invalidf.c",
    "__math_divzerof.c",
];

/// The driver: `driver <name>` reads records of arguments (native words of
/// the width of the function) until the end of its input and writes a result
/// for each. Compiled hosted, with musl's objects and not the machine's libm.
const DRIVER: &str = r#"#include <stdio.h>
#include <string.h>
#include <stdint.h>
double exp(double), exp2(double), log(double), log2(double), sin(double), cos(double), tan(double), tanh(double);
double pow(double, double);
float expf(float), exp2f(float), logf(float), log2f(float), sinf(float), cosf(float), tanf(float), tanhf(float);
float powf(float, float);
static const struct {
    const char *name;
    double (*d1)(double);
    double (*d2)(double, double);
    float (*f1)(float);
    float (*f2)(float, float);
} FNS[] = {
    {"exp", exp, 0, 0, 0}, {"exp2", exp2, 0, 0, 0}, {"log", log, 0, 0, 0}, {"log2", log2, 0, 0, 0},
    {"sin", sin, 0, 0, 0}, {"cos", cos, 0, 0, 0}, {"tan", tan, 0, 0, 0}, {"tanh", tanh, 0, 0, 0},
    {"pow", 0, pow, 0, 0},
    {"expf", 0, 0, expf, 0}, {"exp2f", 0, 0, exp2f, 0}, {"logf", 0, 0, logf, 0}, {"log2f", 0, 0, log2f, 0},
    {"sinf", 0, 0, sinf, 0}, {"cosf", 0, 0, cosf, 0}, {"tanf", 0, 0, tanf, 0}, {"tanhf", 0, 0, tanhf, 0},
    {"powf", 0, 0, 0, powf},
};
int main(int argc, char **argv) {
    static unsigned char in[4096 * 16], out[4096 * 8];
    size_t i, k, n;
    for (i = 0; argc == 2 && i < sizeof FNS / sizeof FNS[0] && strcmp(argv[1], FNS[i].name); i++) {}
    if (argc != 2 || i == sizeof FNS / sizeof FNS[0]) {
        fprintf(stderr, "usage: driver <musl function>\n");
        return 2;
    }
    size_t w = FNS[i].d1 || FNS[i].d2 ? 8 : 4, rec = FNS[i].d2 || FNS[i].f2 ? 2 * w : w;
    while ((n = fread(in, rec, 4096, stdin)) > 0) {
        for (k = 0; k < n; k++) {
            const unsigned char *a = in + k * rec;
            if (w == 8) {
                double x, y = 0, r;
                memcpy(&x, a, 8);
                if (FNS[i].d2) memcpy(&y, a + 8, 8);
                r = FNS[i].d2 ? FNS[i].d2(x, y) : FNS[i].d1(x);
                memcpy(out + 8 * k, &r, 8);
            } else {
                float x, y = 0, r;
                memcpy(&x, a, 4);
                if (FNS[i].f2) memcpy(&y, a + 4, 4);
                r = FNS[i].f2 ? FNS[i].f2(x, y) : FNS[i].f1(x);
                memcpy(out + 4 * k, &r, 4);
            }
        }
        if (fwrite(out, w, n, stdout) != n) return 1;
    }
    return ferror(stdin) || fflush(stdout) ? 1 : 0;
}
"#;

fn env_path(name: &str) -> Option<PathBuf> {
    let p = PathBuf::from(std::env::var_os(name)?);
    Some(if p.is_absolute() { p } else { root().join(p) })
}

fn env_number(name: &str, default: u64) -> u64 {
    match std::env::var(name) {
        Ok(v) => v.trim().parse().unwrap_or_else(|_| panic!("{name}={v}: not a number")),
        Err(_) => default,
    }
}

/// The C compiler (`CC`, default `cc`).
fn cc() -> String {
    std::env::var("CC").ok().filter(|c| !c.is_empty()).unwrap_or_else(|| "cc".into())
}

/// The lines of `bits/alltypes.h` from the `.in` files, as musl's
/// `tools/mkalltypes.sed`: `TYPEDEF <type> <name>;`, `STRUCT <name> <body>;`
/// and `UNION <name> <body>;` each become a definition guarded by
/// `__NEED_<name>` and `__DEFINED_<name>`; other lines stay.
fn alltypes(text: &str) -> Result<String, String> {
    let mut out = String::new();
    for line in text.lines() {
        let guarded = |tag: &str, name: &str, def: String| {
            format!(
                "#if defined(__NEED_{tag}{name}) && !defined(__DEFINED_{tag}{name})\n{def}\n#define __DEFINED_{tag}{name}\n#endif\n\n"
            )
        };
        let bad = || format!("alltypes: cannot read `{line}`");
        if let Some(rest) = line.strip_prefix("TYPEDEF ") {
            let rest = rest.trim().strip_suffix(';').ok_or_else(bad)?;
            let (ty, name) = rest.rsplit_once(' ').ok_or_else(bad)?;
            out += &guarded("", name, format!("typedef {} {name};", ty.trim()));
        } else if let Some((kind, rest)) = line
            .strip_prefix("STRUCT ")
            .map(|r| ("struct", r))
            .or_else(|| line.strip_prefix("UNION ").map(|r| ("union", r)))
        {
            let rest = rest.trim().strip_suffix(';').ok_or_else(bad)?;
            let (name, body) = rest.split_once(' ').ok_or_else(bad)?;
            out += &guarded(&format!("{kind}_"), name, format!("{kind} {name} {};", body.trim()));
        } else {
            out += line;
            out.push('\n');
        }
    }
    Ok(out)
}

fn run(cmd: &mut Command, what: &str) -> Result<String, String> {
    let out = cmd.output().map_err(|e| format!("{what}: cannot run {:?}: {e}", cmd.get_program()))?;
    if !out.status.success() {
        let err = String::from_utf8_lossy(&out.stderr);
        let head: Vec<&str> = err.lines().take(40).collect();
        return Err(format!("{what} failed ({}):\n{}", out.status, head.join("\n")));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// The symbols that `nm -P -g` lists in `objects`: (defined, undefined).
fn symbols(dir: &Path, objects: &[String]) -> Result<(Vec<String>, Vec<String>), String> {
    let text = run(Command::new("nm").current_dir(dir).args(["-P", "-g"]).args(objects), "nm of musl's objects")?;
    let (mut defined, mut undefined) = (vec![], vec![]);
    for line in text.lines().filter(|l| !l.trim().is_empty() && !l.ends_with(':')) {
        let mut f = line.split_whitespace();
        let (Some(name), Some(ty)) = (f.next(), f.next()) else { return Err(format!("nm: cannot read `{line}`")) };
        if ty == "U" || ty == "w" {
            undefined.push(name.to_string());
        } else {
            defined.push(name.to_string());
        }
    }
    Ok((defined, undefined))
}

/// Build the driver with musl at `musl` in `dir`; its path, and a line that
/// names the build.
fn build(musl: &Path, dir: &Path) -> Result<(PathBuf, String), String> {
    let version = std::fs::read_to_string(musl.join("VERSION")).map_err(|e| {
        format!("{}: {e} (ONSA_MUSL_SRC names the root of musl {MUSL_VERSION})", musl.join("VERSION").display())
    })?;
    if version.trim() != MUSL_VERSION {
        return Err(format!(
            "{}: musl {}, not {MUSL_VERSION} (the version std/math/soft.onsa ports)",
            musl.display(),
            version.trim()
        ));
    }
    let arch = match std::env::consts::ARCH {
        a @ ("x86_64" | "aarch64") => a,
        a => return Err(format!("no headers of musl chosen for the architecture {a}")),
    };
    let bits = dir.join("include/bits");
    std::fs::create_dir_all(&bits).map_err(|e| format!("{}: {e}", bits.display()))?;
    let mut types = String::new();
    for f in [musl.join("arch").join(arch).join("bits/alltypes.h.in"), musl.join("include/alltypes.h.in")] {
        types += &std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?;
    }
    std::fs::write(bits.join("alltypes.h"), alltypes(&types)?).map_err(|e| format!("alltypes.h: {e}"))?;
    let objs = dir.join("obj");
    std::fs::create_dir_all(&objs).map_err(|e| format!("{}: {e}", objs.display()))?;
    let include = |p: PathBuf| format!("-I{}", p.display());
    run(
        Command::new(cc())
            .current_dir(&objs)
            .args(["-std=c99", "-O2", "-ffreestanding", "-fno-builtin", "-fno-stack-protector", "-frounding-math"])
            .args([
                "-ffp-contract=off",
                "-U__FP_FAST_FMA",
                "-U__FP_FAST_FMAF",
                "-D_XOPEN_SOURCE=700",
                "-nostdinc",
                "-w",
            ])
            .arg(include(musl.join("arch").join(arch)))
            .arg(include(musl.join("arch/generic")))
            .arg(include(musl.join("src/include")))
            .arg(include(musl.join("src/internal")))
            .arg(include(dir.join("include")))
            .arg(include(musl.join("include")))
            .arg("-c")
            .args(MUSL_FILES.iter().map(|f| musl.join("src/math").join(f))),
        "compiling musl's src/math",
    )?;
    let objects: Vec<String> = MUSL_FILES.iter().map(|f| f.replace(".c", ".o")).collect();
    let (defined, undefined) = symbols(&objs, &objects)?;
    let missing: Vec<&String> =
        undefined.iter().filter(|u| !defined.contains(u) && !u.ends_with("_GLOBAL_OFFSET_TABLE_")).collect();
    if !missing.is_empty() {
        return Err(format!(
            "musl's objects call symbols none of them defines (add their files to MUSL_FILES): {missing:?}"
        ));
    }
    std::fs::write(dir.join("driver.c"), DRIVER).map_err(|e| format!("driver.c: {e}"))?;
    let exe = dir.join("driver");
    run(
        Command::new(cc())
            .current_dir(dir)
            .args(["-std=c99", "-O2", "-fno-builtin", "-ffp-contract=off", "-o", "driver", "driver.c"])
            .args(objects.iter().map(|o| objs.join(o))),
        "compiling the driver",
    )?;
    let compiler = run(Command::new(cc()).arg("--version"), "the compiler's version")?;
    let named = format!("musl {MUSL_VERSION} ({}), {arch}, {}", musl.display(), compiler.lines().next().unwrap_or("?"));
    Ok((exe, named))
}

/// musl's results at `args` (a record of `arity` words each) through the driver.
fn musl_values(driver: &Path, name: &str, wide: bool, args: &[u64]) -> Result<Vec<u64>, String> {
    let size = if wide { 8 } else { 4 };
    let mut input = Vec::with_capacity(args.len() * size);
    for &a in args {
        if wide {
            input.extend(a.to_ne_bytes());
        } else {
            input.extend((a as u32).to_ne_bytes());
        }
    }
    let mut child = Command::new(driver)
        .arg(name)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{}: {e}", driver.display()))?;
    let mut stdin = child.stdin.take().expect("a pipe");
    let mut stdout = child.stdout.take().expect("a pipe");
    let (wrote, out) = std::thread::scope(|s| {
        let w = s.spawn(move || stdin.write_all(&input));
        let mut out = Vec::new();
        let read = stdout.read_to_end(&mut out);
        (w.join().expect("the writer"), read.map(|_| out))
    });
    let status = child.wait().map_err(|e| format!("the driver: {e}"))?;
    let mut err = String::new();
    if let Some(mut e) = child.stderr.take() {
        let _ = e.read_to_string(&mut err);
    }
    let out = out.map_err(|e| format!("the driver's output: {e}"))?;
    wrote.map_err(|e| format!("the driver's input: {e}"))?;
    if !status.success() {
        return Err(format!("the driver for {name}: {status}: {err}"));
    }
    Ok(out
        .chunks(size)
        .map(|c| {
            if wide {
                u64::from_ne_bytes(c.try_into().unwrap())
            } else {
                u32::from_ne_bytes(c.try_into().unwrap()) as u64
            }
        })
        .collect())
}

/// splitmix64: the points of a seed are the same everywhere.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// In `0..n`.
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// In `[lo, hi]`.
    fn int(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo + 1) as u64) as i64
    }

    /// In `[0, 1)`.
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }

    fn sign(&mut self) -> f64 {
        if self.next() & 1 == 0 { 1.0 } else { -1.0 }
    }
}

/// The bits of `x` rounded to the width.
fn fit(wide: bool, x: f64) -> u64 {
    if wide { x.to_bits() } else { (x as f32).to_bits() as u64 }
}

fn float(wide: bool, b: u64) -> f64 {
    if wide { f64::from_bits(b) } else { f32::from_bits(b as u32) as f64 }
}

/// Any bits of the width: every class (NaNs, infinities, subnormals, zeros).
fn any(wide: bool, rng: &mut Rng) -> u64 {
    if wide { rng.next() } else { rng.next() >> 32 }
}

/// A float whose exponent is uniform in `lo..=hi` (unbiased; below the
/// least normal exponent a subnormal of about that size), mantissa random.
fn log_uniform(wide: bool, rng: &mut Rng, lo: i64, hi: i64, signed: bool) -> u64 {
    let (mant_bits, bias) = if wide { (52, 1023) } else { (23, 127) };
    let e = rng.int(lo, hi) + bias;
    let mut mant = rng.next() & ((1u64 << mant_bits) - 1);
    let biased = if e >= 1 {
        e.min(2 * bias) as u64
    } else {
        mant = (mant | 1u64 << mant_bits) >> (1 - e).min(mant_bits + 1);
        0
    };
    let s = if signed && rng.next() & 1 == 1 { sign_bit(wide) } else { 0 };
    s | biased << mant_bits | mant.max(u64::from(biased == 0))
}

/// `b` moved `d` steps on the lattice of floats (toward larger magnitudes for
/// a positive `d`), never past a zero or an infinity.
fn nudge(wide: bool, b: u64, d: i64) -> u64 {
    let mag = (b & !sign_bit(wide)) as i64 + d;
    (b & sign_bit(wide)) | mag.clamp(0, inf_bits(wide) as i64 - 1) as u64
}

/// One random point (the arguments) of the function of `table`.
fn point(table: &str, wide: bool, rng: &mut Rng) -> [u64; 2] {
    let (emin, emax) = if wide { (-1074, 1023) } else { (-149, 127) };
    let lin = |rng: &mut Rng, a: f64, b: f64| fit(wide, a + (b - a) * rng.unit());
    let near_one = |rng: &mut Rng| {
        let k = rng.int(1, if wide { 60 } else { 30 }) as i32;
        fit(wide, 1.0 + (rng.unit() - 0.5) * 2f64.powi(-k))
    };
    let pick = rng.below(8);
    if pick == 0 {
        return [any(wide, rng), any(wide, rng)];
    }
    let x = match (table, wide) {
        ("exp", _) if pick <= 3 => log_uniform(wide, rng, -60, if wide { 10 } else { 7 }, true),
        ("exp", true) => lin(rng, -750.0, 712.0),
        ("exp", false) => lin(rng, -105.0, 90.0),
        ("exp2", _) if pick <= 3 => log_uniform(wide, rng, -60, if wide { 11 } else { 8 }, true),
        ("exp2", true) => lin(rng, -1080.0, 1025.0),
        ("exp2", false) => lin(rng, -152.0, 129.0),
        ("log" | "log2", _) if pick <= 4 => log_uniform(wide, rng, emin, emax, false),
        ("log" | "log2", _) => near_one(rng),
        ("sin" | "cos" | "tan", _) => match pick {
            1 | 2 => log_uniform(wide, rng, -30, 30, true),
            3 => log_uniform(wide, rng, -30, emax, true),
            4 | 5 => lin(rng, -13.0, 13.0),
            _ => {
                // Near a multiple of pi/2, where the reduction loses the most.
                let k = rng.int(-(1 << 20), 1 << 20) as f64;
                nudge(wide, fit(wide, k * std::f64::consts::FRAC_PI_2), rng.int(-8, 8))
            }
        },
        ("tanh", _) if pick <= 3 => log_uniform(wide, rng, -60, if wide { 6 } else { 5 }, true),
        ("tanh", _) => lin(rng, -22.0, 22.0),
        ("pow", _) => return pow_point(wide, rng, pick),
        _ => panic!("no points for {table}"),
    };
    [x, 0]
}

/// The points of `pow`: results across the range, a base near 1 with large
/// exponents, negative bases with integer exponents, small integer and half
/// exponents.
fn pow_point(wide: bool, rng: &mut Rng, pick: u64) -> [u64; 2] {
    let (emin, emax) = if wide { (-1074, 1023) } else { (-149, 127) };
    let span = if wide { 1100.0 } else { 160.0 };
    match pick {
        1..=3 => {
            // log2 of the result uniform in [-span, span].
            let x = log_uniform(wide, rng, emin, emax, false);
            let l = float(wide, x).log2();
            let t = (rng.unit() * 2.0 - 1.0) * span;
            let y = if l.is_finite() && l != 0.0 { t / l } else { t };
            [x, nudge(wide, fit(wide, y), rng.int(-2, 2))]
        }
        4 => {
            let k = rng.int(1, if wide { 52 } else { 23 }) as i32;
            let x = fit(wide, 1.0 + (rng.unit() - 0.5) * 2f64.powi(-k));
            [x, log_uniform(wide, rng, 0, if wide { 62 } else { 30 }, true)]
        }
        5 => {
            let x = log_uniform(wide, rng, -20, 20, false) | sign_bit(wide);
            let y = if rng.next() & 1 == 0 { rng.int(-300, 300) } else { rng.int(-(1 << 40), 1 << 40) };
            [x, fit(wide, y as f64)]
        }
        6 => {
            let k = rng.int(1, if wide { 52 } else { 23 }) as i32;
            let x = fit(wide, -(1.0 + (rng.unit() - 0.5) * 2f64.powi(-k)));
            [x, fit(wide, (rng.int(-(1 << 30), 1 << 30) * 2 + rng.int(0, 1)) as f64)]
        }
        _ => {
            let signed = rng.next() & 3 == 0;
            let x = log_uniform(wide, rng, emin, emax, signed);
            [x, fit(wide, rng.int(-16, 16) as f64 / 2.0 * rng.sign())]
        }
    }
}

/// The table, the name and the arity of a function (`FUNCTIONS`).
#[derive(Clone, Copy)]
struct Func {
    table: &'static str,
    name: &'static str,
    wide: bool,
    arity: usize,
}

/// The fixed points of a function: the inputs of its table and of `SPECIAL`.
fn fixed_points(f: Func) -> Result<Vec<u64>, String> {
    let width = if f.wide { "f64" } else { "f32" };
    let t = read_table(&root().join(format!("tests/precision/{}.{width}.bin", f.table)))?;
    let mut args: Vec<u64> = t.records.iter().flat_map(|r| r[..f.arity].to_vec()).collect();
    for &(_, xs, _) in SPECIAL.iter().filter(|(t, ..)| *t == f.table) {
        args.extend(xs.iter().map(|&x| fit(f.wide, x)));
    }
    Ok(args)
}

/// The random points of job `chunk` of a function: the same for a seed.
fn random_points(f: Func, seed: u64, chunk: usize, count: usize) -> Vec<u64> {
    let index = FUNCTIONS.iter().position(|(t, ..)| *t == f.table).unwrap() as u64 * 2 + u64::from(f.wide);
    let mut rng = Rng(seed ^ index << 48 ^ (chunk as u64) << 24);
    rng.next();
    (0..count).flat_map(|_| point(f.table, f.wide, &mut rng)[..f.arity].to_vec()).collect()
}

#[derive(Default)]
struct Tally {
    points: usize,
    fixed: usize,
    /// NaN against NaN of other bits: not a difference (§3.4).
    nan_bits: usize,
    /// Differences by kind (`steps`).
    kinds: BTreeMap<String, usize>,
    differ: usize,
    shown: Vec<String>,
    lines: Vec<String>,
    errors: Vec<String>,
}

fn subnormal(b: u64, wide: bool) -> bool {
    let mag = b & !sign_bit(wide);
    mag != 0 && mag < if wide { 1 << 52 } else { 1 << 23 }
}

/// How `got` differs from `want` (neither NaN against NaN, not equal).
fn steps(want: u64, got: u64, wide: bool) -> String {
    match (is_nan(want, wide), is_nan(got, wide)) {
        (true, _) => return "a number for a NaN".into(),
        (_, true) => return "a NaN for a number".into(),
        _ => {}
    }
    if want & !sign_bit(wide) == 0 && got & !sign_bit(wide) == 0 {
        return "the sign of a zero".into();
    }
    if is_inf(want, wide) != is_inf(got, wide) {
        return "an infinity against a finite value".into();
    }
    let d = (ordered(want, wide) - ordered(got, wide)).unsigned_abs();
    format!("{d} ULP")
}

/// Compare the port with musl at `args`, into `tally`.
fn compare(
    interp: &onsa_interp::Interp,
    module: &str,
    driver: &Path,
    f: Func,
    args: &[u64],
    tally: &Mutex<Tally>,
) -> Result<(), String> {
    let full = format!("{module}.{}", f.name);
    let id = interp.fn_by_name(&full).ok_or_else(|| format!("no function `{full}`"))?;
    let want = musl_values(driver, f.name, f.wide, args)?;
    let n = args.len() / f.arity;
    if want.len() != n {
        return Err(format!("{}: {} results from the driver for {n} points", f.name, want.len()));
    }
    let mut local = Tally::default();
    for (rec, &w) in args.chunks(f.arity).zip(&want) {
        let got = match interp.call(id, rec.iter().map(|&a| value(a, f.wide)).collect()) {
            Ok(Value::F32(y)) if !f.wide => y.to_bits() as u64,
            Ok(Value::F64(y)) if f.wide => y.to_bits(),
            Ok(v) => return Err(format!("`{full}` returned {v:?}")),
            Err(e) => {
                local.errors.push(format!("{}({rec:x?}): a failure: {e:?}", f.name));
                continue;
            }
        };
        if got == w {
            continue;
        }
        if is_nan(got, f.wide) && is_nan(w, f.wide) {
            local.nan_bits += 1;
            continue;
        }
        let mut kind = steps(w, got, f.wide);
        if rec.iter().chain([&w, &got]).any(|&b| subnormal(b, f.wide)) {
            kind += ", subnormal";
        }
        let xs: Vec<String> = rec.iter().map(|&a| show(a, f.wide)).collect();
        local.lines.push(format!("{}\t{}\t{}\t{}\t{kind}", f.name, xs.join(", "), show(w, f.wide), show(got, f.wide)));
        local.shown.push(format!(
            "{}({}) musl {} port {} ({kind})",
            f.name,
            xs.join(", "),
            show(w, f.wide),
            show(got, f.wide)
        ));
        *local.kinds.entry(kind).or_default() += 1;
        local.differ += 1;
    }
    let mut t = tally.lock().unwrap();
    t.points += n;
    t.nan_bits += local.nan_bits;
    t.differ += local.differ;
    for (k, c) in local.kinds {
        *t.kinds.entry(k).or_default() += c;
    }
    let room = SHOWN.saturating_sub(t.shown.len());
    t.shown.extend(local.shown.into_iter().take(room));
    t.lines.extend(local.lines);
    t.errors.extend(local.errors);
    Ok(())
}

#[test]
#[ignore = "musl: needs ONSA_MUSL_SRC, a checkout of musl 1.2.6 (RF-33); run as the head of precision/musl.rs says"]
fn musl_bits() {
    let musl = env_path("ONSA_MUSL_SRC").unwrap_or_else(|| {
        panic!("ONSA_MUSL_SRC names the root of musl {MUSL_VERSION} (see the head of crates/onsa_tests/tests/precision/musl.rs)")
    });
    let count = env_number("ONSA_MUSL_POINTS", POINTS as u64) as usize;
    let seed = env_number("ONSA_MUSL_SEED", SEED);
    let threads = std::env::var("RUST_TEST_THREADS")
        .ok()
        .and_then(|t| t.parse().ok())
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()))
        .max(1);
    let names = only();
    let funcs: Vec<Func> = FUNCTIONS
        .iter()
        .flat_map(|&(table, single, double, arity)| {
            [Func { table, name: single, wide: false, arity }, Func { table, name: double, wide: true, arity }]
        })
        .filter(|f| names.as_ref().is_none_or(|n| n.iter().any(|m| m == f.name)))
        .collect();
    let dir = std::env::temp_dir().join(format!("onsa_musl_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let started = std::time::Instant::now();
    let (driver, named) = build(&musl, &dir).unwrap_or_else(|e| {
        let _ = std::fs::remove_dir_all(&dir);
        panic!("{e}")
    });
    // The jobs: (function, None for the fixed points or Some(chunk)); the
    // slowest functions first.
    let mut jobs: Vec<(usize, Option<usize>)> = Vec::new();
    let slow = |f: &Func| ["tan", "sin", "cos", "pow"].contains(&f.table);
    let mut order: Vec<usize> = (0..funcs.len()).collect();
    order.sort_by_key(|&i| !slow(&funcs[i]));
    for &i in &order {
        jobs.push((i, None));
        jobs.extend((0..count.div_ceil(CHUNK)).map(|c| (i, Some(c))));
    }
    let tallies: Vec<Mutex<Tally>> = funcs.iter().map(|_| Mutex::default()).collect();
    let next = AtomicUsize::new(0);
    let failed: Mutex<Vec<String>> = Mutex::default();
    std::thread::scope(|s| {
        for _ in 0..threads.min(jobs.len()) {
            s.spawn(|| {
                let r = with_interp(|interp, module| {
                    loop {
                        let Some(&(i, chunk)) = jobs.get(next.fetch_add(1, Ordering::SeqCst)) else { return Ok(()) };
                        let f = funcs[i];
                        let args = match chunk {
                            None => fixed_points(f)?,
                            Some(c) => random_points(f, seed, c, CHUNK.min(count - c * CHUNK)),
                        };
                        if chunk.is_none() {
                            tallies[i].lock().unwrap().fixed = args.len() / f.arity;
                        }
                        compare(interp, module, &driver, f, &args, &tallies[i])?;
                    }
                });
                if let Err(e) = r {
                    failed.lock().unwrap().push(e);
                    next.store(jobs.len(), Ordering::SeqCst);
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(&dir);
    let failed = failed.into_inner().unwrap();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    let mut report = vec![format!(
        "musl_bits: {named}; seed {seed}, {count} random points a function, {threads} threads, {:.0} s",
        started.elapsed().as_secs_f64()
    )];
    let (mut differ, mut lines, mut errors) = (0, vec![], vec![]);
    for (f, t) in funcs.iter().zip(tallies) {
        let t = t.into_inner().unwrap();
        let kinds: Vec<String> = t.kinds.iter().map(|(k, c)| format!("{c} {k}")).collect();
        report.push(format!(
            "  {}: {} points ({} of the tables and Annex F), {} differ{}, {} NaN of other bits, {} failures",
            f.name,
            t.points,
            t.fixed,
            t.differ,
            if kinds.is_empty() { String::new() } else { format!(" ({})", kinds.join(", ")) },
            t.nan_bits,
            t.errors.len()
        ));
        report.extend(t.shown.iter().map(|l| format!("    {l}")));
        report.extend(t.errors.iter().take(SHOWN).map(|l| format!("    {l}")));
        differ += t.differ;
        lines.extend(t.lines);
        errors.extend(t.errors);
    }
    let report = report.join("\n");
    println!("{report}");
    if let Some(path) = env_path("ONSA_MUSL_REPORT") {
        let mut text = String::from("function\targuments\tmusl\tport\thow\n");
        for l in &lines {
            text += l;
            text.push('\n');
        }
        std::fs::write(&path, text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    }
    assert!(differ == 0 && errors.is_empty(), "the port differs from musl {MUSL_VERSION}:\n{report}");
}

#[test]
fn the_alltypes_of_mkalltypes() {
    let got =
        alltypes("TYPEDEF unsigned long size_t;\nSTRUCT iovec { void *iov_base; size_t iov_len; };\n#define X 1\n")
            .unwrap();
    assert_eq!(
        got,
        "#if defined(__NEED_size_t) && !defined(__DEFINED_size_t)\ntypedef unsigned long size_t;\n#define __DEFINED_size_t\n#endif\n\n\
         #if defined(__NEED_struct_iovec) && !defined(__DEFINED_struct_iovec)\nstruct iovec { void *iov_base; size_t iov_len; };\n\
         #define __DEFINED_struct_iovec\n#endif\n\n#define X 1\n"
    );
    assert!(alltypes("TYPEDEF int;\n").is_err());
}

#[test]
fn random_points_are_fixed_by_the_seed() {
    for &(table, single, double, arity) in &FUNCTIONS {
        for (name, wide) in [(single, false), (double, true)] {
            let f = Func { table, name, wide, arity };
            let a = random_points(f, SEED, 3, 500);
            assert_eq!(a, random_points(f, SEED, 3, 500));
            assert_ne!(a, random_points(f, SEED, 4, 500), "{name}: another chunk");
            assert_eq!(a.len(), 500 * arity);
            if !wide {
                assert!(a.iter().all(|&b| b <= u32::MAX as u64), "{name}: F32 bits");
            }
            let finite = a.iter().filter(|&&b| !is_nan(b, wide) && !is_inf(b, wide)).count();
            assert!(finite > a.len() * 3 / 4, "{name}: mostly finite points, {finite} of {}", a.len());
        }
    }
    let w = false;
    assert_eq!(nudge(w, 1.0f32.to_bits() as u64, 1), 1.0f32.to_bits() as u64 + 1);
    assert_eq!(nudge(w, 0x8000_0001, -3), 0x8000_0000, "not past a zero");
    assert!(subnormal(log_uniform(true, &mut Rng(1), -1074, -1074, false), true));
}
