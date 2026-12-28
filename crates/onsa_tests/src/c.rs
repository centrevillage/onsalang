//! The checks of the generated C (Q-07, W1-06, plan D-16 6): the C
//! compilers and their settings, as one table ([`ITEMS`]), and the compile
//! steps they share.
//!
//! Each row is a gate item (`tools/gate_steps.py`) that `onsa_cases --c
//! <item>` runs over every build of the cases ([`crate::ccheck`]):
//!
//! ```text
//! c-clang          clang   -Wall -Wextra -Werror -pedantic, the target's flags; conformance
//! c-gcc            gcc-15  the same; each build compiled (not run) at -O0 too
//! c-sanitize       clang   as c-clang with ASan and UBSan; conformance under the sanitizers
//! c-x86            clang   as c-clang with -arch x86_64; conformance under Rosetta
//! c-header         the public headers alone in C11 (clang, gcc-15)
//! c-header-strict  the public headers alone in C99 (clang, gcc-15) and C++11 (clang++, g++-15)
//! ```
//!
//! A check that waits for a later work is split so that a new error never
//! hides behind the known one: the item that runs every warning (`-strict`)
//! is the one the pending list holds as a whole; its pair switches off only
//! the warnings of the known causes, one table each (the `off` of the row),
//! and is never pending. W2-09 removed the last such table (`GCC_KNOWN_OFF`:
//! the STDC pragma and the `-Wtype-limits` of the runtime, R-67, S-54) and,
//! with it, `c-gcc-strict`, which had become the same check as `c-gcc`.
//! (`c-header-strict` is not such a pair: it checks other standards.)
//!
//! One warning is sorted, not switched off: gcc's `-Wmaybe-uninitialized`
//! is left a warning (a toolchain that [`Toolchain::sorts`]) and each is
//! judged ([`sort`]): known false positives on a payload (R-564) or an
//! early local (R-684) are counted, any other fails.
//!
//! A compiler that is not on the PATH fails the item: nothing is skipped
//! silently (R-113 3).
//!
//! No run may end by a signal (a crash report on macOS): the conformance
//! driver turns a panic of the generated code into exit code
//! [`PANIC_EXIT`] through `ONSA_PANIC_HANDLER` (the trap is never reached),
//! catches the fatal signals into [`SIGNAL_EXIT`] on an alternate stack, and
//! the sanitizers stop with an exit code ([`sanitizer_env`]), never by `abort`.

use std::collections::BTreeMap;
use std::io::{Read as _, Write as _};
use std::path::Path;
use std::process::{Command, ExitStatus, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

/// The warnings every compile of generated C uses (spec §13.4: no warning
/// under `-Wall -Wextra -pedantic`, so a host may build with `-Werror`).
pub const WARNINGS: &[&str] = &["-Wall", "-Wextra", "-Werror", "-pedantic"];

/// The flags of a compile outside a target's settings (the end-to-end tests):
/// the host target's flags (spec §13.4) and [`WARNINGS`].
pub const CFLAGS: &[&str] =
    &["-std=c11", "-ffp-contract=off", "-fno-fast-math", "-Wall", "-Wextra", "-Werror", "-pedantic"];

/// The exit code of the conformance driver when `init` or `process` returns
/// an error (other than a panic, which never returns).
pub const API_ERROR_EXIT: i32 = 3;
/// The exit code of a driver when it cannot read its input (`onsa_driver_need`).
pub const INPUT_EXIT: i32 = 4;
/// The exit code of the conformance driver when it cannot install its signal handlers.
pub const SETUP_EXIT: i32 = 5;
/// The exit code of the conformance driver when the generated code panics.
pub const PANIC_EXIT: i32 = 75;
/// The exit code of the conformance driver on a fatal signal.
pub const SIGNAL_EXIT: i32 = 76;
/// The exit code of the sanitizers (ASan and UBSan share the runtime, so one code).
pub const SANITIZER_EXIT: i32 = 86;
/// The exit code of a driver that cannot write its standard output (`onsa_driver_write`).
pub const OUTPUT_EXIT: i32 = 8;
/// The exit code of a driver called with the wrong arguments (the host steps, [`crate::host`]; the
/// vectors, [`crate::vectors`]: a function number it does not have).
pub const ARGS_EXIT: i32 = 6;
/// The exit code of the host-steps driver when `panic = "reset"` calls the firmware's hook.
pub const RESET_HOOK_EXIT: i32 = 77;
/// How long one run of a driver program may take.
pub const RUN_TIMEOUT: Duration = Duration::from_secs(60);
/// Defined when a driver runs under the sanitizers ([`Runner::Sanitized`]): it
/// leaves the signals to them.
pub const SANITIZED_DEFINE: &str = "ONSA_DRIVER_SANITIZED";

/// The start of a driver program of the generated C, shared by the
/// conformance harness, the host steps and the vectors: the headers, a fatal
/// signal turned into [`SIGNAL_EXIT`] on its own stack (a stack overflow too;
/// never a crash report), and the input and output of every driver:
/// `onsa_driver_need(p, n)` reads `n` bytes of the standard input or exits
/// with [`INPUT_EXIT`], `onsa_driver_write(p, n)` writes `n` bytes to the
/// standard output or exits with [`OUTPUT_EXIT`].
pub fn driver_preamble(headers: &[&str]) -> String {
    let mut d = String::from("#define _XOPEN_SOURCE 700\n");
    // sigaction and sigaltstack are POSIX (XSI), outside ISO C.
    for h in headers {
        d.push_str(&format!("#include \"{h}\"\n"));
    }
    d.push_str("#include <signal.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\n");
    d.push_str(&format!(
        "#ifndef {SANITIZED_DEFINE}\n\
         static void onsa_driver_signal(int sig) {{ (void)sig; _Exit({SIGNAL_EXIT}); }}\n\
         static char onsa_driver_altstack[65536];\n\
         static int onsa_driver_signals(void) {{\n  \
         stack_t ss;\n  memset(&ss, 0, sizeof ss);\n  ss.ss_sp = onsa_driver_altstack;\n  \
         ss.ss_size = sizeof onsa_driver_altstack;\n  if (sigaltstack(&ss, NULL) != 0) return 0;\n  \
         struct sigaction sa;\n  memset(&sa, 0, sizeof sa);\n  sa.sa_handler = onsa_driver_signal;\n  \
         sigemptyset(&sa.sa_mask);\n  sa.sa_flags = SA_ONSTACK;\n  \
         const int sigs[] = {{ SIGSEGV, SIGILL, SIGFPE, SIGABRT, SIGBUS, SIGTRAP }};\n  \
         for (size_t i = 0; i < sizeof sigs / sizeof sigs[0]; i++)\n    \
         if (sigaction(sigs[i], &sa, NULL) != 0) return 0;\n  return 1;\n}}\n\
         #else\n\
         static int onsa_driver_signals(void) {{ return 1; }}\n\
         #endif\n"
    ));
    d.push_str(&format!(
        "void onsa_driver_need(void* p, size_t n);\n\
         void onsa_driver_need(void* p, size_t n) {{ if (n > 0 && fread(p, 1, n, stdin) != n) _Exit({INPUT_EXIT}); }}\n\
         void onsa_driver_write(const void* p, size_t n);\n\
         void onsa_driver_write(const void* p, size_t n) {{ if (n > 0 && fwrite(p, 1, n, stdout) != n) _Exit({OUTPUT_EXIT}); }}\n"
    ));
    d
}

/// Compile the C of the build `out` (written into `dir`) with a driver program
/// `driver` (written as `dir/<driver_file>`) into `dir/run`: the toolchain's
/// compiler and flags over the target's ([`command`]), `extra`, the driver's
/// panic handler as `ONSA_PANIC_HANDLER`, and [`SANITIZED_DEFINE`] when the
/// toolchain runs under the sanitizers (they take the signals). The one
/// compile of the conformance harness, the host steps and the vectors.
/// With `sorted`, the warnings [`sort`] sorts go there; without, none is.
#[allow(clippy::too_many_arguments)]
pub fn compile_driver(
    t: &Toolchain,
    out: &onsa_driver::BuildOutput,
    dir: &Path,
    driver_file: &str,
    driver: &str,
    panic_handler: &str,
    extra: &[&str],
    sorted: Option<&mut Vec<String>>,
) -> Result<std::path::PathBuf, String> {
    write_files(dir, &out.files)?;
    let sources: Vec<_> = sources(out)?.iter().map(|s| dir.join(s)).collect();
    link(t, out, (dir, &sources), (dir, driver_file, driver), (panic_handler, extra), sorted)
}

/// [`compile_driver`], or the program an earlier compile of the same texts made (target/host_programs, X-38): the name of
/// a kept program is the hash of the compiler's version, its command, the files of the build and the driver, all it
/// reads but the system's headers. Only a compile with no message keeps one; the program is run every time.
pub fn compile_driver_kept(
    t: &Toolchain,
    out: &onsa_driver::BuildOutput,
    dir: &Path,
    driver_file: &str,
    driver: &str,
    panic_handler: &str,
) -> Result<std::path::PathBuf, String> {
    use std::hash::{DefaultHasher, Hash as _, Hasher as _};
    let command = driver_command(t, out, Path::new("."), panic_handler, &[]);
    let key = |salt: u8| {
        let mut h = DefaultHasher::new();
        (salt, require(t.cc), format!("{command:?}"), &out.files, driver_file, driver).hash(&mut h);
        h.finish()
    };
    let kept = crate::case::repo_root().join("target/host_programs");
    let at = kept.join(format!("{:016x}{:016x}", key(0), key(1)));
    let exe = dir.join("run");
    std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    // A link and never a copy: a program this process has open to write while another test starts one of its own cannot run
    // ("text file busy").
    if std::fs::hard_link(&at, &exe).is_ok() {
        return Ok(exe);
    }
    let exe = compile_driver(t, out, dir, driver_file, driver, panic_handler, &[], None)?;
    // The link is made whole or not at all; a failure to keep the program costs a compile.
    let _ = std::fs::create_dir_all(&kept).and_then(|()| std::fs::hard_link(&exe, &at));
    Ok(exe)
}

/// Compile the C sources of the build `out` (written into `dir`) to objects once, as [`compile_driver`]
/// would with `panic_handler` and no `extra`: the driver of each flow is linked with them ([`link`]).
pub fn compile_package(
    t: &Toolchain,
    out: &onsa_driver::BuildOutput,
    dir: &Path,
    panic_handler: &str,
    sorted: &mut Vec<String>,
) -> Result<Vec<std::path::PathBuf>, String> {
    write_files(dir, &out.files)?;
    let compile = |s: &str| {
        let o = dir.join(format!("{s}.o"));
        let mut cmd = driver_command(t, out, dir, panic_handler, &[]);
        cmd.arg("-c").arg(dir.join(s)).arg("-o").arg(&o);
        compile_sorted(cmd, &format!("{} -c {s}", t.cc), t, Some(&mut *sorted)).map(|()| o)
    };
    sources(out)?.into_iter().map(compile).collect()
}

/// The compile command of a driver before its inputs: the toolchain over the target's flags with the
/// headers of `include`, `extra`, the panic handler, and [`SANITIZED_DEFINE`] under the sanitizers.
fn driver_command(
    t: &Toolchain,
    out: &onsa_driver::BuildOutput,
    include: &Path,
    panic: &str,
    extra: &[&str],
) -> Command {
    let mut cmd = command(t, &out.settings.platform.cflags, include);
    cmd.args(extra).arg(format!("-DONSA_PANIC_HANDLER={panic}"));
    if t.runner == Runner::Sanitized {
        cmd.arg(format!("-D{SANITIZED_DEFINE}"));
    }
    cmd
}

/// Write the driver as `dir/<driver_file>` and compile it with `inputs` (the package's sources or the
/// objects of [`compile_package`], its headers in `include`) into `dir/run`, as [`compile_driver`].
pub fn link(
    t: &Toolchain,
    out: &onsa_driver::BuildOutput,
    (include, inputs): (&Path, &[std::path::PathBuf]),
    (dir, driver_file, driver): (&Path, &str, &str),
    (panic_handler, extra): (&str, &[&str]),
    sorted: Option<&mut Vec<String>>,
) -> Result<std::path::PathBuf, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    let d = dir.join(driver_file);
    std::fs::write(&d, driver).map_err(|e| format!("cannot write {}: {e}", d.display()))?;
    let exe = dir.join("run");
    let mut cmd = driver_command(t, out, include, panic_handler, extra);
    cmd.args(inputs).arg(&d).arg("-o").arg(&exe).arg("-lm");
    compile_sorted(cmd, &format!("{} ({driver_file})", t.cc), t, sorted)?;
    Ok(exe)
}

/// Run a compile; with `sorted`, the warnings [`sort`] sorts go there, each with `what`.
fn compile_sorted(mut cmd: Command, what: &str, t: &Toolchain, sorted: Option<&mut Vec<String>>) -> Result<(), String> {
    match sorted {
        Some(s) if t.sorts => {
            let report = run(cmd.arg(SORT_FLAG), what)?;
            s.extend(sort(&report).map_err(|e| format!("{what}: {e}"))?.into_iter().map(|at| format!("{what}: {at}")));
            Ok(())
        }
        _ => compile(&mut cmd, what),
    }
}

/// The kinds of scratch directories of this crate (the drivers' runs, and
/// its tests: `onsa_test`), by the prefix of their names:
/// `<kind>_<pid>_<n>[_<tag>]` ([`scratch_dir`]). The one table the makers and
/// [`remove_stale_scratch`] read. The tests of other crates (`onsa_cli`'s)
/// make their own directories, outside it.
pub const SCRATCH_KINDS: &[&str] = &["onsa_ccheck", "onsa_host", "onsa_vectors_c", "onsa_test"];

/// A new scratch directory of `kind` (one of [`SCRATCH_KINDS`]) for this
/// process, `tag` naming it for a reader. The first call of a process first
/// removes the directories a process that no longer runs left behind (a run
/// killed before it cleaned up), unless [`crate::ccheck::KEEP`] is set.
pub fn scratch_dir(kind: &str, tag: &str) -> std::path::PathBuf {
    assert!(SCRATCH_KINDS.contains(&kind), "`{kind}` is not a kind of scratch directory (SCRATCH_KINDS)");
    static CLEAN: std::sync::Once = std::sync::Once::new();
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let temp = std::env::temp_dir();
    if std::env::var_os(crate::ccheck::KEEP).is_none() {
        CLEAN.call_once(|| {
            remove_stale_scratch(&temp, pid_alive);
        });
    }
    let n = RUNS.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let tag = if tag.is_empty() { String::new() } else { format!("_{tag}") };
    temp.join(format!("{kind}_{}_{n}{tag}", std::process::id()))
}

/// The file that marks a scratch directory kept for a person to read
/// ([`keep_or_remove`]): [`remove_stale_scratch`] never removes it.
pub const KEEP_MARK: &str = ".keep";

/// At the end of a run: remove the scratch directory `dir`, or, when
/// [`crate::ccheck::KEEP`] is set, keep it with [`KEEP_MARK`] in it and give
/// the note that says where (`what` the files are). The one end of the
/// drivers' scratch directories.
pub fn keep_or_remove(dir: &Path, what: &str) -> Option<String> {
    let keep = crate::ccheck::KEEP;
    if std::env::var_os(keep).is_some() {
        let marked = std::fs::create_dir_all(dir).and_then(|()| std::fs::write(dir.join(KEEP_MARK), ""));
        Some(match marked {
            Ok(()) => format!("{keep} is set: {what} are kept in {}", dir.display()),
            Err(e) => format!("{keep} is set: {what} are in {}, but it cannot be marked kept ({e})", dir.display()),
        })
    } else {
        let _ = std::fs::remove_dir_all(dir);
        None
    }
}

/// Remove the scratch directories in `temp` of a kind of [`SCRATCH_KINDS`]
/// whose process is not `alive`; the removed ones. Only those: a name of
/// another form, of a process that may run, or a directory kept for a
/// person ([`KEEP_MARK`]) stays.
pub fn remove_stale_scratch(temp: &Path, alive: impl Fn(u32) -> bool) -> Vec<std::path::PathBuf> {
    let mut removed = Vec::new();
    let Ok(entries) = std::fs::read_dir(temp) else { return removed };
    for e in entries.flatten() {
        let name = e.file_name().to_string_lossy().into_owned();
        let pid = SCRATCH_KINDS.iter().find_map(|k| {
            let rest = name.strip_prefix(k)?.strip_prefix('_')?;
            let mut parts = rest.split('_');
            let pid: u32 = parts.next()?.parse().ok()?;
            parts.next()?.parse::<u64>().ok()?;
            Some(pid)
        });
        let Some(pid) = pid else { continue };
        let kept = e.path().join(KEEP_MARK).exists();
        if pid != std::process::id()
            && e.path().is_dir()
            && !kept
            && !alive(pid)
            && std::fs::remove_dir_all(e.path()).is_ok()
        {
            removed.push(e.path());
        }
    }
    removed
}

/// Whether the process `pid` may run (`kill -0`): only "no such process" says it does not.
pub fn pid_alive(pid: u32) -> bool {
    match Command::new("kill").args(["-0", &pid.to_string()]).output() {
        Ok(o) if o.status.success() => true,
        Ok(o) => !String::from_utf8_lossy(&o.stderr).contains("No such process"),
        Err(_) => true,
    }
}

/// A driver program that ended (or was stopped).
#[derive(Debug)]
pub struct Finished {
    /// `None`: it ran longer than the timeout and was killed (SIGKILL: no crash report).
    pub status: Option<ExitStatus>,
    pub stdout: Vec<u8>,
    pub stderr: String,
}

/// Run a driver program with `args` and `input` on its standard input, within
/// `timeout`, the way `runner` says.
pub fn run_program(
    exe: &Path,
    args: &[String],
    runner: Runner,
    input: Vec<u8>,
    timeout: Duration,
) -> Result<Finished, String> {
    let mut cmd = match runner {
        Runner::Rosetta => {
            let mut c = Command::new("arch");
            c.arg("-x86_64").arg(exe);
            c
        }
        _ => Command::new(exe),
    };
    cmd.args(args);
    if runner == Runner::Sanitized {
        cmd.envs(sanitizer_env());
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {}: {e}", exe.display()))?;
    let mut stdin = child.stdin.take().expect("piped stdin");
    let writer = std::thread::spawn(move || stdin.write_all(&input));
    let mut stdout = child.stdout.take().expect("piped stdout");
    let reader = std::thread::spawn(move || {
        let mut b = Vec::new();
        stdout.read_to_end(&mut b).map(|_| b)
    });
    let mut stderr = child.stderr.take().expect("piped stderr");
    let err_reader = std::thread::spawn(move || {
        let mut b = Vec::new();
        stderr.read_to_end(&mut b).map(|_| b)
    });
    let start = Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            break Some(s);
        }
        if start.elapsed() > timeout {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        // Conformance runs a short process for each division of each stimulus.
        std::thread::sleep(Duration::from_millis(1));
    };
    // A program that stops reading early closes the pipe: not an error of the run.
    let _ = writer.join();
    let stdout = reader
        .join()
        .map_err(|_| "the reader of the program's stdout failed".to_string())?
        .map_err(|e| format!("cannot read the program's stdout: {e}"))?;
    let stderr = err_reader
        .join()
        .map_err(|_| "the reader of the program's stderr failed".to_string())?
        .map_err(|e| format!("cannot read the program's stderr: {e}"))?;
    let stderr = String::from_utf8_lossy(&stderr).trim_end().to_string();
    Ok(Finished { status, stdout, stderr })
}

/// The driver programs, each with the exit codes it returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DriverKind {
    /// The conformance harness ([`crate::conformance`]).
    Conformance,
    /// The host steps ([`crate::host`]).
    Host,
    /// The test vectors ([`crate::vectors`]).
    Vectors,
}

/// What an exit code of a driver program of `kind` means (the codes of
/// [`driver_preamble`], the driver's own, the sanitizers'); `None` for a
/// code that driver does not return.
pub fn exit_meaning(kind: DriverKind, code: i32) -> Option<&'static str> {
    use DriverKind::{Conformance, Host, Vectors};
    Some(match (kind, code) {
        (_, INPUT_EXIT) => "the program could not read its input",
        (_, SETUP_EXIT) => "the program could not install its signal handlers",
        (_, SIGNAL_EXIT) => "a fatal signal (caught)",
        (_, SANITIZER_EXIT) => "a sanitizer (ASan or UBSan) reported an error",
        (Conformance, API_ERROR_EXIT) => "`init` or `process` returned an error",
        (Conformance, PANIC_EXIT) => "the generated code panicked",
        (_, OUTPUT_EXIT) => "the program could not write its output",
        (Host | Vectors, ARGS_EXIT) => "the program was called with wrong arguments",
        (Host, RESET_HOOK_EXIT) => "the reset hook was called (`panic = \"reset\"`)",
        _ => return None,
    })
}

/// The environment of a sanitized run: the sanitizers report and exit with
/// [`SANITIZER_EXIT`]; they never `abort` (macOS writes a crash report for a
/// process that ends by a signal).
pub fn sanitizer_env() -> Vec<(&'static str, String)> {
    vec![
        (
            "ASAN_OPTIONS",
            format!(
                "abort_on_error=0:exitcode={SANITIZER_EXIT}:halt_on_error=1:detect_leaks=0:handle_abort=1:\
                 handle_sigill=1:handle_sigtrap=1:handle_segv=1:handle_sigbus=1:handle_sigfpe=1"
            ),
        ),
        ("UBSAN_OPTIONS", format!("halt_on_error=1:abort_on_error=0:exitcode={SANITIZER_EXIT}:print_stacktrace=1")),
    ]
}

/// How a conformance program runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Runner {
    /// Directly.
    Native,
    /// Directly, with [`sanitizer_env`]; the driver leaves the signals to the sanitizers.
    Sanitized,
    /// Under Rosetta (`arch -x86_64`): another 64-bit architecture on this machine.
    Rosetta,
}

/// A compiler and the flags it adds to the target's.
#[derive(Debug, Clone, Copy)]
pub struct Toolchain {
    pub cc: &'static str,
    /// After the target's flags and [`WARNINGS`].
    pub flags: &'static [&'static str],
    /// Warnings switched off for a known cause that a later work removes (last:
    /// they win); a row with them has a `-strict` pair without them.
    pub off: &'static [&'static str],
    /// More optimization levels each build is compiled at (compile only, no
    /// run), after the target's level: the last `-O` of a command wins
    /// (§13.4: no warning at any level).
    pub levels: &'static [&'static str],
    pub runner: Runner,
    /// gcc's `-Wmaybe-uninitialized` is left a warning and sorted ([`sort`], R-564).
    pub sorts: bool,
}

/// One compiler of the header check.
#[derive(Debug, Clone, Copy)]
pub struct HeaderCompiler {
    /// The name in the case IDs (`c99-gcc-15`).
    pub label: &'static str,
    pub cc: &'static str,
    pub flags: &'static [&'static str],
    /// Warnings switched off for a known cause, as [`Toolchain::off`].
    pub off: &'static [&'static str],
    /// The extension of the file that includes the headers (`c`, `cpp`).
    pub ext: &'static str,
}

#[derive(Debug, Clone, Copy)]
pub enum Check {
    /// Compile the C of every build; run the conformance of the builds that declare it.
    Unit(Toolchain),
    /// Compile the public headers of every build alone, with each compiler.
    Headers(&'static [HeaderCompiler]),
}

/// A gate item of the C checks.
#[derive(Debug, Clone, Copy)]
pub struct Item {
    pub name: &'static str,
    pub check: Check,
}

impl Item {
    /// The programs the item needs on the PATH.
    pub fn programs(&self) -> Vec<&'static str> {
        let mut v: Vec<&'static str> = match self.check {
            Check::Unit(t) => vec![t.cc],
            Check::Headers(cs) => cs.iter().map(|c| c.cc).collect(),
        };
        if matches!(self.check, Check::Unit(Toolchain { runner: Runner::Rosetta, .. })) {
            v.push("arch");
        }
        v.dedup();
        v
    }

    /// Why the item cannot run on this machine (a program missing, no way to
    /// run x86_64 code): errors of the item, never of a case.
    pub fn cannot_run(&self) -> Vec<String> {
        self.check_programs(&mut Vec::new())
    }

    /// Keep the first line of each compiler's --version in the item report (§13.4).
    pub(crate) fn check_programs(&self, notes: &mut Vec<String>) -> Vec<String> {
        let mut errors = Vec::new();
        for p in self.programs() {
            match require(p) {
                Ok(version) if p != "arch" => notes.push(format!("{p}: {version}")),
                Ok(_) => {}
                Err(e) => errors.push(e),
            }
        }
        if errors.is_empty() && matches!(self.check, Check::Unit(Toolchain { runner: Runner::Rosetta, .. })) {
            errors.extend(require_x86_64().err());
        }
        errors
    }
}

/// Whether this machine runs x86_64 code (Rosetta on Apple silicon):
/// `arch -x86_64 /usr/bin/true`.
pub fn require_x86_64() -> Result<(), String> {
    match Command::new("arch").args(["-x86_64", "/usr/bin/true"]).output() {
        Ok(o) if o.status.success() => Ok(()),
        Ok(o) => Err(format!(
            "`arch -x86_64 /usr/bin/true` failed ({}): {}; c-x86 needs Rosetta",
            o.status,
            String::from_utf8_lossy(&o.stderr).trim()
        )),
        Err(e) => Err(format!("cannot run `arch -x86_64 /usr/bin/true`: {e}; c-x86 needs Rosetta")),
    }
}

/// The lines of a report need the line tables alone: with `-g`, clang takes a
/// minute for the 254 nested checked additions of `expr_forms_c` (R-625).
pub const SANITIZE: &[&str] = &[
    "-fsanitize=address,undefined",
    "-fno-sanitize-recover=all",
    "-fno-omit-frame-pointer",
    "-gline-tables-only",
    "-O1",
];

const HEADER_C11: &[&str] = &["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-fsyntax-only"];
const HEADER_C99: &[&str] = &["-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-fsyntax-only"];
const HEADER_CXX11: &[&str] = &["-std=c++11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-fsyntax-only"];

const fn unit(
    cc: &'static str,
    flags: &'static [&'static str],
    off: &'static [&'static str],
    levels: &'static [&'static str],
    runner: Runner,
) -> Check {
    Check::Unit(Toolchain { cc, flags, off, levels, runner, sorts: false })
}

const fn header(
    label: &'static str,
    cc: &'static str,
    flags: &'static [&'static str],
    off: &'static [&'static str],
    ext: &'static str,
) -> HeaderCompiler {
    HeaderCompiler { label, cc, flags, off, ext }
}

/// The C checks, one gate item each (Q-07).
pub const ITEMS: &[Item] = &[
    Item { name: "c-clang", check: unit("clang", &[], &[], &[], Runner::Native) },
    Item {
        name: "c-gcc",
        check: Check::Unit(Toolchain {
            cc: "gcc-15",
            flags: &[],
            off: &[],
            levels: &["-O0"],
            runner: Runner::Native,
            sorts: true,
        }),
    },
    Item { name: "c-sanitize", check: unit("clang", SANITIZE, &[], &[], Runner::Sanitized) },
    Item { name: "c-x86", check: unit("clang", &["-arch", "x86_64"], &[], &[], Runner::Rosetta) },
    Item {
        name: "c-header",
        check: Check::Headers(&[
            header("c11-clang", "clang", HEADER_C11, &[], "c"),
            header("c11-gcc-15", "gcc-15", HEADER_C11, &[], "c"),
        ]),
    },
    Item {
        name: "c-header-strict",
        check: Check::Headers(&[
            header("c99-clang", "clang", HEADER_C99, &[], "c"),
            header("c99-gcc-15", "gcc-15", HEADER_C99, &[], "c"),
            header("c++11-clang++", "clang++", HEADER_CXX11, &[], "cpp"),
            header("c++11-g++-15", "g++-15", HEADER_CXX11, &[], "cpp"),
        ]),
    },
];

pub fn item(name: &str) -> Option<&'static Item> {
    ITEMS.iter().find(|i| i.name == name)
}

/// The first line of `<program> --version`, or why it could not run.
pub fn require(program: &str) -> Result<String, String> {
    // Once a process: the case runner asks before each target with host steps.
    static ASKED: Mutex<BTreeMap<String, Result<String, String>>> = Mutex::new(BTreeMap::new());
    let mut asked = ASKED.lock().unwrap_or_else(|e| e.into_inner());
    asked.entry(program.into()).or_insert_with(|| ask(program)).clone()
}

fn ask(program: &str) -> Result<String, String> {
    // `arch` takes no `--version`; alone, it prints the machine's architecture.
    let args: &[&str] = if program == "arch" { &[] } else { &["--version"] };
    match Command::new(program).args(args).output() {
        Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout)
            .lines()
            .next()
            .map(str::to_owned)
            .ok_or_else(|| format!("`{program} {}` produced no output", args.join(" "))),
        Ok(o) => Err(format!(
            "`{program} {}` failed ({}): {}",
            args.join(" "),
            o.status,
            String::from_utf8_lossy(&o.stderr).trim()
        )),
        Err(e) => Err(format!("`{program}` is not on the PATH ({e}); the C checks need it (Q-07)")),
    }
}

/// The package source and, for a plugin, its wrapper.
pub(crate) fn sources(out: &onsa_driver::BuildOutput) -> Result<Vec<&str>, String> {
    let names: Vec<_> = out.files.iter().map(|f| f.0.as_str()).filter(|n| n.ends_with(".c")).collect();
    if names.is_empty() {
        return Err("the build wrote no C source".into());
    }
    if out.settings.kind == "clap" && !names.contains(&"onsa__clap.c") {
        return Err("the CLAP build wrote no onsa__clap.c".into());
    }
    Ok(names)
}

/// Write the files of a build into `dir`.
pub fn write_files(dir: &Path, files: &[(String, String)]) -> Result<(), String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    for (name, text) in files {
        if let Some((subdir, _)) = name.rsplit_once('/') {
            std::fs::create_dir_all(dir.join(subdir)).map_err(|e| format!("cannot create {subdir}: {e}"))?;
        }
        std::fs::write(dir.join(name), text).map_err(|e| format!("cannot write {name}: {e}"))?;
    }
    Ok(())
}

/// Run a compiler; its diagnostics when it fails.
pub fn compile(cmd: &mut Command, what: &str) -> Result<(), String> {
    run(cmd, what).map(drop)
}

/// Run a compiler; its report when it passes, its diagnostics when it fails.
fn run(cmd: &mut Command, what: &str) -> Result<String, String> {
    let out = cmd.output().map_err(|e| format!("cannot run the compiler for {what}: {e}"))?;
    let report = String::from_utf8_lossy(&out.stderr).into_owned();
    if !out.status.success() {
        return Err(format!("{what} failed ({}):\n{}", out.status, head(&report)));
    }
    Ok(report)
}

/// Leaves gcc's `-Wmaybe-uninitialized` a warning under `-Werror`, for [`sort`].
const SORT_FLAG: &str = "-Wno-error=maybe-uninitialized";

/// The warnings of `report`, of a compile that passed with [`SORT_FLAG`]
/// (`-Werror` left those of it alone), each known false positive of gcc
/// (R-564 or [R-684](early)) as `<file>:<line>:<col>`; another warning fails.
///
/// R-564: gcc's `-Wmaybe-uninitialized` at the variable that the
/// statement at its position writes, `<name> = <base>.u.v_<V>.f<n>;` (of
/// `T <name> = …;` too), whose value is one read of a payload as the C
/// backend writes it (`payload_access`; the C of an enum is its `tag` and
/// its union `u`), in a C file that declares no other `u` (`T u;`: a field
/// `u` of a struct would read the same). gcc does not tie the union to the
/// tag, and warns of a path where the variant read was not made. None is
/// read: the backend reads a payload only where Core does, and lowering
/// reads one only under a test of its tag (the arm of a `Switch` on it, or
/// right of `tag(q) == k` under `&&`): the patterns (`lower/body/pat.rs`),
/// `?` (`lower_try`), the derived `==` and order (`lower/eq.rs`,
/// `lower/ord.rs`), `__drop` (`lower/drop.rs`) and the events of a flow
/// (`lower/flow/chain.rs`); no rule of the verifier checks it (V-11 takes
/// a read as a fact of its tag), the interpreter stops with an internal
/// error on a read of another variant (`eval_payload`). A variant made
/// writes every field of its payload (V-01: one value a field; the
/// initializer and `fill` write each).
pub fn sort(report: &str) -> Result<Vec<String>, String> {
    let mut known = Vec::new();
    let mut lines = report.lines();
    while let Some(w) = lines.find(|l| l.contains(": warning: ")) {
        match known_false(w).or_else(|| early(w, lines.clone())) {
            Some(at) => known.push(at),
            None => return Err(format!("a warning that is not R-564's or R-684's:\n{}", head(report))),
        }
    }
    Ok(known)
}

/// Of the warning line `w`, its position when it is of R-564 ([`sort`]).
fn known_false(w: &str) -> Option<String> {
    let (at, msg) = w.split_once(": warning: ")?;
    msg.ends_with("[-Wmaybe-uninitialized]").then_some(())?;
    let mut parts = at.rsplitn(3, ':');
    let (col, line, file) = (parts.next()?.parse::<usize>().ok()?, parts.next()?.parse::<usize>().ok()?, parts.next()?);
    let text = std::fs::read_to_string(file).ok()?;
    let other_u = text.match_indices(" u;").any(|(i, _)| !text[..i].ends_with('}'));
    let stmt = text.lines().nth(line.checked_sub(1)?)?.get(col.checked_sub(1)?..)?;
    let (name, value) = stmt.trim_end().strip_suffix(';')?.split_once(" = ")?;
    let (rest, n) = value.rsplit_once(".f")?;
    let (base, v) = rest.rsplit_once(".u.v_")?;
    let mut depth = 0usize;
    let lvalue = base.replace("->", ".").chars().all(|c| {
        depth = match c {
            '[' => depth + 1,
            ']' => depth.saturating_sub(1),
            _ => depth,
        };
        depth > 0 || c == ']' || c.is_ascii_alphanumeric() || "_.*()".contains(c)
    });
    let ident = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    let digits = !n.is_empty() && n.chars().all(|c| c.is_ascii_digit());
    (!other_u && ident(name) && ident(v) && digits && !base.is_empty() && lvalue).then(|| at.to_string())
}

/// R-684: in the first argument of a delay, Core's `lower/flow/hoist.rs`
/// (`work_of`) writes the early values under their branch conditions.
/// `nodes.rs` (`chosen_once`, `instance` via `keep`) uses `headed` to put
/// choices and parts in unset locals at the function head. The store after
/// the output (`phases.rs`, `end`) reuses the saved choices, so each read
/// is under the same conditions as its write. Inlining can put the warning
/// in the runtime header: use this warning's declaration note for the C file.
fn early(w: &str, notes: std::str::Lines<'_>) -> Option<String> {
    let (at, msg) = w.split_once(": warning: '")?;
    let name = msg.strip_suffix("' may be used uninitialized [-Wmaybe-uninitialized]")?;
    early_name(name).then_some(())?;
    let mut pos = at.rsplitn(3, ':');
    pos.next()?.parse::<usize>().ok()?.checked_sub(1)?;
    pos.next()?.parse::<usize>().ok()?.checked_sub(1)?;
    let mut file = pos.next()?;
    if file.ends_with(".h") {
        let note = format!(": note: '{name}' was declared here");
        let line = notes.take_while(|l| !l.contains(": warning: ")).find_map(|l| l.strip_suffix(&note))?;
        file = line.rsplitn(3, ':').nth(2)?;
    }
    file.ends_with(".c").then_some(())?;
    declared_unset(&std::fs::read_to_string(file).ok()?, name).then(|| at.to_string())
}

/// `headed` prefixes `__chosen` or a part path (sema `flow/plan/names.rs`,
/// `Namer::name`) with `__early.`. C `names.rs`: `spelling` maps dots to
/// `__`, `Scope::choose` prefixes `g` and `claim` numbers duplicates from 1.
fn early_name(name: &str) -> bool {
    let Some(path) = name.strip_prefix("g__early__") else { return false };
    let number = |s: &str| s == "0" || !s.is_empty() && !s.starts_with('0') && s.bytes().all(|b| b.is_ascii_digit());
    let base = |path: &str| {
        if path == "__chosen" {
            return true;
        }
        let Some((part, n)) = path.rsplit_once('_') else { return false };
        let Some((mut scope, kind)) = part.rsplit_once("__") else { return false };
        while let Some((outer, i)) = scope.rsplit_once("__par_") {
            if !number(i) {
                return false;
            }
            scope = outer;
        }
        let owner =
            onsa_syntax::is_module_name(scope) || scope == "_out" || scope.strip_prefix('_').is_some_and(number);
        owner && onsa_syntax::is_module_name(kind) && number(n)
    };
    base(path) || path.rsplit_once("__").is_some_and(|(p, n)| n != "0" && number(n) && base(p))
}

fn declared_unset(text: &str, name: &str) -> bool {
    let end = format!(" {name};");
    text.lines()
        .filter_map(|l| l.trim().strip_suffix(&end))
        .any(|ty| ty != "return" && !ty.is_empty() && ty.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
}

/// The lines of a compiler's report that the summary shows.
const HEAD_LINES: usize = 12;

/// The first lines of `text`, and how many more there are.
pub fn head(text: &str) -> String {
    let lines: Vec<&str> = text.trim_end().lines().collect();
    if lines.len() <= HEAD_LINES {
        return lines.join("\n");
    }
    let errors = lines.iter().filter(|l| l.contains("error:")).count();
    format!(
        "{}\n... {} more lines ({errors} lines with `error:` in all)",
        lines[..HEAD_LINES].join("\n"),
        lines.len() - HEAD_LINES
    )
}

/// The compile command of a toolchain over the target's flags.
pub fn command(t: &Toolchain, target_flags: &[String], dir: &Path) -> Command {
    let mut c = Command::new(t.cc);
    c.args(target_flags).args(WARNINGS).args(t.flags).args(t.off).arg("-I").arg(dir);
    c
}

/// Compile the C source of a build to an object in `dir` (the files must be
/// written there), at the target's level and then at each of the
/// toolchain's [`Toolchain::levels`]; the first failure, or the warnings
/// sorted ([`sort`]), each with its compile.
pub fn compile_object(
    t: &Toolchain,
    target_flags: &[String],
    dir: &Path,
    source_name: &str,
) -> Result<Vec<String>, String> {
    let mut sorted = Vec::new();
    for (mut c, what) in object_compiles(t, target_flags, dir, source_name) {
        let report = run(c.args(t.sorts.then_some(SORT_FLAG)), &what)?;
        sorted.extend(sort(&report).map_err(|e| format!("{what}: {e}"))?.into_iter().map(|at| format!("{what}: {at}")));
    }
    Ok(sorted)
}

/// The commands of [`compile_object`], each with its name in a failure
/// (`gcc-15 -O0 -c <source>` for a level).
fn object_compiles(t: &Toolchain, target_flags: &[String], dir: &Path, source_name: &str) -> Vec<(Command, String)> {
    let levels = [None].into_iter().chain(t.levels.iter().map(Some));
    levels
        .map(|level| {
            let mut c = command(t, target_flags, dir);
            c.args(level).arg("-c").arg(dir.join(source_name)).arg("-o").arg(dir.join("out.o"));
            let shown = level.map_or(String::new(), |l| format!(" {l}"));
            (c, format!("{}{shown} -c {source_name}", t.cc))
        })
        .collect()
}

/// Compile a file that includes one public header (written in `dir`) twice,
/// with one compiler: the first include checks that the header stands alone,
/// the second its include guard.
pub fn compile_header(h: &HeaderCompiler, dir: &Path, header: &str) -> Result<(), String> {
    let text = format!(
        "#include \"{header}\"\n#include \"{header}\"\nint onsa_header_check(void);\nint onsa_header_check(void) {{ return 0; }}\n"
    );
    let stem: String = header.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    let file = dir.join(format!("include_{stem}_{}.{}", h.label.replace('+', "x"), h.ext));
    std::fs::write(&file, text).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
    let mut c = Command::new(h.cc);
    c.args(h.flags).args(h.off).arg("-I").arg(dir).arg(&file);
    let what = [h.cc].iter().chain(h.flags).chain(h.off).copied().collect::<Vec<_>>().join(" ");
    compile(&mut c, &format!("{what} (`{header}` included twice)"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clock_paths_compile_with_skipped_scalars_and_indexed_arrays() {
        use onsa_backend_c::{CUnit, EmitOptions};
        use onsa_driver::{Loaded, PackageInput, Purpose, analyze_loaded, lower_evaluated};
        let src = "const Z: I32 = 0
@export pub flow treedead(x: I32 at sample) -> I32 at sample {
  if false { x / (x - 1) + (1 / Z) } else { x }
}
@export pub flow aggoff(x: I32 at sample) -> I32 at sample {
  if false { x + [1, 2 + 3][if x > 0 { 1 } else { 0 }] } else { x }
}
@export pub flow aggon(x: I32 at sample) -> I32 at sample {
  if true { x + [1, 2 + 3][if x > 0 { 1 } else { 0 }] } else { x }
}";
        let mut input = Loaded::from_input(PackageInput::single_file("t.onsa", src)).unwrap();
        let a = analyze_loaded(&mut input).unwrap();
        let m = lower_evaluated(&a, Purpose::Dump).unwrap();
        assert_eq!(m.consts.iter().filter(|c| matches!(c.outcome(), Some(onsa_core::Outcome::Skipped))).count(), 2);
        let opts = EmitOptions { package: "t".into(), prefix: Some("t_".into()), ..Default::default() };
        let unit = onsa_backend_c::emit(&m, &opts.plan(&m, Default::default(), false), &opts).unwrap();
        assert_eq!(unit.flows.len(), 3);
        assert!(unit.flows.iter().all(|api| crate::capi::params_type(api).is_none()));
        let dir = scratch_dir("onsa_test", "clock_paths");
        write_files(&dir, &unit.files(&opts)).unwrap();
        for cc in ["clang", "gcc-15"] {
            let mut cmd = Command::new(cc);
            cmd.current_dir(&dir).args(CFLAGS).arg("-c").arg(CUnit::source_name("t_", "t"));
            compile(&mut cmd, cc).unwrap();
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// The sanitizers are on, and stop with [`SANITIZER_EXIT`], never by a
    /// signal: undefined behaviour and a heap overflow, built with
    /// [`SANITIZE`] and run with [`sanitizer_env`].
    #[test]
    fn sanitizers_stop_with_their_exit_code() {
        require("clang").unwrap();
        let dir = scratch_dir("onsa_test", "sanitize");
        std::fs::create_dir_all(&dir).unwrap();
        let cases = [
            (
                "ub",
                "#include <limits.h>\nint main(int argc, char** argv) {\n  (void)argv;\n  int x = INT_MAX;\n  return x + argc > 0;\n}\n",
            ),
            (
                "heap",
                "#include <stdlib.h>\nint main(int argc, char** argv) {\n  (void)argv;\n  int* p = malloc(4 * sizeof *p);\n  \
                 if (!p) return 2;\n  p[3 + argc] = 1;\n  int r = p[0];\n  free(p);\n  return r;\n}\n",
            ),
        ];
        for (name, text) in cases {
            let src = dir.join(format!("{name}.c"));
            std::fs::write(&src, text).unwrap();
            let exe = dir.join(name);
            let mut cc = Command::new("clang");
            cc.args(["-std=c11"]).args(SANITIZE).arg(&src).arg("-o").arg(&exe);
            compile(&mut cc, name).unwrap();
            let out = Command::new(&exe).envs(sanitizer_env()).output().unwrap();
            assert_eq!(out.status.code(), Some(SANITIZER_EXIT), "{name}: {}", String::from_utf8_lossy(&out.stderr));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The scratch directories a killed run left go; others stay: another
    /// form of name, a live process, this process (W2-02/b).
    #[test]
    fn stale_scratch_directories_go() {
        let temp = std::env::temp_dir().join(format!("onsa_stale_scratch_test_{}", std::process::id()));
        let me = std::process::id();
        let names = [
            ("onsa_host_999991_0", true),
            ("onsa_vectors_c_999992_3", true),
            ("onsa_ccheck_999993_0_c-gcc", true),
            (&*format!("onsa_host_{me}_0"), false),
            ("onsa_host_test_999994_x", false),
            ("onsa_vectors_c_123_0", false),
            ("onsa_hostx_999995_0", false),
            ("onsa_host_999996", false),
            ("other_999997_0", false),
            ("onsa_vectors_c_999998_0", false),
            ("onsa_test_999999_0_vectors", true),
        ]
        .map(|(n, gone)| (n.to_string(), gone));
        for (n, _) in &names {
            std::fs::create_dir_all(temp.join(n)).unwrap();
        }
        // kept for a person by ONSA_C_KEEP: it stays (N2)
        std::fs::write(temp.join("onsa_vectors_c_999998_0").join(KEEP_MARK), "").unwrap();
        let mut removed = remove_stale_scratch(&temp, |pid| pid == 123);
        removed.sort();
        let mut want: Vec<std::path::PathBuf> = names.iter().filter(|(_, g)| *g).map(|(n, _)| temp.join(n)).collect();
        want.sort();
        assert_eq!(removed, want);
        for (n, gone) in &names {
            assert_eq!(temp.join(n).exists(), !gone, "{n}");
        }
        assert!(pid_alive(me));
        let _ = std::fs::remove_dir_all(&temp);
    }

    /// `c-gcc` compiles each build at the target's level and again at `-O0`
    /// (R-550), the `-O0` last so that it wins; the others at the target's only.
    #[test]
    fn c_gcc_compiles_at_o0_too() {
        let flags = ["-std=c11".to_string(), "-O2".to_string()];
        let of = |name: &str| match item(name).map(|i| i.check) {
            Some(Check::Unit(t)) => object_compiles(&t, &flags, Path::new("d"), "s.c"),
            _ => panic!("no unit item `{name}`"),
        };
        let gcc = of("c-gcc");
        let names: Vec<&str> = gcc.iter().map(|(_, w)| w.as_str()).collect();
        assert_eq!(names, ["gcc-15 -c s.c", "gcc-15 -O0 -c s.c"]);
        let levels = |c: &Command| -> Vec<String> {
            c.get_args().map(|a| a.to_string_lossy().into_owned()).filter(|a| a.starts_with("-O")).collect()
        };
        assert_eq!(levels(&gcc[0].0), ["-O2"]);
        assert_eq!(levels(&gcc[1].0), ["-O2", "-O0"]);
        assert!(gcc[1].0.get_args().any(|a| a == "-Werror"));
        for name in ["c-clang", "c-sanitize", "c-x86"] {
            assert_eq!(of(name).len(), 1, "{name}");
        }
    }

    /// R-564: of gcc's warnings, `-Wmaybe-uninitialized` at the variable a
    /// read of a payload is written to is sorted; another warning, one of no
    /// position, at another place, or in a C file that declares a `u` of its
    /// own (a field), fails.
    #[test]
    fn gcc_on_a_read_of_a_payload_is_sorted() {
        let dir = scratch_dir("onsa_test", "sort");
        let c = "typedef struct E { uint8_t tag; union { struct { int32_t f0; int32_t f1; } v_Ok; } u; } E;\n\
                 \x20 E x = o.u.v_Ok.f0;\n\
                 \x20 uint32_t k = (*v).u.v_T.f1;\n\
                 \x20 k = xs.a[onsa__idx(i, UINT32_C(3), \"m.onsa\", 4)].u.v_A.f2;\n\
                 \x20 uint32_t y = z;\n\
                 \x20 uint32_t s = a + o.u.v_Ok.f0;\n";
        let plain = dir.join("s.c");
        let with_u = dir.join("u.c");
        write_files(&dir, &[("s.c".into(), c.into()), ("u.c".into(), format!("struct S {{ uint32_t u; }};\n{c}"))])
            .unwrap();
        let warn = |file: &Path, at: &str, w: &str| {
            format!("{}:{at}: warning: 'o' may be used uninitialized [{w}]", file.display())
        };
        let m = "-Wmaybe-uninitialized";
        let known = [warn(&plain, "2:5", m), warn(&plain, "3:12", m), warn(&plain, "4:3", m)];
        let report = format!(
            "In function 'f':\n{}\n  2 |   E x = o.u.v_Ok.f0;\n{}\nnote: 'o' declared here\n{}\n",
            known[0], known[1], known[2]
        );
        let sorted = sort(&report).unwrap();
        assert_eq!(sorted.len(), 3, "{sorted:?}");
        assert!(sorted[0].ends_with("s.c:2:5"), "{sorted:?}");
        assert_eq!(sort("").unwrap(), Vec::<String>::new());
        let others = [
            warn(&plain, "5:12", m),                // a local that is no payload
            warn(&plain, "6:12", m),                // a payload in a sum
            warn(&plain, "2:3", m),                 // not at the variable
            warn(&plain, "2:5", "-Wuninitialized"), // another warning
            warn(&plain, "2:5", "-Wunused-variable"),
            warn(&with_u, "3:5", m),                                      // `.u` may be a field
            warn(&dir.join("none.c"), "2:5", m),                          // no file
            format!("cc1: warning: 'o' may be used uninitialized [{m}]"), // no position
        ];
        for w in others {
            let e = sort(&format!("{}\n{w}\n", known[0])).unwrap_err();
            assert!(e.contains("not R-564's") && e.contains(&w), "{w}: {e}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn gcc_on_an_early_local_is_sorted() {
        let dir = scratch_dir("onsa_test", "early");
        let file = dir.join("s.c");
        let c = "  bool g__early____chosen;\n  int32_t g__early__q__add_0__2;\n  int32_t g__early___out__lp_1;\n\
                 int32_t g__early__q__add_1 = 0;\n  return g__early__q__add_2;\n  int32_t other;\n\
                 int32_t g__early__q__add;\n  bool g__early____chosen__0;\n";
        write_files(&dir, &[("s.c".into(), c.into())]).unwrap();
        let warn = |name: &str| format!("warning: '{name}' may be used uninitialized [-Wmaybe-uninitialized]");
        let at = format!("{}:20:5", file.display());
        for name in ["g__early____chosen", "g__early__q__add_0__2", "g__early___out__lp_1"] {
            assert_eq!(sort(&format!("{at}: {}", warn(name))).unwrap(), [at.as_str()]);
        }
        let header = format!("{}:439:62", dir.join("onsa__runtime.h").display());
        let w = format!("{header}: {}", warn("g__early__q__add_0__2"));
        let note = format!("{}:2:11: note: 'g__early__q__add_0__2' was declared here", file.display());
        assert_eq!(sort(&format!("{w}\n{note}")).unwrap(), [header]);
        assert!(sort(&format!("{w}\n{at}: {}\n{note}", warn("other"))).is_err());
        for name in [
            "g__early____chosen__1",
            "g__early__q__add_1",
            "g__early__q__add_2",
            "other",
            "g__early__q__add",
            "g__early____chosen__0",
        ] {
            assert!(sort(&format!("{at}: {}", warn(name))).is_err(), "{name}");
        }
        let other = warn("g__early____chosen").replace("-Wmaybe-uninitialized", "-Wuninitialized");
        assert!(sort(&format!("{at}: {other}")).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn repeated_par_early_index_is_neither_an_early_name_nor_an_unset_declaration() {
        let index = "g__early__1";
        let c = "  for (uint32_t g__early__1 = UINT32_C(0); g__early__1 < UINT32_C(2); ++g__early__1) {";
        assert!(!early_name(index));
        assert!(!declared_unset(c, index));
    }

    /// No item switches a warning off since W2-09 (R-67, S-54): every C check
    /// runs every warning of §13.4. A row that switches one off for a known
    /// cause again needs a `-strict` pair without it (the module's doc), so
    /// that a new error never hides behind the known one.
    #[test]
    fn no_item_switches_a_warning_off() {
        for i in ITEMS {
            let offs: Vec<&[&str]> = match i.check {
                Check::Unit(t) => vec![t.off],
                Check::Headers(cs) => cs.iter().map(|h| h.off).collect(),
            };
            assert!(offs.iter().all(|o| o.is_empty()), "{} switches warnings off without a -strict pair", i.name);
        }
    }
}
