//! One host per build, restarted after an unsuccessful render.
use super::{Build, wire};
use crate::TestOptions;
use crate::build::{self, CcError};
use onsa_backend_c::{EmitOptions, INTERNAL_HEADER_NAME, RUNTIME_HEADER_NAME, test_unit};
use onsa_core::{Module, reach::FlowFp};
use onsa_diag::SourceMap;
use std::{
    fs,
    io::{self, BufReader, Read, Write},
    path::PathBuf,
    process::{Child, Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};

pub(super) const EXIT_PANIC: i32 = 75;
pub(super) const EXIT_SIGNAL: i32 = 76;
pub(super) const EXIT_TIMEOUT: i32 = 77;
/// The node does not know the exception instructions / refuses the module (a bug of the compiler).
const EXIT_OLD_NODE: i32 = 78;
const EXIT_BAD_MODULE: i32 = 79;
pub(super) const TIMEOUT_SECONDS: u32 = 60;

pub(super) struct Host {
    dir: PathBuf,
    child: Option<Child>,
    pub flows: Vec<usize>,
    pub kind: Build,
    pub fp_ftz: bool,
}

impl Drop for Host {
    fn drop(&mut self) {
        if let Some(child) = &mut self.child {
            let _ = child.kill();
            let _ = child.wait();
        }
        let _ = fs::remove_dir_all(&self.dir);
    }
}

impl Host {
    fn new(flows: Vec<usize>, kind: Build, fp_ftz: bool) -> Result<Self, CcError> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let tmp = std::path::absolute(std::env::temp_dir())
            .map_err(|e| CcError::Environment(format!("cannot resolve temporary directory: {e}")))?;
        let dir = loop {
            let name = format!("onsa-test-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
            let dir = tmp.join(name);
            match fs::create_dir(&dir) {
                Ok(()) => break dir,
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(CcError::Environment(format!("cannot create {}: {e}", dir.display()))),
            }
        };
        Ok(Self { dir, child: None, flows, kind, fp_ftz })
    }

    pub fn wasm(opts: &TestOptions, flows: &[usize], kind: Build, bytes: Vec<u8>) -> Result<Self, CcError> {
        let mut host = Self::new(flows.to_vec(), kind, false)?;
        super::wasm::write(&host.dir, bytes, opts)?;
        host.ensure_running().map_err(CcError::Environment)?;
        Ok(host)
    }

    pub fn build(
        sources: &SourceMap,
        m: &Module,
        opts: &TestOptions,
        flows: Vec<usize>,
        soft: bool,
        fp: &[FlowFp],
    ) -> Result<Self, CcError> {
        let fp_ftz = opts.fp != onsa_interp::FpMode::Strict;
        let mut host = Self::new(flows, if soft { Build::Checked } else { Build::Normal }, fp_ftz)?;
        let dir = &host.dir;
        let emit = EmitOptions { fp_ftz, test_soft: soft, locate: Some(build::locator(sources)), ..Default::default() };
        let unit = test_unit::emit(m, &host.flows, &emit).unwrap();
        #[cfg(test)]
        let unit = super::tests::edited(unit, dir, soft, opts);
        let write = |name: &str, text: &str| {
            let path = dir.join(name);
            fs::write(&path, text).map_err(|e| CcError::Environment(format!("cannot write {}: {e}", path.display())))
        };
        write("unit.c", &unit.source)?;
        write("host.c", test_unit::HOST)?;
        write(INTERNAL_HEADER_NAME, &unit.internal_header)?;
        write(RUNTIME_HEADER_NAME, &unit.runtime_header)?;
        let mut cmd = build::cc();
        cmd.args(crate::platform(&crate::host_triple()).unwrap().cflags);
        cmd.arg("-DONSA_PANIC_HANDLER=onsa__test_panic").arg(dir.join("unit.c")).arg(dir.join("host.c"));
        cmd.arg("-o").arg(dir.join("run"));
        if soft && host.flows.iter().any(|&i| !fp[i].transcendentals.is_empty()) {
            let unit = test_unit::emit_soft(m, &host.flows, fp, fp_ftz).unwrap();
            write("soft.c", &unit.source)?;
            cmd.arg(dir.join("soft.c"));
        }
        build::run_cc(cmd.arg("-lm"), false)?;
        host.ensure_running().map_err(CcError::Environment)?;
        Ok(host)
    }

    pub fn ensure_running(&mut self) -> Result<(), String> {
        if self.child.is_none() {
            let (mut cmd, hint) = if let Build::Wasm { all, .. } = self.kind {
                let mut cmd = Command::new("node");
                cmd.arg(self.dir.join("host.cjs")).arg(self.dir.join("unit.wasm")).arg(TIMEOUT_SECONDS.to_string());
                (cmd, if all { "; use `--backends c` to compare only C" } else { "" })
            } else {
                (Command::new(self.dir.join("run")), "")
            };
            let mut child = cmd
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .map_err(|e| format!("cannot run {}: {e}{hint}", cmd.get_program().to_string_lossy()))?;
            // Node says that it has the module before any test runs.
            if matches!(self.kind, Build::Wasm { .. }) && child.stdout.as_mut().unwrap().read_exact(&mut [0]).is_err() {
                let status = child.wait().unwrap();
                return Err(match status.code() {
                    Some(EXIT_BAD_MODULE) => panic!("node refuses the .wasm"),
                    Some(EXIT_OLD_NODE) => {
                        format!(
                            "this node does not know the exception instructions of WebAssembly, which a .wasm uses (§14.4); use a newer node{hint}"
                        )
                    }
                    _ => format!("node stopped before the comparison ({status}){hint}"),
                });
            }
            self.child = Some(child);
        }
        Ok(())
    }

    pub fn render(&mut self, request: &[u8]) -> Result<Vec<u8>, String> {
        let child = self.child.as_mut().unwrap();
        let sent = child.stdin.as_mut().unwrap().write_all(request);
        let result = sent.and_then(|_| reply(&mut BufReader::new(child.stdout.as_mut().unwrap())));
        if result.as_ref().is_ok_and(|b| b.starts_with(&wire::REPLY_OK.to_le_bytes())) {
            return Ok(result.unwrap());
        }
        // wait closes stdin. In particular, a broken pipe may mean the host
        // already reported a signal or a timeout.
        let status = self.child.take().unwrap().wait().unwrap();
        Err(match status.code() {
            Some(EXIT_SIGNAL) => "stopped by a signal".into(),
            Some(EXIT_TIMEOUT) => format!("did not finish in {TIMEOUT_SECONDS} s"),
            Some(EXIT_PANIC) => panic_message(&result.unwrap()),
            _ => panic!("unexpected host status {status}: {:?}", result.err()),
        })
    }
}

pub(super) fn reply(input: &mut impl Read) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    loop {
        let mut len = [0; 8];
        input.read_exact(&mut len)?;
        let n = u64::from_le_bytes(len);
        if n == 0 {
            return Ok(bytes);
        }
        if input.take(n).read_to_end(&mut bytes)? as u64 != n {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
    }
}

fn panic_message(mut b: &[u8]) -> String {
    assert_eq!(wire::word(&mut b), wire::REPLY_PANIC, "unexpected panic status");
    let mut text = || {
        let n = wire::word(&mut b);
        std::str::from_utf8(wire::take(&mut b, n as usize)).unwrap()
    };
    let (message, file) = (text(), text());
    let line = wire::word(&mut b);
    assert!(b.is_empty(), "trailing panic bytes");
    format!("panics: {message} ({file}:{line})")
}
