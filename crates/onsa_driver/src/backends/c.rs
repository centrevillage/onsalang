//! One host per build, restarted after an unsuccessful render.
use super::wire;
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

pub(super) struct Host {
    dir: PathBuf,
    child: Option<Child>,
    pub flows: Vec<usize>,
    pub soft: bool,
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
    pub fn build(
        sources: &SourceMap,
        m: &Module,
        opts: &TestOptions,
        flows: Vec<usize>,
        soft: bool,
        fp: &[FlowFp],
    ) -> Result<Self, CcError> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let name = format!("onsa-test-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
        let dir = std::env::temp_dir().join(name);
        fs::create_dir(&dir).unwrap();
        let host = Self { dir, child: None, flows, soft };
        let dir = &host.dir;
        let fp_ftz = opts.fp != onsa_interp::FpMode::Strict;
        let emit = EmitOptions { fp_ftz, test_soft: soft, locate: Some(build::locator(sources)), ..Default::default() };
        let unit = test_unit::emit(m, &host.flows, &emit).unwrap();
        #[cfg(test)]
        let unit = super::tests::edited(unit, dir, soft, opts);
        fs::write(dir.join("unit.c"), unit.source).unwrap();
        fs::write(dir.join("host.c"), test_unit::HOST).unwrap();
        fs::write(dir.join(INTERNAL_HEADER_NAME), unit.internal_header).unwrap();
        fs::write(dir.join(RUNTIME_HEADER_NAME), unit.runtime_header).unwrap();
        let mut cmd = Command::new("cc");
        cmd.current_dir(dir).args(crate::platform(&crate::host_triple()).unwrap().cflags);
        cmd.args(["-DONSA_PANIC_HANDLER=onsa__test_panic", "unit.c", "host.c", "-o", "run"]);
        if soft && host.flows.iter().any(|&i| !fp[i].transcendentals.is_empty()) {
            let unit = test_unit::emit_soft(m, &host.flows, fp, fp_ftz).unwrap();
            fs::write(dir.join("soft.c"), unit.source).unwrap();
            cmd.arg("soft.c");
        }
        build::cc(cmd.arg("-lm"), false)?;
        Ok(host)
    }

    pub fn render(&mut self, request: &[u8]) -> Result<Vec<u8>, String> {
        let child = self.child.get_or_insert_with(|| {
            Command::new(self.dir.join("run"))
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .unwrap()
        });
        let sent = child.stdin.as_mut().unwrap().write_all(request);
        let result = sent.and_then(|_| reply(&mut BufReader::new(child.stdout.as_mut().unwrap())));
        if result.as_ref().is_ok_and(|b| b.starts_with(&[0; 4])) {
            return Ok(result.unwrap());
        }
        // wait closes stdin. In particular, a broken pipe may mean the host
        // already reported a signal or a timeout.
        let status = self.child.take().unwrap().wait().unwrap();
        Err(match status.code() {
            Some(76) => "stopped by a signal".into(),
            Some(77) => "did not finish in 60 s".into(),
            Some(75) => panic_message(&result.unwrap()),
            _ => panic!("unexpected C host status {status}: {:?}", result.err()),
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
    assert_eq!(wire::word(&mut b), 1, "unexpected C panic status");
    let mut text = || {
        let n = wire::word(&mut b);
        std::str::from_utf8(wire::take(&mut b, n as usize)).unwrap()
    };
    let (message, file) = (text(), text());
    let line = wire::word(&mut b);
    assert!(b.is_empty(), "trailing C panic bytes");
    format!("panics: {message} ({file}:{line})")
}
