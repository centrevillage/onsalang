//! The harness of the CLAP wrapper (M10-01 U1/t; spec 14.2, 14.3, 11.6; CLAP 1.2.10). A package of tests/pipeline/clap_* is built for the
//! target "host" (kind = "clap"). The driver makes the bundle. A C host (`clap_host.c`, built
//! once with the embedded CLAP headers) loads its executable with dlopen and runs the commands this module sends on its stdin (the protocol is
//! the head of `clap_host.c`); the answers are read back as text, the samples as the hex of their bits.
//!
//! The interpreter runs the flow on the same inputs. The latencies and strings are expectations worked out by hand.
//! A sample the wrapper did not write is the pattern `7fc0dead` that the host puts in the
//! output buffers first, so it is a mismatch, not a zero.
//!
//! What is provisional (S-1469: the names and ids of the ports, the pair of the same buffer) is in [`provisional_ports`] only.

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use crate::{c, case, conformance, host, scalar::Scalar};

const AUDIO_CASE: &str = "tests/pipeline/clap_audio";
const META_CASE: &str = "tests/pipeline/clap_meta";
pub const PARAMS_CASE: &str = "tests/pipeline/clap_params";
const HOST_C: &str = include_str!("clap_host.c");

/// `CLAP_PROCESS_CONTINUE` (the status of every `process` of the wrapper, whatever `_process` returned).
pub const CONTINUE: i32 = 1;
/// `INT32_MAX`: a tail of this length or more is an infinite one (`clap_plugin_tail`).
pub const INFINITE_TAIL: u32 = i32::MAX as u32;
/// The frames from which a stream is compared, counted from the `activate` or the `reset` that starts it. 0 in M10-01; the fade-in that
/// the wrapper puts on its own initializations (spec 14.3, M10-03) moves it, in this one place.
pub const COMPARE_FROM: usize = 0;
/// The greatest block that the tests give to `activate` (and so to `process`).
pub const MAX_FRAMES: usize = 2048;

// ---------------------------------------------------------------------------------------------
// The flows
// ---------------------------------------------------------------------------------------------

/// A flow of tests/pipeline/clap_audio that a `[[plugin]]` names: the ports it has in the order of the signature (name, channels).
pub struct Shape {
    pub flow: &'static str,
    pub id: &'static str,
    pub ins: &'static [(&'static str, usize)],
    pub outs: &'static [(&'static str, usize)],
}

pub const SHAPES: &[Shape] = &[
    Shape { flow: "mono", id: "ca.mono", ins: &[("x", 1)], outs: &[("out", 1)] },
    Shape { flow: "stereo", id: "ca.stereo", ins: &[("x", 2)], outs: &[("out", 2)] },
    Shape { flow: "side", id: "ca.side", ins: &[("x", 2), ("sc", 1)], outs: &[("out", 2)] },
    Shape { flow: "two", id: "ca.two", ins: &[("a", 1), ("b", 1)], outs: &[("main", 2), ("aux", 1)] },
    Shape { flow: "gen", id: "ca.gen", ins: &[], outs: &[("out", 1)] },
    Shape { flow: "echo", id: "ca.echo", ins: &[("x", 1)], outs: &[("out", 1)] },
    Shape { flow: "rate", id: "ca.rate", ins: &[("x", 1)], outs: &[("out", 1)] },
    Shape { flow: "boom", id: "ca.boom", ins: &[("x", 1)], outs: &[("out", 1)] },
];

/// The ids of the `[[plugin]]` rows of tests/pipeline/clap_audio, in the order of the manifest.
pub const AUDIO_IDS: &[&str] =
    &["ca.mono", "ca.stereo", "ca.side", "ca.two", "ca.gen", "ca.echo", "ca.rate", "ca.boom", "ca.mono-again"];

pub fn shape(flow: &str) -> &'static Shape {
    SHAPES.iter().find(|s| s.flow == flow).unwrap_or_else(|| panic!("no flow {flow}"))
}

impl Shape {
    /// The channels of the inputs and of the outputs in the order the host prints them (port by port, channel by channel).
    pub fn in_channels(&self) -> usize {
        self.ins.iter().map(|p| p.1).sum()
    }
    pub fn out_channels(&self) -> usize {
        self.outs.iter().map(|p| p.1).sum()
    }
}

/// The ports that the wrapper shows for a flow. S-1469 (OPEN) decides these; the values are its provisional ones: a port is named as the
/// input or the field of the output struct (a single output is `out`), its id is its number, the first is the main one, and the first
/// input and the first output are each other's `in_place_pair` when they have the same channels (no other pair).
pub struct PortExpect {
    pub name: &'static str,
    pub channels: usize,
    pub main: bool,
    pub pair: Option<u32>,
}

pub fn provisional_ports(s: &Shape) -> (Vec<PortExpect>, Vec<PortExpect>) {
    let paired = !s.ins.is_empty() && s.ins[0].1 == s.outs[0].1;
    let side = |ports: &[(&'static str, usize)]| {
        ports
            .iter()
            .enumerate()
            .map(|(i, &(name, channels))| PortExpect {
                name,
                channels,
                main: i == 0,
                pair: (paired && i == 0).then_some(0),
            })
            .collect::<Vec<_>>()
    };
    (side(s.ins), side(s.outs))
}

/// The interpreter starts from init for each comparison.
pub fn interpret(flow: &str, rate: f32, frames: usize, x: &[Vec<f32>]) -> Vec<Vec<f32>> {
    static BUILD: OnceLock<onsa_driver::BuildOutput> = OnceLock::new();
    let build = BUILD.get_or_init(|| build_files(AUDIO_CASE));
    onsa_diag::stack::run(|| conformance::interp_audio(build, &format!("fx.{flow}"), rate, frames as u32, x))
}

pub fn signal(seed: u32, frames: usize) -> Vec<f32> {
    Scalar::F32.noise_stream(seed).take(frames).map(|v| v.as_f32().unwrap()).collect()
}

/// A different stream of the conformance tests' noise for each input channel.
pub fn inputs(s: &Shape, frames: usize, seed: u32) -> Vec<Vec<f32>> {
    (0..s.in_channels() as u32).map(|k| signal(seed * 16 + k, frames)).collect()
}

// ---------------------------------------------------------------------------------------------
// The plugins of tests/pipeline/clap_meta
// ---------------------------------------------------------------------------------------------

/// A `[[plugin]]` row of tests/pipeline/clap_meta as the manifest writes it (the strings are the bytes that the host must read back) and the
/// latency, worked out from spec 11.6: `samples +| U32.trunc_sat(seconds * sample_rate)`, the product in F32, truncated toward zero. 0.01 in
/// F32 is 0.00999999977648..., and its product with 48000 and 44100 rounds to 480 and 441 in F32 (479 and 440 in F64).
pub struct MetaPlugin {
    pub id: &'static str,
    pub name: &'static str,
    pub vendor: &'static str,
    pub version: &'static str,
    /// The word of the CLAP features that the category stands for.
    pub feature: &'static str,
    pub latency_48000: u32,
    pub latency_44100: u32,
}

pub const META: &[MetaPlugin] = &[
    MetaPlugin {
        id: "ex.meta.plain",
        name: "Plain \"Q\" \\ back",
        vendor: "Vendor??/",
        version: "1.2.3",
        feature: "audio-effect",
        latency_48000: 0,
        latency_44100: 0,
    },
    MetaPlugin {
        id: "ex.meta.lat-s",
        name: "??/n??=??'??(??)??<??>??!??- 音 𝄞",
        vendor: "ベンダー\tTab\nNewline",
        version: "0.10.255",
        feature: "instrument",
        latency_48000: 64,
        latency_44100: 64,
    },
    MetaPlugin {
        id: "ex.meta.lat_t",
        name: "Seconds",
        vendor: "V",
        version: "2.0.0",
        feature: "note-effect",
        latency_48000: 480,
        latency_44100: 441,
    },
    MetaPlugin {
        id: "ex.meta.lat_st",
        name: "Samples and seconds",
        vendor: "V",
        version: "3.4.5",
        feature: "audio-effect",
        latency_48000: 483,
        latency_44100: 444,
    },
    MetaPlugin {
        id: "ex.meta.lat_max",
        name: "Saturated",
        vendor: "V",
        version: "1.0.0",
        feature: "audio-effect",
        latency_48000: u32::MAX,
        latency_44100: u32::MAX,
    },
];

// ---------------------------------------------------------------------------------------------
// The commands and the answers
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy)]
pub enum Mode {
    Separate,
    InPlace,
}

/// The commands for the host (the head of `clap_host.c` lists them), built one after the other.
#[derive(Default)]
pub struct Script(String);

fn hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_string();
    }
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

impl Script {
    pub fn new() -> Script {
        Script::default()
    }
    fn cmd(mut self, line: &str) -> Script {
        self.0 += line;
        self.0 += "\n";
        self
    }
    /// The same sequence in the audio comparisons and under the sanitizers.
    pub fn reset_run(id: &str, x: &[Vec<f32>]) -> Script {
        let active = Self::new().create(id).activate(48000.0, MAX_FRAMES);
        active.process(Mode::Separate, &[300], x).reset().process(Mode::Separate, &[100, 200], x)
    }
    pub fn reactivate_run(self, x: &[Vec<f32>]) -> Script {
        self.deactivate().activate(48000.0, MAX_FRAMES).process(Mode::Separate, &[300], x)
    }
    pub fn descs(self) -> Script {
        self.cmd("descs")
    }
    /// `create`: the id is sent as the hex of its bytes.
    pub fn create(self, id: &str) -> Script {
        self.cmd(&format!("create {}", hex(id.as_bytes())))
    }
    pub fn create_old(self, id: &str) -> Script {
        self.cmd(&format!("create-old {}", hex(id.as_bytes())))
    }
    pub fn select(self, k: usize) -> Script {
        self.cmd(&format!("select {k}"))
    }
    pub fn ports(self) -> Script {
        self.cmd("ports")
    }
    pub fn activate(self, rate: f64, max: usize) -> Script {
        self.cmd(&format!("activate {rate} {max}"))
    }
    pub fn latency(self) -> Script {
        self.cmd("latency")
    }
    pub fn tail(self) -> Script {
        self.cmd("tail")
    }
    pub fn reset(self) -> Script {
        self.cmd("reset")
    }
    pub fn deactivate(self) -> Script {
        self.cmd("deactivate")
    }
    pub fn destroy(self) -> Script {
        self.cmd("destroy")
    }
    /// `process` in calls of `chunks` frames. `channels` has a row for each channel of each input port (every row as long as the sum).
    pub fn process(self, mode: Mode, chunks: &[usize], channels: &[Vec<f32>]) -> Script {
        let total: usize = chunks.iter().sum();
        assert!(chunks.iter().all(|n| (1..=MAX_FRAMES).contains(n)), "a call of 1 to {MAX_FRAMES} frames");
        let mode = match mode {
            Mode::Separate => "separate",
            Mode::InPlace => "inplace",
        };
        let sizes: Vec<String> = chunks.iter().map(|n| n.to_string()).collect();
        let mut s = self.cmd(&format!("process {mode} {} {}", chunks.len(), sizes.join(" ")));
        for row in channels {
            assert_eq!(row.len(), total, "a row of samples of the length of the calls");
            let words: Vec<String> = row.iter().map(|f| format!("{:08x}", f.to_bits())).collect();
            s = s.cmd(&words.join(" "));
        }
        s
    }
}

/// `CLAP_CORE_EVENT_SPACE_ID`.
const CORE: u16 = 0;

/// The numeric id of a parameter (11.7: FNV-1a of 32 bits, the low 31 bits).
pub fn number(id: &str) -> u32 {
    id.bytes().fold(0x811C_9DC5u32, |h, b| (h ^ b as u32).wrapping_mul(0x0100_0193)) & 0x7FFF_FFFF
}

// ---- the events and the commands -----------------------------------------------------------------------------------

#[derive(Clone, Copy)]
pub struct Ev {
    /// The frame, from the first frame of the `process` command (0 for a `flush`).
    pub at: usize,
    pub kind: &'static str,
    pub space: u16,
    pub id: u32,
    pub v: f64,
}

/// A `CLAP_EVENT_PARAM_VALUE`: the value on the host's scale.
pub fn set(at: usize, id: &str, v: f64) -> Ev {
    Ev { at, kind: "value", space: CORE, id: number(id), v }
}

/// A `CLAP_EVENT_PARAM_MOD`: the amount.
pub fn amount(at: usize, id: &str, v: f64) -> Ev {
    Ev { at, kind: "mod", space: CORE, id: number(id), v }
}

fn list(head: &str, events: &[Ev]) -> String {
    let mut s = format!("{head} {}", events.len());
    for e in events {
        s += &format!(" {} {} {} {} {:016x}", e.at, e.kind, e.space, e.id, e.v.to_bits());
    }
    s
}

impl Script {
    pub fn params(self) -> Script {
        self.cmd("params")
    }
    pub fn get(self, id: &str) -> Script {
        self.cmd(&format!("value {}", number(id)))
    }
    pub fn events(self, events: &[Ev]) -> Script {
        self.cmd(&list("events", events))
    }
    pub fn flush(self, events: &[Ev]) -> Script {
        self.cmd(&list("flush", events))
    }
    /// The same events, reset, flush and reactivations in the parameter test and under the sanitizers.
    pub fn params_run(x: &[Vec<f32>]) -> Script {
        Script::new()
            .create("cp.ev")
            .activate(48000.0, MAX_FRAMES)
            .events(&[set(0, "a", 0.25), amount(0, "b", 0.5)])
            .process(Mode::Separate, &[8], x)
            .reset()
            .process(Mode::Separate, &[8], x)
            .get("a")
            .get("b")
            .deactivate()
            .activate(44100.0, MAX_FRAMES)
            .process(Mode::Separate, &[8], x)
            .deactivate()
            .flush(&[set(0, "a", -1.0)])
            .activate(48000.0, MAX_FRAMES)
            .process(Mode::Separate, &[8], x)
            .get("a")
    }
}

/// A read or write size larger than every state in the tests.
pub const STREAM_MAX: usize = 1 << 20;

impl Script {
    pub fn state_ext(self) -> Script {
        self.cmd("stateext")
    }
    pub fn text(self, id: &str, v: f64) -> Script {
        self.text_cap(id, 256, v)
    }
    pub fn text_cap(self, id: &str, cap: usize, v: f64) -> Script {
        self.cmd(&format!("text {} {cap} {:016x}", number(id), v.to_bits()))
    }
    pub fn parse(self, id: &str, text: &str) -> Script {
        self.cmd(&format!("parse {} {}", number(id), hex(text.as_bytes())))
    }
    pub fn save(self) -> Script {
        self.save_by(STREAM_MAX, None)
    }
    /// Writes of at most `max` bytes; after `limit` bytes in all, `write` gives -1.
    pub fn save_by(self, max: usize, limit: Option<usize>) -> Script {
        let limit = limit.map_or(-1, |n| n as i64);
        self.cmd(&format!("save {max} {limit}"))
    }
    pub fn load(self, state: &[u8]) -> Script {
        self.load_by(STREAM_MAX, None, state)
    }
    /// Reads of at most `max` bytes; at the byte `fail`, `read` gives -1 (else 0 at the end).
    pub fn load_by(self, max: usize, fail: Option<usize>, state: &[u8]) -> Script {
        let fail = fail.map_or(-1, |n| n as i64);
        self.cmd(&format!("load {max} {fail} {}", hex(state)))
    }
    /// Whether the hosts of the instances created after this give `clap.params`.
    pub fn host_params(self, on: bool) -> Script {
        self.cmd(&format!("host-params {}", on as u8))
    }
    pub fn rescans(self) -> Script {
        self.cmd("rescans")
    }
    pub fn locale(self) -> Script {
        self.cmd("locale")
    }
}

/// What a command answered: the lines before its `done`.
pub struct Section(pub Vec<String>);

pub struct Reply(pub Vec<Section>);

pub struct Processed {
    /// The `clap_process_status` of each call.
    pub statuses: Vec<i32>,
    /// The input and output ports that got one buffer (`inplace`).
    pub aliased: Vec<(usize, usize)>,
    /// Each output channel (port by port) as the bits of its samples, for all the calls together.
    pub outs: Vec<Vec<u32>>,
}

pub struct PortInfo {
    pub id: u32,
    pub name: Vec<u8>,
    pub flags: u32,
    pub channels: usize,
    pub pair: Option<u32>,
}

pub struct Desc {
    pub clap_major: u32,
    pub id: Option<Vec<u8>>,
    pub name: Option<Vec<u8>>,
    pub vendor: Option<Vec<u8>>,
    pub version: Option<Vec<u8>>,
    pub features: Vec<Vec<u8>>,
}

/// `~` is NULL (None), `-` is empty.
pub fn unhex(w: &str) -> Option<Vec<u8>> {
    match w {
        "~" => None,
        "-" => Some(Vec::new()),
        _ => Some((0..w.len() / 2).map(|i| u8::from_str_radix(&w[2 * i..2 * i + 2], 16).unwrap()).collect()),
    }
}

fn after<'a>(words: &[&'a str], key: &str) -> &'a str {
    let at = words.iter().position(|w| *w == key).unwrap_or_else(|| panic!("no {key} in {words:?}"));
    words[at + 1]
}

impl Reply {
    /// The answers of the commands that start with `tag`, in order.
    pub fn all(&self, tag: &str) -> Vec<&Section> {
        self.0.iter().filter(|s| s.0.first().is_some_and(|l| l.split(' ').next() == Some(tag))).collect()
    }
    pub fn one(&self, tag: &str) -> &Section {
        let v = self.all(tag);
        assert_eq!(v.len(), 1, "one {tag} expected in {:?}", self.0.iter().map(|s| &s.0).collect::<Vec<_>>());
        v[0]
    }
    /// The commands `create` that made an instance, as the id that the plugin's descriptor gives.
    pub fn instances(&self) -> Vec<Vec<u8>> {
        self.all("instance")
            .iter()
            .map(|s| unhex(after(&s.0[0].split(' ').collect::<Vec<_>>(), "desc")).unwrap())
            .collect()
    }
}

impl Section {
    pub fn processed(&self) -> Processed {
        let head: Vec<&str> = self.0[0].split(' ').collect();
        assert_eq!(head[0], "process", "{:?}", self.0);
        let statuses = head[1..].iter().map(|s| s.parse().unwrap()).collect();
        let mut aliased = Vec::new();
        let mut outs = Vec::new();
        for l in &self.0[1..] {
            let w: Vec<&str> = l.split(' ').collect();
            match w[0] {
                "aliased" => aliased.push((w[1].parse().unwrap(), w[2].parse().unwrap())),
                "out" => outs.push(w[3..].iter().map(|h| u32::from_str_radix(h, 16).unwrap()).collect()),
                _ => panic!("a line of process: {l}"),
            }
        }
        Processed { statuses, aliased, outs }
    }
    /// The input ports and the output ports.
    pub fn ports(&self) -> (Vec<PortInfo>, Vec<PortInfo>) {
        let (mut ins, mut outs) = (Vec::new(), Vec::new());
        for l in self.0.iter().filter(|l| l.starts_with("port ")) {
            let w: Vec<&str> = l.split(' ').collect();
            let info = PortInfo {
                id: after(&w, "id").parse().unwrap(),
                name: unhex(after(&w, "name")).unwrap(),
                flags: after(&w, "flags").parse().unwrap(),
                channels: after(&w, "ch").parse().unwrap(),
                pair: match after(&w, "pair") {
                    "~" => None,
                    n => Some(n.parse().unwrap()),
                },
            };
            if w[1] == "in" { ins.push(info) } else { outs.push(info) }
        }
        (ins, outs)
    }
    pub fn descs(&self) -> Vec<Desc> {
        self.0
            .iter()
            .filter(|l| l.starts_with("desc "))
            .map(|l| {
                let w: Vec<&str> = l.split(' ').collect();
                let features = match after(&w, "features") {
                    "~" | "-" => Vec::new(),
                    f => f.split(',').map(|h| unhex(h).unwrap()).collect(),
                };
                Desc {
                    clap_major: after(&w, "clap").split('.').next().unwrap().parse().unwrap(),
                    id: unhex(after(&w, "id")),
                    name: unhex(after(&w, "name")),
                    vendor: unhex(after(&w, "vendor")),
                    version: unhex(after(&w, "version")),
                    features,
                }
            })
            .collect()
    }
    /// `latency.get` and the number of `clap_host_latency.changed` that the instance made so far.
    pub fn latency(&self) -> (u32, u32) {
        let w: Vec<&str> = self.0[0].split(' ').collect();
        assert_eq!(w[0], "latency", "{:?}", self.0);
        (after(&w, "latency").parse().unwrap(), after(&w, "changed").parse().unwrap())
    }
    pub fn tail(&self) -> u32 {
        let w: Vec<&str> = self.0[0].split(' ').collect();
        assert_eq!(w[0], "tail", "{:?}", self.0);
        w[1].parse().unwrap()
    }
}

// ---------------------------------------------------------------------------------------------
// Building and running
// ---------------------------------------------------------------------------------------------

fn build_files(rel: &str) -> onsa_driver::BuildOutput {
    onsa_diag::stack::run(|| {
        let input = onsa_driver::read_input(Some(&case::repo_root().join(rel))).unwrap();
        let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
        let analyzed =
            onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
        onsa_driver::build_analyzed(&loaded, &analyzed, "host").unwrap()
    })
}

fn host_exe(tool: &c::Toolchain, dir: &Path, flags: &[String]) -> Result<PathBuf, String> {
    c::write_files(dir, &[("host.c".into(), c::driver_preamble(&[]) + HOST_C)])?;
    let exe = dir.join("host");
    let mut cmd = c::command(tool, flags, dir);
    if tool.runner == c::Runner::Sanitized {
        cmd.arg(format!("-D{}", c::SANITIZED_DEFINE));
    }
    cmd.arg(dir.join("host.c")).arg("-o").arg(&exe);
    if cfg!(target_os = "linux") {
        cmd.arg("-ldl");
    }
    c::compile(&mut cmd, "CLAP host")?;
    Ok(exe)
}

pub struct Bundle {
    lib: PathBuf,
    host: PathBuf,
    runner: c::Runner,
}

impl Bundle {
    fn build(rel: &str) -> Bundle {
        let c::Check::Unit(tool) = c::item(host::ITEM).unwrap().check else { panic!("expected a C compiler") };
        c::require(tool.cc).unwrap();
        let path = case::repo_root().join(rel);
        let dir = c::scratch_dir("onsa_test", "clap");
        let opts = onsa_driver::BuildOptions { target: "host".into(), out: Some(dir.clone()) };
        let report = onsa_diag::stack::run(|| onsa_driver::build(Some(&path), &opts)).unwrap();
        let exe = report
            .files
            .iter()
            .find(|f| f.ends_with(".clap") || f.contains(".clap/Contents/MacOS/"))
            .expect("the bundle executable");
        static HOST: OnceLock<PathBuf> = OnceLock::new();
        let host = HOST.get_or_init(|| host_exe(&tool, &dir, &report.cflags).unwrap()).clone();
        Bundle { lib: dir.join(exe), host, runner: tool.runner }
    }

    fn run_host(&self, script: &Script) -> Result<Vec<u8>, String> {
        let args = [self.lib.to_str().ok_or("non-UTF-8 bundle path")?.to_owned()];
        let r = c::run_program(&self.host, &args, self.runner, script.0.as_bytes().to_vec(), c::RUN_TIMEOUT)?;
        if !r.status.is_some_and(|s| s.success()) {
            return Err(format!(
                "CLAP host status {:?}:\n{}\n{}",
                r.status,
                String::from_utf8_lossy(&r.stdout),
                r.stderr
            ));
        }
        Ok(r.stdout)
    }

    /// Parse one section for each command the host completed.
    pub fn run(&self, script: &Script) -> Reply {
        let out = String::from_utf8(self.run_host(script).unwrap()).unwrap();
        let mut sections = Vec::new();
        let mut lines = Vec::new();
        for l in out.lines() {
            if l == "done" {
                sections.push(Section(std::mem::take(&mut lines)));
            } else {
                lines.push(l.to_string());
            }
        }
        assert!(lines.is_empty(), "incomplete CLAP host reply:\n{out}");
        Reply(sections)
    }
}

/// c-sanitize uses the sources already written by the C check. All three plugins have one mono input.
pub(crate) fn sanitize(
    path: &str,
    build: &onsa_driver::BuildOutput,
    tool: &c::Toolchain,
    dir: &Path,
) -> Result<(), String> {
    let audio_run = |id| {
        let x = inputs(shape("echo"), 300, 4);
        Script::reset_run(id, &x).reactivate_run(&x)
    };
    let script = match path {
        AUDIO_CASE => audio_run(shape("echo").id),
        META_CASE => audio_run(META[0].id),
        PARAMS_CASE => Script::params_run(&[signal(340, 8)]),
        _ => return Ok(()),
    };
    let lib = dir.join("plugin.clap");
    let flags = &build.settings.platform.cflags;
    let mut cmd = c::command(tool, flags, dir);
    cmd.arg("-fvisibility=hidden");
    if cfg!(target_os = "macos") {
        cmd.arg("-bundle");
    } else {
        cmd.args(["-shared", "-fPIC"]);
    }
    cmd.args(c::sources(build)?.iter().map(|s| dir.join(s))).arg("-o").arg(&lib).arg("-lm");
    c::compile(&mut cmd, "CLAP bundle")?;
    let bundle = Bundle { lib, host: host_exe(tool, dir, flags)?, runner: tool.runner };
    bundle.run_host(&script.destroy())?;
    Ok(())
}

/// tests/pipeline/clap_audio, built once.
pub fn audio() -> &'static Bundle {
    static B: OnceLock<Bundle> = OnceLock::new();
    B.get_or_init(|| Bundle::build(AUDIO_CASE))
}

/// tests/pipeline/clap_meta, built once.
pub fn meta() -> &'static Bundle {
    static B: OnceLock<Bundle> = OnceLock::new();
    B.get_or_init(|| Bundle::build(META_CASE))
}

/// tests/pipeline/clap_params, built once.
pub fn params_bundle() -> &'static Bundle {
    static B: OnceLock<Bundle> = OnceLock::new();
    B.get_or_init(|| Bundle::build(PARAMS_CASE))
}

// ---------------------------------------------------------------------------------------------
// Comparing
// ---------------------------------------------------------------------------------------------

/// The bits of `got` against `want` from the frame `from` on (a stream that starts at an activate or a reset is compared from
/// [`COMPARE_FROM`]). A mismatch names the frame and both values.
pub fn assert_same(what: &str, got: &[u32], want: &[f32], from: usize) {
    assert_eq!(got.len(), want.len(), "{what}: the number of frames");
    assert!(from < want.len(), "{what}: no frames to compare");
    for n in from..want.len() {
        assert!(
            got[n] == want[n].to_bits(),
            "{what}: frame {n}: the wrapper gave {:08x} ({}), the flow gives {:08x} ({})",
            got[n],
            f32::from_bits(got[n]),
            want[n].to_bits(),
            want[n]
        );
    }
}

/// Every output channel of a call against the interpreter (the channels in the order of the ports).
pub fn assert_outputs(what: &str, p: &Processed, want: &[Vec<f32>], from: usize) {
    assert!(!want.is_empty(), "{what}: no output channels");
    assert_eq!(p.outs.len(), want.len(), "{what}: the output channels");
    for (k, (g, w)) in p.outs.iter().zip(want).enumerate() {
        assert_same(&format!("{what} channel {k}"), g, w, from);
    }
}
