//! Sample and event inputs of probe and play (tools §6).
use onsa_core::{ParamNumber, StdEvent, TyKind, export::event_inputs, size_align};
use std::collections::BTreeMap;
use std::f64::consts::TAU;
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Read, Seek, SeekFrom, Write};

pub(super) fn number(ty: &TyKind, s: &str) -> Option<ParamNumber> {
    match *ty {
        TyKind::Bool => s.parse().ok().map(ParamNumber::Bool),
        TyKind::Int(k) => s.parse().ok().filter(|&x| k.in_range(x)).map(ParamNumber::Int),
        TyKind::Float(k) if !s.contains('_') => onsa_syntax::float_value(s, k.width()).ok().map(ParamNumber::Float),
        _ => None,
    }
}

pub(super) struct Sources {
    pub wav_rate: Option<u32>,
    pub missing: Vec<String>,
    pub notes: Vec<u32>,
    samples: Vec<Sample>,
}

struct Sample {
    channels: u32,
    width: usize,
    source: Source,
}

enum Source {
    Constant(ParamNumber),
    Impulse,
    Noise(u32),
    Sine(f64),
    Chirp,
    Wav(Wav),
}

// SPEC-GAP(S-1524): reject repeated assignments to one input for both --in and --set.
pub(super) fn assignments<'a>(
    inputs: &'a [(String, String)],
    flag: &str,
    ambiguous: impl Fn(&str) -> Option<String>,
) -> Result<BTreeMap<&'a str, &'a str>, String> {
    let mut given = BTreeMap::new();
    for (name, value) in inputs {
        if let Some(error) = ambiguous(name) {
            return Err(error);
        }
        if given.insert(name.as_str(), value.as_str()).is_some() {
            let label = if flag == "--in" { "--in input" } else { flag };
            return Err(format!("repeated {label} `{name}`"));
        }
    }
    Ok(given)
}

pub(super) fn check_unused(given: &BTreeMap<&str, &str>, flag: &str) -> Result<(), String> {
    if let Some(name) = given.keys().next() {
        return Err(format!("unknown {flag} input `{name}`"));
    }
    Ok(())
}

impl Sources {
    pub fn new(a: &onsa_driver::Audition, inputs: &[(String, String)]) -> Result<Self, String> {
        let flow = &a.plan.flows[0];
        let m = &a.module;
        let mut given = assignments(inputs, "--in", |_| None)?;
        let mut out = Self { wav_rate: None, missing: vec![], notes: vec![], samples: vec![] };
        for signal in flow.input.iter().flat_map(|i| &i.signals) {
            let name = &signal.name;
            let channels = signal.channels.unwrap_or(1);
            let width = size_align(m, signal.elem).0 as usize;
            let source = match given.remove(name.as_str()) {
                Some(s) => {
                    out.source(m.tys.kind(signal.elem), channels, s).map_err(|e| format!("--in `{name}={s}`: {e}"))?
                }
                None => {
                    out.missing.push(name.clone());
                    Source::Constant(ParamNumber::Int(0))
                }
            };
            out.samples.push(Sample { channels, width, source });
        }
        for event in event_inputs(m, &m.flows[flow.flow].fns) {
            match given.remove(event.name) {
                Some("notes") if matches!(m.std_event(event.declared), Some(StdEvent::MidiMessage)) => {
                    out.notes.push(event.number);
                }
                Some(s) => return Err(format!("invalid event source --in `{}={s}`", event.name)),
                None => out.missing.push(event.name.into()),
            }
        }
        check_unused(&given, "--in")?;
        Ok(out)
    }

    fn source(&mut self, ty: &TyKind, channels: u32, s: &str) -> Result<Source, String> {
        if let Some(value) = number(ty, s) {
            return Ok(Source::Constant(value));
        }
        // SPEC-GAP(S-1524): only floating-point inputs take waveforms. Do not coerce to integer or Bool.
        let TyKind::Float(k) = *ty else { return Err("expected a constant of the input type".into()) };
        Ok(match s {
            "impulse" => Source::Impulse,
            "noise" => Source::Noise(1),
            "chirp" => Source::Chirp,
            _ if s.ends_with(".wav") => {
                let wav = Wav::open(s, channels).map_err(|e| e.to_string())?;
                if self.wav_rate.is_some_and(|r| r != wav.rate) {
                    return Err("different WAV sample rates".into());
                }
                self.wav_rate = Some(wav.rate);
                Source::Wav(wav)
            }
            _ => {
                let hz = s.strip_prefix("sine:").and_then(|f| number(&TyKind::Float(onsa_core::FloatKind::F64), f));
                match hz {
                    Some(ParamNumber::Float(f)) if f > 0.0 => Source::Sine(f),
                    _ => return Err(format!("invalid source for {}", k.name())),
                }
            }
        })
    }

    pub fn send(&mut self, input: impl Write, rate: u32, frames: u64, settings: &[u8]) -> io::Result<()> {
        let mut pipe = BufWriter::new(input);
        pipe.write_all(&(rate as f32).to_ne_bytes())?;
        pipe.write_all(&frames.to_ne_bytes())?;
        pipe.write_all(settings)?;
        if self.samples.is_empty() && self.notes.is_empty() {
            return pipe.flush();
        }
        let mut bytes = Vec::new();
        for n in 0..frames {
            bytes.clear();
            let word = self.frame(n, rate, &mut bytes)?;
            if !self.notes.is_empty() {
                bytes.extend(word.unwrap_or(0).to_ne_bytes());
            }
            pipe.write_all(&bytes)?;
        }
        pipe.flush()
    }

    /// Append one frame in signal then channel order, without padding. The returned
    /// MIDI word, if any, goes to each input in `notes` at position zero.
    fn frame(&mut self, n: u64, rate: u32, out: &mut Vec<u8>) -> io::Result<Option<u32>> {
        let t = n as f64 / f64::from(rate);
        for Sample { channels, width, source } in &mut self.samples {
            use ParamNumber::*;
            let value = match source {
                Source::Constant(x) => *x,
                Source::Impulse => Float(if n == 0 { 1.0 } else { 0.0 }),
                Source::Noise(seed) => {
                    *seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                    Float(f64::from(*seed) * (2.0 / f64::from(u32::MAX)) - 1.0)
                }
                Source::Sine(hz) => Float((TAU * (*hz % f64::from(rate)) * t).sin()),
                Source::Chirp => {
                    let x = t.fract();
                    Float((TAU * x * (20.0 + 9990.0 * x)).sin())
                }
                Source::Wav(wav) => {
                    for _ in 0..*channels {
                        put(out, *width, Float(wav.next()?));
                    }
                    continue;
                }
            };
            for _ in 0..*channels {
                put(out, *width, value);
            }
        }
        let step = u64::from((rate / 4).max(1));
        Ok((!self.notes.is_empty() && n % step == 0).then_some(if n / step % 2 == 0 { 0x90_3c64 } else { 0x80_3c40 }))
    }
}

pub(super) fn int_bytes(width: usize) -> std::ops::Range<usize> {
    let start = if cfg!(target_endian = "little") { 0 } else { 16 - width };
    start..start + width
}

pub(super) fn put(out: &mut Vec<u8>, width: usize, value: ParamNumber) {
    match value {
        ParamNumber::Float(x) if width == 4 => out.extend((x as f32).to_ne_bytes()),
        ParamNumber::Float(x) => out.extend(x.to_ne_bytes()),
        ParamNumber::Bool(x) => out.push(x.into()),
        ParamNumber::Int(x) => out.extend_from_slice(&x.to_ne_bytes()[int_bytes(width)]),
    }
}

struct Wav {
    file: BufReader<File>,
    rate: u32,
    float: bool,
    width: usize,
    start: u64,
    size: u32,
    left: u32,
}

impl Wav {
    fn open(path: &str, channels: u32) -> io::Result<Self> {
        let mut file = BufReader::new(File::open(path)?);
        let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid or unsupported WAV");
        let mut head = [0; 12];
        file.read_exact(&mut head)?;
        let end = 8 + u64::from(u32::from_le_bytes(head[4..8].try_into().unwrap()));
        if &head[..4] != b"RIFF" || &head[8..] != b"WAVE" || end > file.get_ref().metadata()?.len() {
            return Err(invalid());
        }
        let mut fmt = None;
        while file.stream_position()? + 8 <= end {
            let mut chunk = [0; 8];
            file.read_exact(&mut chunk)?;
            let size = u32::from_le_bytes(chunk[4..].try_into().unwrap());
            let start = file.stream_position()?;
            let next = start + u64::from(size);
            if next > end {
                return Err(invalid());
            }
            match &chunk[..4] {
                b"fmt " if size >= 16 && fmt.is_none() => {
                    let mut b = [0; 16];
                    file.read_exact(&mut b)?;
                    let short = |i| u16::from_le_bytes([b[i], b[i + 1]]);
                    let mut tag = short(0);
                    if tag == 0xfffe {
                        // WAVE_FORMAT_EXTENSIBLE: the first word of a standard subtype GUID is the format tag.
                        if size < 40 {
                            return Err(invalid());
                        }
                        let mut ext = [0; 24];
                        file.read_exact(&mut ext)?;
                        let cb = u32::from(u16::from_le_bytes([ext[0], ext[1]]));
                        if !(22..=size - 18).contains(&cb)
                            || ext[10..] != [0, 0, 0, 0, 16, 0, 128, 0, 0, 170, 0, 56, 155, 113]
                        {
                            return Err(invalid());
                        }
                        tag = u16::from_le_bytes([ext[8], ext[9]]);
                    }
                    let rate = u32::from_le_bytes(b[4..8].try_into().unwrap());
                    let bits = short(14);
                    if u32::from(short(2)) != channels {
                        return Err(io::Error::new(io::ErrorKind::InvalidData, "wrong WAV channel count"));
                    }
                    // SPEC-GAP(S-1524): accept uncompressed PCM and IEEE floating-point WAV files.
                    if !matches!((tag, bits), (1, 8 | 16 | 24 | 32) | (3, 32 | 64))
                        || rate == 0
                        || u32::from(short(12)) != channels * u32::from(bits / 8)
                    {
                        return Err(invalid());
                    }
                    fmt = Some((rate, tag == 3, usize::from(bits / 8), short(12)));
                }
                b"data" => {
                    let (rate, float, width, align) = fmt.ok_or_else(invalid)?;
                    if size == 0 || size % u32::from(align) != 0 {
                        return Err(invalid());
                    }
                    return Ok(Self { file, rate, float, width, start, size, left: size });
                }
                b"fmt " => return Err(invalid()),
                _ => {}
            }
            file.seek(SeekFrom::Start(next + (next & 1)))?;
        }
        Err(invalid())
    }

    fn next(&mut self) -> io::Result<f64> {
        if self.left == 0 {
            self.file.seek(SeekFrom::Start(self.start))?;
            self.left = self.size;
        }
        let mut b = [0; 8];
        self.file.read_exact(&mut b[..self.width])?;
        self.left -= self.width as u32;
        Ok(match (self.float, self.width) {
            (true, 8) => f64::from_le_bytes(b),
            (true, _) => f32::from_le_bytes(b[..4].try_into().unwrap()).into(),
            (false, 1) => (f64::from(b[0]) - 128.0) / 128.0,
            (false, w) => f64::from(i32::from_le_bytes(b[..4].try_into().unwrap()) << (8 * (4 - w))) / 2147483648.0,
        })
    }
}
