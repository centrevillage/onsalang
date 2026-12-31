//! `onsa probe` (§18.2, tools §6).
use super::*;
use onsa_core::params::{KnobDefault, ParamInputMeta::*};
use onsa_core::{FloatKind, ParamKey, ParamNumber};
use onsa_driver::flow_plan::probes::{Leaf, Scalar, resolve};
use std::fmt::Write as _;
use std::io::{self, BufWriter};

#[derive(clap::Args)]
pub struct Args {
    #[arg(value_name = "FLOW.NAME")]
    signal: String,
    #[command(flatten)]
    path: PackagePath,
    #[arg(long, value_name = "NAME=VALUE", value_parser = assignment)]
    set: Vec<(String, String)>,
    #[arg(long = "in", value_name = "NAME=SOURCE", value_parser = assignment)]
    inputs: Vec<(String, String)>,
    #[arg(long, default_value = "1", value_parser = seconds)]
    seconds: Seconds,
    #[arg(short = 'o', value_name = "FILE")]
    output: Option<PathBuf>,
}

fn assignment(s: &str) -> Result<(String, String), &'static str> {
    match s.split_once('=') {
        Some((k, v)) if !k.is_empty() && !v.is_empty() => Ok((k.into(), v.into())),
        _ => Err("expected name=value"),
    }
}

#[derive(Clone)]
struct Seconds {
    digits: String,
    point: i64,
}

fn seconds(s: &str) -> Result<Seconds, &'static str> {
    let invalid = "--seconds must be finite and positive";
    let s = s.strip_prefix('+').unwrap_or(s);
    let (mantissa, exp) = match s.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i32>().map_err(|_| invalid)?),
        None => (s, 0),
    };
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = format!("{whole}{fraction}");
    if !digits.bytes().all(|b| b.is_ascii_digit()) || digits.bytes().all(|b| b == b'0') {
        return Err(invalid);
    }
    Ok(Seconds { digits, point: whole.len() as i64 + i64::from(exp) })
}

impl Seconds {
    fn frames(&self, rate: u32) -> Option<u64> {
        let rate = u64::from(rate);
        let at = self.point.clamp(0, self.digits.len() as i64) as usize;
        let (whole, fraction) = self.digits.split_at(at);
        // Multiply from the right. Only the carry from the fractional digits survives truncation.
        let carry = fraction.bytes().rev().fold(0, |c, d| (c + u64::from(d - b'0') * rate) / 10);
        let n = if self.point < 0 {
            carry / 10u64.checked_pow((-self.point) as u32)?
        } else {
            let zeros = self.point as usize - at;
            let units = if whole.is_empty() { 0u64 } else { whole.parse().ok()? };
            units.checked_mul(10u64.checked_pow(zeros as u32)?)?.checked_mul(rate)?.checked_add(carry)?
        };
        (n > 0).then_some(n)
    }
}

pub(super) fn run(io: &mut Io<'_>, args: Args) -> Done {
    let wav = match &args.output {
        None => false,
        Some(p) => match p.extension().and_then(|e| e.to_str()) {
            Some("wav") => true,
            Some("csv") => false,
            _ => return Err(cannot_work(io, "expected a .wav or .csv output file")),
        },
    };
    let mut loaded = load(io, Form::Text, &args.path.paths)?;
    let mut probe = onsa_driver::probe_loaded(&mut loaded, &args.signal).map_err(|e| build_error(io, Form::Text, e))?;
    let Some(leaf) = probe.leaf.take() else {
        for (path, table) in &probe.misses {
            let error = resolve(table, path).expect_err("missed probe path");
            let _ = writeln!(io.err, "onsa: {}: {error}", args.signal);
        }
        return Err(Outcome::CannotWork);
    };
    if wav && !matches!(leaf.ty, Scalar::Float(_)) {
        return Err(cannot_work(io, "WAV requires a floating-point signal"));
    }
    let a = probe.emit(&loaded).map_err(|e| build_error(io, Form::Text, e))?;
    let settings = values(&a, &args.set).map_err(|e| cannot_work(io, e))?;
    let mut sources = sources::Sources::new(&a, &args.inputs).map_err(|e| cannot_work(io, e))?;
    let rate = sources.wav_rate.unwrap_or(48_000);
    let frames = args.seconds.frames(rate).ok_or_else(|| cannot_work(io, "--seconds gives an invalid frame count"))?;
    if !sources.missing.is_empty() {
        let _ = writeln!(io.err, "onsa: no --in for {} (zero or no events)", sources.missing.join(", "));
    }
    let width = leaf.width();
    let frame_size = 1 + leaf.count as usize * width;
    let expected = usize::try_from(frames)
        .ok()
        .and_then(|n| n.checked_mul(frame_size))
        .filter(|&len| len <= isize::MAX as usize)
        .ok_or_else(|| cannot_work(io, "probe output is too large"))?;
    let len = frames as usize * leaf.count as usize;
    let header = if wav {
        Some(wav_header(rate, leaf.count, len).ok_or_else(|| cannot_work(io, "WAV length or rate is too large"))?)
    } else {
        None
    };
    let result = a
        .run_probe(&loaded, &leaf, &sources.notes.clone(), |pipe| sources.send(pipe, rate, frames, &settings))
        .map_err(|e| build_error(io, Form::Text, e))?;
    if result.status.code() == Some(1) {
        io.err(&String::from_utf8_lossy(&result.stderr));
        return Err(Outcome::Problems);
    }
    if !result.status.success() || result.stdout.len() != expected {
        return Err(cannot_work(io, format!("probe host failed ({})", result.status)));
    }
    let samples = result
        .stdout
        .chunks_exact(frame_size)
        .flat_map(|frame| frame[1..].chunks_exact(width).map(|v| (frame[0] != 0).then(|| decode(leaf.ty, v))));
    let text = report(&args, &leaf, rate, len, samples, header)
        .map_err(|e| cannot_work(io, format!("cannot write {}: {e}", args.output.as_ref().unwrap().display())))?;
    io.out(&text);
    Ok(Outcome::Ok)
}

fn decode(ty: Scalar, bytes: &[u8]) -> ParamNumber {
    match ty {
        Scalar::Bool => ParamNumber::Bool(bytes[0] != 0),
        Scalar::Float(FloatKind::F32) => ParamNumber::Float(f32::from_ne_bytes(bytes.try_into().unwrap()).into()),
        Scalar::Float(FloatKind::F64) => ParamNumber::Float(f64::from_ne_bytes(bytes.try_into().unwrap())),
        Scalar::Int(k) => {
            let mut b = [0; 16];
            b[sources::int_bytes(bytes.len())].copy_from_slice(bytes);
            let x = i128::from_ne_bytes(b);
            let shift = if k.signed() { 128 - k.bits() } else { 0 };
            ParamNumber::Int(x << shift >> shift)
        }
    }
}

// Mono IEEE float, with an empty extension and the sample count in the fact chunk.
fn wav_header(rate: u32, count: u32, len: usize) -> Option<Vec<u8>> {
    let rate = rate.checked_mul(count)?;
    let len = u32::try_from(len).ok()?;
    let bytes = len.checked_mul(4)?;
    let mut h = b"RIFF".to_vec();
    h.extend(bytes.checked_add(50)?.to_le_bytes());
    h.extend(b"WAVEfmt ");
    h.extend(18u32.to_le_bytes());
    h.extend(3u16.to_le_bytes());
    h.extend(1u16.to_le_bytes());
    h.extend(rate.to_le_bytes());
    h.extend(rate.checked_mul(4)?.to_le_bytes());
    h.extend(4u16.to_le_bytes());
    h.extend(32u16.to_le_bytes());
    h.extend(0u16.to_le_bytes());
    h.extend(b"fact");
    h.extend(4u32.to_le_bytes());
    h.extend(len.to_le_bytes());
    h.extend(b"data");
    h.extend(bytes.to_le_bytes());
    Some(h)
}

fn csv(value: ParamNumber, ty: Scalar) -> String {
    match (value, ty) {
        (ParamNumber::Int(i), _) => i.to_string(),
        (ParamNumber::Bool(b), _) => u8::from(b).to_string(),
        (ParamNumber::Float(x), Scalar::Float(k)) => onsa_syntax::show_float(x, k.width()),
        _ => unreachable!(),
    }
}

const COLUMNS: usize = 64;
const FFT_LIMIT: usize = 4096;

fn report(
    args: &Args,
    leaf: &Leaf,
    rate: u32,
    len: usize,
    samples: impl Iterator<Item = Option<ParamNumber>>,
    header: Option<Vec<u8>>,
) -> io::Result<String> {
    let mut file = args.output.as_ref().map(std::fs::File::create).transpose()?.map(BufWriter::new);
    if let Some(f) = &mut file {
        match &header {
            Some(h) => f.write_all(h)?,
            None => writeln!(f, "{}", args.signal)?,
        }
    }
    let numeric = leaf.ty != Scalar::Bool;
    let mut window = Vec::new();
    let mut wave = vec![None; len.min(COLUMNS)];
    let mut stats = Stats::default();
    let mut missing = 0;
    for (i, sample) in samples.enumerate() {
        if let Some(f) = &mut file {
            if header.is_some() {
                let x = match sample {
                    Some(ParamNumber::Float(x)) => x as f32,
                    None => 0.0,
                    _ => unreachable!(),
                };
                f.write_all(&x.to_le_bytes())?;
            } else {
                writeln!(f, "{}", sample.map(|v| csv(v, leaf.ty)).unwrap_or_default())?;
            }
        }
        let Some(value) = sample else {
            missing += 1;
            continue;
        };
        let x = stats.add(value);
        let col = (i as u128 * wave.len() as u128 / len as u128) as usize;
        let (_, lo, hi) = wave[col].get_or_insert((x, x, x));
        *lo = lo.min(x);
        *hi = hi.max(x);
        if numeric && window.len() < FFT_LIMIT {
            window.push((x, 0.0));
        }
    }
    if let Some(f) = &mut file {
        f.flush()?;
    }
    let mut text = format!("{}  {}  {rate} Hz\n", args.signal, leaf.stage);
    if missing > 0 {
        writeln!(text, "no value yet for the first {missing} ticks").unwrap();
    }
    if missing < len {
        stats.show(&mut text, leaf.ty);
        waveform(&mut text, &wave, stats.unit(), leaf.ty == Scalar::Bool);
        if numeric {
            let nyquist = f64::from(rate) * f64::from(leaf.count) / 2.0;
            writeln!(text, "spectrum 0..{nyquist} Hz |{}|", spectrum(window)).unwrap();
        }
    }
    Ok(text)
}

#[derive(Default)]
struct Stats {
    n: usize,
    nan: usize,
    low: f64,
    high: f64,
    integers: Option<(i128, i128)>,
    scale: f64,
    sum: f64,
    squares: f64,
}

impl Stats {
    fn unit(&self) -> f64 {
        if self.scale > 0.0 { self.scale } else { 1.0 }
    }

    fn add(&mut self, value: ParamNumber) -> f64 {
        let x = match value {
            ParamNumber::Int(i) => {
                let (lo, hi) = self.integers.get_or_insert((i, i));
                *lo = (*lo).min(i);
                *hi = (*hi).max(i);
                i as f64
            }
            ParamNumber::Bool(b) => f64::from(b),
            ParamNumber::Float(x) => x,
        };
        // SPEC-GAP(S-1524): count NaNs separately and omit them from the other four statistics.
        if x.is_nan() {
            self.nan += 1;
            return x;
        }
        self.low = if self.n == 0 { x } else { self.low.min(x) };
        self.high = if self.n == 0 { x } else { self.high.max(x) };
        self.n += 1;
        // Keep sums in units of the largest finite magnitude so even the
        // square of a very large or very small signal stays representable.
        if x.is_finite() && x.abs() > self.scale {
            let ratio = self.scale / x.abs();
            if self.sum.is_finite() {
                self.sum *= ratio;
                self.squares *= ratio * ratio;
            }
            self.scale = x.abs();
        }
        let y = x / self.unit();
        self.sum += y;
        self.squares += y * y;
        x
    }

    fn show(&self, text: &mut String, ty: Scalar) {
        let range = match (ty, self.integers) {
            (_, Some((lo, hi))) => format!("min {lo}  max {hi}"),
            (Scalar::Float(k), _) if self.n > 0 => {
                let [lo, hi] = [self.low, self.high].map(|x| onsa_syntax::show_float(x, k.width()));
                format!("min {lo}  max {hi}")
            }
            (Scalar::Bool, _) => format!("min {}  max {}", self.low, self.high),
            _ => "min NaN  max NaN".into(),
        };
        let rms = self.unit() * (self.squares / self.n as f64).sqrt();
        let mean = self.unit() * (self.sum / self.n as f64);
        writeln!(text, "{range}  rms {rms:?}  mean {mean:?}  NaN {}", self.nan).unwrap();
    }
}

// One sample per column, with the range of the whole interval behind it.
fn waveform(text: &mut String, wave: &[Option<(f64, f64, f64)>], scale: f64, boolean: bool) {
    text.push_str("waveform\n");
    let level = |x: f64| ((x / scale).clamp(-1.0, 1.0) * 4.0).round() as i32;
    let bottom = if boolean { 0 } else { -4 };
    for row in (bottom..=4).rev() {
        text.push('|');
        for &column in wave {
            text.push(match column {
                None => ' ',
                Some((_, _, 1.0)) if boolean && row == 4 => '1',
                Some((_, 0.0, _)) if boolean && row == 0 => '0',
                Some((x, _, _)) if x.is_nan() && row == 0 => '?',
                Some((x, _, _)) if level(x) == row => '*',
                Some((_, lo, hi)) if (level(lo)..=level(hi)).contains(&row) => '·',
                _ => ' ',
            });
        }
        text.push_str("|\n");
    }
}

// Radix-2 FFT of the first available samples. Pad short windows to a power of two.
fn spectrum(mut data: Vec<(f64, f64)>) -> String {
    if data.iter().any(|v| !v.0.is_finite()) {
        return "NaN".into();
    }
    let peak = data.iter().map(|v| v.0.abs()).fold(0.0, f64::max);
    if peak > 0.0 {
        for v in &mut data {
            v.0 /= peak;
        }
    }
    let n = data.len().next_power_of_two();
    data.resize(n, (0.0, 0.0));
    for i in 1..n {
        let j = i.reverse_bits() >> (usize::BITS - n.ilog2());
        if i < j {
            data.swap(i, j);
        }
    }
    let mut size = 2;
    while size <= n {
        for k in 0..size / 2 {
            let (sin, cos) = (-std::f64::consts::TAU * k as f64 / size as f64).sin_cos();
            for block in data.chunks_exact_mut(size) {
                let (a, b) = block[k];
                let (c, d) = block[k + size / 2];
                let (re, im) = (c * cos - d * sin, c * sin + d * cos);
                block[k] = (a + re, b + im);
                block[k + size / 2] = (a - re, b - im);
            }
        }
        size *= 2;
    }
    let bins = &data[..=n / 2];
    let mut peaks = vec![0.0_f64; bins.len().min(COLUMNS)];
    for (i, &(re, im)) in bins.iter().enumerate() {
        let col = i * peaks.len() / bins.len();
        peaks[col] = peaks[col].max(re.hypot(im));
    }
    let max = peaks.iter().copied().fold(f64::MIN_POSITIVE, f64::max);
    let bars = [' ', '▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];
    peaks.into_iter().map(|x| bars[(8.0 * (x / max).sqrt()).round() as usize]).collect()
}

// In Config then Params order (§14.2), including the defaults supplied by the host.
fn values(a: &onsa_driver::Audition, set: &[(String, String)]) -> Result<Vec<u8>, String> {
    let flow = &a.plan.flows[0];
    let inputs = &a.module.flows[flow.flow].inputs;
    let mut given = sources::assignments(set, "--set", |k| {
        let name = &flow.knobs.rows.as_ref()?.iter().find(|p| p.id == k && k != p.name)?.name;
        inputs
            .iter()
            .any(|(_, n, _)| n == k)
            .then(|| format!("ambiguous --set `{k}`: input `{k}` and the knob id of input `{name}`"))
    })?;
    let mut missing = a.missing_sets(set);
    let mut unavailable = vec![];
    let mut out = vec![];
    let mut fields: Vec<_> = flow.init.iter().map(|(n, t)| (n.as_str(), *t, None)).collect();
    flow.param_fields(&a.module, |name, ty, _, meta| fields.push((name, ty, meta)));
    for (name, ty, meta) in fields {
        let width = onsa_core::size_align(&a.module, ty).0 as usize;
        let knob = match &meta {
            Some(Param(p)) => Some(*p),
            _ => None,
        };
        let key = knob.map_or(name, |p| p.id.as_str());
        let kind = a.module.tys.kind(ty);
        let supplied = if matches!(meta, Some(Host(_))) { None } else { given.remove(key) };
        if matches!(kind, onsa_core::TyKind::Char) {
            let error = format!("--set cannot supply Char input `{key}` in this version");
            if supplied.is_some() {
                return Err(error);
            }
            // Report the more specific Char error only.
            missing.retain(|&n| n != key);
            unavailable.push(error);
            continue;
        }
        let value = if let Some(s) = supplied {
            let invalid = || format!("invalid --set `{key}={s}`");
            if let Some(e) = knob.and_then(|p| p.enumeration.as_ref()) {
                let mut hits = e.variants.iter().filter(|v| v.label.eq_ignore_ascii_case(s.trim()));
                let id = hits.next().ok_or_else(invalid)?.id;
                if hits.next().is_some() {
                    return Err(invalid());
                }
                ParamNumber::Int(id.into())
            } else {
                sources::number(kind, s).ok_or_else(invalid)?
            }
        } else {
            match meta.and_then(|m| m.default_value(&a.module)) {
                Some(KnobDefault::Scalar(x)) => x,
                Some(KnobDefault::Variant(id)) => ParamNumber::Int(id.into()),
                None => continue,
            }
        };
        if let Some(p) = knob {
            use ParamNumber::*;
            let inside = match (value, p.number(ParamKey::Min), p.number(ParamKey::Max)) {
                (_, None, None) => true,
                (Int(x), Some(Int(lo)), Some(Int(hi))) => (lo..=hi).contains(&x),
                (Float(x), Some(Float(lo)), Some(Float(hi))) => (lo..=hi).contains(&x),
                _ => false,
            };
            if !inside {
                return Err(format!("--set `{key}` is out of range"));
            }
        }
        sources::put(&mut out, width, value);
    }
    sources::check_unused(&given, "--set")?;
    if !missing.is_empty() {
        unavailable.push(format!("missing --set for {}", missing.join(", ")));
    }
    if !unavailable.is_empty() {
        return Err(unavailable.join(". "));
    }
    Ok(out)
}
