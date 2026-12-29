# std の部品の doc コメントと仕様の字の案（M11-04 U1）

出所: 決定 S-1519（補いを含む）・S-1536・S-1541（族の規則）・S-1543・S-1545、字の監査と審査の要点（`target/notes/307/m1104/`）、`std/dsp.onsa` の `smooth`・`line` の doc、案のコード `tasks/usability/std/`。
`spec/`・`std/` はまだ直さない。字を当てた仕様の写しは `target/notes/307/m1104/u1/patched/spec/`、差分は `u1/spec.diff`。

## 1. 足す部品

置き場所は全て `std.dsp`（`std/dsp.onsa`）。宣言の行の後の本体は書かない。

### smooth_now

```onsa
/// Follows `x` as `smooth` does, but starts from `x` instead of 0: the first
/// output is `x`, and so is the first one after `reset` and `reset_if~`. Use
/// it for a knob: nothing slides up from 0 when the sound starts.
/// `time` is the time constant in seconds. With `T = time * sample_rate()`
/// and `k = 1 / (1 + T)`, each later output is `previous + k * (x - previous)`,
/// so a constant finite `x` is given back exactly from the first sample.
/// When `time` is not greater than 0 (a NaN included), the output equals `x`.
/// Rounding can stop the output near a new `x`, and the gap grows with
/// `time`. Use `line_now` to arrive exactly.
/// In the default `strict` mode, subnormals can persist in the state during
/// silence. `strict-ftz` flushes them to zero.
/// While `time` is greater than 0, a NaN or an infinity in `x`, or an overflow
/// of `x - previous`, persists until `reset` or `reset_if~`.
pub flow smooth_now(x: F32 at sample, time: F32 at param) -> F32 at sample
```

### line_now

```onsa
/// Moves to `x` along a straight line that takes `time` seconds, as `line`
/// does, but starts from `x` instead of 0: the first output is `x`, and so is
/// the first one after `reset` and `reset_if~`. Use it for a knob or a switch
/// that has to arrive: a mix that ends at exactly 0 or 1.
/// Each time `x` changes, a new line starts from the current output and
/// arrives at exactly `x` on the n-th sample, where n is
/// `time * sample_rate()` rounded to the nearest whole number. The sample
/// where `x` changes is the first of the line.
/// When n is 0 (`time` not greater than 0, or a NaN, included), the output is
/// `x` at once.
/// `time` is read when `x` changes: a later change of `time` alone does not
/// alter the line in progress.
/// While `x` changes at every sample, the line restarts each time and lags
/// behind: use `smooth_now` for a signal that keeps moving.
/// When `x` becomes a NaN or an infinity, the output is not finite until a
/// line to a finite `x` arrives.
pub flow line_now(x: F32 at sample, time: F32 at param) -> F32 at sample
```

### rise

```onsa
/// True on each sample where `x` turns from false to true, for one sample.
/// `x` counts as false before the first sample, so an `x` that is true from
/// the start gives true on the first sample, and again after `reset` and
/// `reset_if~`.
/// Compare first: `rise~(clock > 0.5)`. For pulses made of events use `trig`:
/// an event value holds until the next event, so two true events in a row
/// give one rise.
pub flow rise(x: Bool at sample) -> Bool at sample
```

### hermite

```onsa
/// Four-point cubic interpolation (Catmull-Rom, also called Hermite) between
/// `b` at `t = 0` and `c` at `t = 1`. `a` is the point before `b` and `d` the
/// point after `c`, all evenly spaced. It computes
///
///     c1 = 0.5 * (c - a)
///     c2 = a - 2.5 * b + 2.0 * c - 0.5 * d
///     c3 = 0.5 * (d - a) + 1.5 * (b - c)
///     ((c3 * t + c2) * t + c1) * t + b
///
/// At `t = 0` the result equals `b` when all four points are finite and `c1`,
/// `c2` and `c3` do not overflow. For `t` from 0 to 1 the result can go past
/// the four points by up to an eighth of their range.
/// A NaN or an infinity in any argument gives a result that is not finite.
pub rt fn hermite[T: Float](a: T, b: T, c: T, d: T, t: T) -> T
```

### wrap01

```onsa
/// The fractional part of `x`, in [0, 1) for every finite `x`: a phase that
/// went past either end comes back. `x - floor(x)` alone rounds to 1.0 for a
/// tiny negative `x`, which is out of range as the place in a table; this
/// function gives 0 there.
/// For a NaN or an infinity the result is a NaN.
pub rt fn wrap01[T: Float](x: T) -> T
```

### amp_to_db

```onsa
/// Linear amplitude to decibels: 20 * log10(amp), the inverse of `db_to_amp`.
/// 0 gives negative infinity and a negative `amp` gives a NaN. An infinity
/// that enters a recursive filter or `smooth` stays there, so for a meter or a
/// detector set a floor first: `amp_to_db(max(level, 1.0e-6))` stops at
/// -120 dB.
pub rt fn amp_to_db(amp: F32) -> F32
```

### key_to_hz

```onsa
/// The frequency in Hz of a MIDI key in equal temperament, with key 69 at
/// 440 Hz. A fraction of a key is a fraction of a semitone: add a bend or a
/// glide in semitones before the call. For another tuning, scale the result.
/// The result is not limited: keep it below half the sample rate.
pub rt fn key_to_hz(key: F32) -> F32
```

### DelayLine

```onsa
/// The last `N` values of a signal, to be read at as many places as needed:
/// echoes with two heads, early reflections, a chorus. One `DelayLine` for
/// several readings takes the memory of one `vdelay~`.
/// `N` is at least 1: with `N = 0` the first `push` panics.
///
/// Keep it in the state of a flow and push once in every sample. The type
/// has to be written:
///
///     let tape: DelayLine[F32, 48000] = prev~(^tape).push(x)
///     0.5 * tape.read(d1) + 0.5 * tape.read(d2)
///
/// A place counts samples back from the last one pushed. After the push
/// above, when `N` is at least `MAX + 1` and `d` has the type of the signal,
/// `tape.read(d)` equals `vdelay~(x, d, MAX)` for `1 <= d <= MAX` while the
/// samples are finite; `d` may also be 0.
///
/// In a feedback loop read the old line first and push last. The newest value
/// in it is already one sample old, so subtract 1 from the delay:
///
///     let old: DelayLine[F32, 48000] = prev~(^tape)
///     let y = old.read(d - 1.0)
///     let tape = old.push(x + 0.5 * y)
///
/// A reading of `old` written after the `push`, and an array of lines pushed
/// at once, may copy the whole array in every sample (`onsa build` notes the
/// source line). For several channels, give each a flow with a
/// line of its own (`par`).
///
/// To put a long line in bulk memory, mark with `@mem(bulk)` the `let` where
/// `prev~` is written: `tape` in the first form, `old` in a feedback loop.
///
///     @mem(bulk) let tape: DelayLine[F32, 48000] = prev~(^tape).push(x)
///
///     @mem(bulk) let old: DelayLine[F32, 48000] = prev~(^tape)
///     let y = old.read(d - 1.0)
///     let tape = old.push(x + 0.5 * y)
///
/// Before the first push, and after `reset` and `reset_if~`, every value is
/// `T.default()` (0 for a number).
/// A NaN or an infinity pushed into the line stays there until `N` more
/// pushes, or `reset` or `reset_if~`.
pub struct DelayLine[T, const N: U32]: Default

impl[T: Copy, const N: U32] DelayLine[T, N] {
  /// The line one sample later, with `x` as its newest value.
  pub rt fn push(self, x: T) -> DelayLine[T, N]

  /// The value `k` samples back, as it was pushed: 0 is the newest, `N - 1`
  /// the oldest, and a larger `k` gives the oldest.
  pub rt fn tap(self, k: U32) -> T
}

impl[T: Float, const N: U32] DelayLine[T, N] {
  /// Between two samples on a straight line, computed as `vdelay~` does:
  /// `(1 - f) * tap(k) + f * tap(k + 1)`, where `k` is the whole part of the
  /// place and `f` the rest, found in the type of `d` and converted to `T`
  /// (the sum is in `T`). `d` is kept between 0 and `N - 1`, and a NaN
  /// counts as 0.
  /// `tap(k + 1)` is used even when `f` is 0, so a NaN or an infinity there
  /// gives a NaN.
  /// A `d` with a fraction takes off the high end: at most 0.7 dB at an eighth
  /// of the sample rate and 3 dB at a quarter, when it is half way between
  /// two samples.
  /// `d` has its own type, `F32` or `F64`, so a bare literal has none (E0405):
  /// use `tap` for a whole number of samples. An `F32` place is coarse on a
  /// long line (steps of 1/256 sample near 48000), so move a long delay by
  /// small fractions with an `F64` place.
  pub rt fn read[P: Float](self, d: P) -> T

  /// Between two samples on a curve through four (`hermite` of `tap(k - 1)`,
  /// `tap(k)`, `tap(k + 1)` and `tap(k + 2)`), which keeps more of the high end
  /// than `read`: at most 0.1 dB off at an eighth of the sample rate and 1.1
  /// dB at a quarter. `d` as in `read`. At the two ends of the line the value
  /// at that end stands in for the missing one.
  /// All four values are used even at a whole place, so a NaN or an infinity
  /// in any of them gives a result that is not finite.
  pub rt fn read4[P: Float](self, d: P) -> T
}
```

### dot

```onsa
/// The inner product of `a` and `b`: `a[0] * b[0]`, then each later
/// `a[i] * b[i]` added in order, with the same bits as `sum(par …)` over the
/// products. `T.ZERO` for two empty spans.
/// Panics if the lengths differ, before any element is read. An integer
/// overflow panics.
/// A NaN or an infinity goes into the result by the arithmetic; nothing is
/// kept between calls.
/// Inside a call of a function or a flow marked `@fp(relaxed)`, this order and
/// the exactness are not promised (spec §15.5).
pub rt fn dot[T: AnyNum](a: Span[T], b: Span[T]) -> T
```

## 2. 既にある doc の直し

### smooth（`std/dsp.onsa`）

今:

```
/// The output starts from 0, and again after `reset` and `reset_if~`. A
/// smoothed frequency therefore rises from 0 Hz: to avoid that at every note,
/// keep its smoother outside the part that is reset.
```

新:

```
/// The output starts from 0, and again after `reset` and `reset_if~`. A
/// smoothed knob or frequency therefore rises from 0: to avoid that, use
/// `smooth_now`, or keep its smoother outside the part that is reset.
```

### line（`std/dsp.onsa`）

今:

```
/// The output starts from 0, and again after `reset` and `reset_if~`, so
/// `line~(1.0, 0.01)` is a fade-in of 10 ms.
```

新:

```
/// The output starts from 0, and again after `reset` and `reset_if~`, so
/// `line~(1.0, 0.01)` is a fade-in of 10 ms.
/// For a knob or a switch that must not fade in, use `line_now`.
```

### magnitude_at（`std/dsp/test.onsa`）

今:

```
/// Magnitude of the DFT of `xs` at `freq` (|X(f)|, unnormalized), computed
/// with the Goertzel algorithm in F64 and rounded to F32.
```

新:

```
/// Magnitude of the DFT of `xs` at `freq` (|X(f)|, unnormalized), computed
/// with the Goertzel algorithm in F64 and rounded to F32.
/// A sine of amplitude A with a whole number of periods in `xs` gives about
/// A * n / 2 at its frequency (n = `xs.len()`, 0 < freq < sample_rate / 2):
/// divide by n / 2.
```

## 3. 仕様の差し替え

差分の全体は `target/notes/307/m1104/u1/spec.diff`。要点:

| 節 | 今 | 新 |
|---|---|---|
| §17.4 | `use std.math.floor` と `use std.dsp.smooth` | `use std.dsp.{line, smooth_now, wrap01}` |
| §17.4 | `wrap01` の定義（3 行） | 消す |
| §17.4 | `(f1 + f2) * smooth~(gain, 0.01)` | `(f1 + f2) * smooth_now~(gain, 0.01) * line~(1.0, 0.01)` |
| §17.4 の地の文 | `saw` `resonator` `smooth` はインスタンス、`wrap01` `floor` は関数 | `saw` `resonator` `smooth_now` `line` はインスタンス、`wrap01` は関数 |
| §17.6 | `use std.math.exp2` と `midi_to_hz` の定義 | `use std.dsp.key_to_hz`、定義は消す |
| §17.6 | `midi_to_hz(note)` | `key_to_hz(note as F32)` |
| §17.6 の注 | smooth により 10 ms で減衰する | smooth_now により 10 ms で減衰する |
| §19.1 | 長いサンプル列を扱う遅延と読み出し … API を見直す | `vdelay~` の位置の型の項（差分） |
| §11.4 | 値の型と読み出す位置の型を分けて長い遅延を扱うことは §19.1 に挙げた。 | 値の型と位置の型を分けて読むのは `std.dsp` の `DelayLine`。`vdelay~` の位置の型は §19.1。 |
| §11.9 | 比を持たない平滑は `std.dsp` の `smooth` と `line`。 | `smooth`・`line` と、最初の値から始まる `smooth_now`・`line_now`。 |

### 親の決め（2026-12-29、307 回目。差分に入れた）

1. §17.4 の `echo` の `let line = vdelay~(…)`: §17.3・§17.4 の `voice` と同じモジュールに置くと、`use std.dsp.line` とぶつかって E0304。`tests/spec/examples/voice.onsa` は同じファイルに置いている。
   決め: (a)。`@mem(bulk) let tail = vdelay~(^y, d, MAX_ECHO)`、`let y = x + feedback * tail`（地の文は束縛名を引かない。`spec/tools.md` §6 の `onsa probe dsp.echo.tail` はこの名で正しくなる）。案: (a) 束縛の名を替える（例 `tail`。§12.4 の別の例の `let line` はそのままでよい）、(b) 名は替えず、事例の `echo` を別のファイルに分ける。(a) の形は、確かめの写し `u1/ex17/` で `check` と `fmt --check` が通った。
2. §11.8 の例の `wrap01`: §17.4 の定義を消すと、仕様に `wrap01` の定義が無くなる。決め: 例の `use std.test.{check, gen}` の前に `use std.dsp.wrap01` の行を足す。そうすると `tests/spec/test/check.onsa` の `wrap01 of a tiny negative number is 1.0` は std の `wrap01` では成り立たない（0 になる）。

## 4. 同じ決定で直す要のある他の文（実装の単位で）

- §17.4 の写し: `tests/spec/examples/voice.onsa`（`use`・`wrap01`・最後の行・`midi_to_hz`・注。`check_spec_examples.py` は仕様の塊がそのまま事例にあることを求める）。
- その golden: `tests/golden/core/voice.core`、`tests/golden/interface/voice.txt`、`tests/golden/c/voice.trap.c`・`voice.poison.c`（と `.h`）、`voice` の graph の golden。
- §17.4 を写した物で、決定が直せと言っていないもの（直すかは親）: `tests/conformance/voice.onsa`（頭の注と本体が `smooth`・`wrap01`）、`examples/voice_host/dsp.onsa`、`crates/onsa_core/src/tests.rs`（自前の `smooth`、変更は要らない見込み）。
- §17.6 の写し: `tests/host/poly_new_c.onsa`（頭の注「The methods are the text of §17.6」、`midi_to_hz` と事例 `midi_to_hz of the note`）。
- `tests/spec/test/check.onsa` の頭の注「`wrap01` is the function of §17.4 (`x - floor(x)`)」と本体（仕様の塊がそのまま要るので `use std.dsp.wrap01` を足し、自前の `wrap01` と `use std.math.floor` を消す。`wrap01 of a tiny negative number is 1.0` は 0.0 にするか消す）。
- `crates/onsa_sema/src/flow_tests.rs` の `voice_instances_are_named`（名の列 `["src","f1","f2","_out.smooth_0"]` と数 4）と `echo_vdelay_from_const` の `"line"`。
- `tests/spec/examples/voice.onsa` の `echo` の `let line`（golden の `line.buf` なども変わる）と `use std.math.exp2`。任意: `tests/golden/core/echo.onsa`、`tests/conformance/echo.onsa`・`mem_bulk_echo.onsa`（`echo` の写し。`std.dsp.line` を使わないので直すかは親）。
- 記録: S-1519 の頭の `spec` に §11.4・§11.8・§11.9・§17.6 を足す。S-1436 の「性質と §17.4 の関数は変えない」に補いを一行。
- `tasks/usability/std/`（案の実装とテストは決定より前の形: 始まりの印が NaN、位置が `F64`、`dot` 無し、素のリテラルの位置）。
- `std/dsp.onsa` の `lin_up16`・`32`・`64` の doc の「For smoothing without a rate change, use `smooth` or `line`.」（`_now` を足すかは親）。
- `tasks/manual.md`: S-1519 の「手引きの見本にする」（ADSR・PolyBLEP・フィルター・LFO・乱数・多声の割り当て、拍を割る部品）の行が無い。
