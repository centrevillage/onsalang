# `std.transport` の `Head` と `playhead~` の doc と、手引きの項の字の案（M11-04 U3）

出所: 決定 S-1542（本文と 2026-12-30 の補い）・S-1541（族の規則）・S-1449、案の差分 [`probe/std_transport.patch`](probe/std_transport.patch) の doc、[`README.md`](README.md)、審査の扱い `target/notes/307/m1104/review_summary.md` の「U3」と試し `u3adv/`。
`std/`・`tasks/manual.md`・`spec/` はまだ直さない。

## 1. 足す宣言と doc

置き場所は `std.transport`（`std/transport.onsa`）。本体は案の差分のまま（`Head` に `Default` を足すだけ）。`playhead` の宣言の行の後の本体は書かない。

### Head

```onsa
/// Where the song is at a sample, given by `playhead~`.
pub struct Head: Default {
  /// Quarter notes from the head of the song, a thousandth of a sample ahead.
  beat: F64,
  /// True from a Start or a Continue until a Stop.
  playing: Bool,
}
```

### playhead

```onsa
/// The beat of each sample. `@host(beat)` is the beat of the first sample of a
/// call only; between, this counts samples at `tempo` from the last new `beat`
/// or `tempo`, or from where playing starts.
/// Pass on the three inputs as the flow that is exported got them:
///
///   let now = transport.playhead~(t, beat, tempo)
///   let step = floor(now.beat * 4.0)     // sixteenths
///
/// The beat is a thousandth of a sample ahead. A host gives a rounded beat
/// (CLAP: a whole number of 2^-31 of a beat), so without it a step that begins
/// exactly on a sample would begin on that sample or the next, by the sizes of
/// the calls. With it, a step begins on the first sample that is at most a
/// thousandth of a sample before it.
/// With CLAP this can fail for a very slow `tempo` (below about 1.3 BPM at
/// 48 kHz; the limit grows with the sample rate).
/// Keep the beat as F64: as an F32 it can be off by more than a sample after
/// beat 1024 (48 kHz, 120 BPM).
/// While playing, the beat goes back only when the `beat` given is smaller
/// than the one given before, by however little (a loop, a jump). Otherwise,
/// when the host places the song behind the count (a tempo that fell inside a
/// call), the beat waits until the song has caught up, so no step begins twice.
/// While not playing it is the `beat` of the call, still ahead: a Stop inside
/// a call takes it back to the beat of the first sample of that call.
/// A loop no longer than a call may not be seen, even when the host splits the
/// calls at its ends: calls can give the same `beat` every time, and the beat then
/// runs on past the loop until a Stop.
/// After `reset` and `reset_if~` it counts as not playing until the next Start
/// or Continue.
/// `beat` and `tempo` are not checked (the wrappers of `onsa build` give
/// finite ones, spec §14.3). After a NaN or an infinity while playing, the beat
/// can stay held or not finite when the inputs are finite again, until a smaller
/// `beat`, a Stop, `reset` or `reset_if~`.
/// It computes in F64: where the FPU does single precision only (Cortex-M4F),
/// that is done in software and is slow.
pub flow playhead(
  t: Event at event,
  @host(beat)
  beat: F64 at param,
  @host(tempo)
  tempo: F64 at param,
) -> Head at sample
```

族の規則の当て方: 5（有限でない値の後）は `beat`・`tempo` の段落、`reset` の後はその前の文。6（長さと位置）と 7（足す順）は当たる引数が無い。

## 2. 手引きの項（`tasks/manual.md` の「書くこと」に足す一項）

今: 無し。

新:

```
- **拍で鳴らすシーケンサー（S-1542）:** 拍は `std.transport` の `playhead~` で作り（`t`・`beat`・`tempo` は export する flow が受けたまま渡す）、`now.beat` は `F64` のまま割る（16 分は `floor(now.beat * 4.0)`）。
  `now.playing` の間に、段が変わった所、ループで拍が戻った所（`now.beat < prev~(now.beat)`）、再生が始まった所で鳴らす。段の変わり目だけを見ると、一段に収まるループは二回目から鳴らない。
```

## 3. 同じ決定で直す要のある他の文

| 所 | 今の字 | 扱い |
|---|---|---|
| `std/transport.onsa` の頭の doc | `The play state of the host (spec §11.11): Start, Stop and Continue as events. The tempo and the position come as `@host` inputs (§11.7).` | 誤りにはならないが、サンプルごとの拍を指さない。字は決定に無い（下の問い 2） |
| `crates/onsa_tests/tests/data/worklet/transport_steps/main.onsa` の注と本体 | `// §11.7, §14.3, S-1495. A click at each sixteenth note.`（本体は毎サンプル足す書き方） | 包みのテストとしては正しく、決定は直せと言わない。そのまま |
| `decisions/S/S-1542.md` の補い（親） | 決定 2「どの包みと区切り方でも同じサンプルで変わる」、決定 3「止まっている間は、渡された拍のまま」 | 補いに足す: 遅いテンポの条件、S-1541 の 4 の例外（`F64`）、`Head: Default`、止まっている間も千分の一サンプル先 |
| `spec/` | §11.11「テンポと位置は `param` の入力で渡す（export では `@host`、§11.7）。」、§14.3「位置の飛びと繰り返しは写さない（`@host(beat)` で読む）。」 | 不正確にならない。直さない |

## 問い（決定から字が一つに決まらない所）

1. `F64` の費用の行に数（見積もり 48 kHz・168 MHz で 1 コアの 1 割前後、実機では測っていない）を入れるか。案は数を入れない。
2. `std/transport.onsa` の頭の doc に `playhead~` を足すか。足すなら字が要る。
