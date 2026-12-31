//! The tests of `.reset_if~(r)` on the evaluator (W7-10 U2e; §11.10, §11.9, S-1186, S-1218, S-1222, S-1228) and of a head input slower than the W of a `.when~`: the part is put back at the tick of its condition, after
//! the slower stages wrote (not those a `when~` inside runs in its W, `reset_order_tests`) and before the first work of a stage that is not slower, once a frame before the first run of an `.up~`, and at a stopped frame of a `when~` inside; the phase
//! counters and what a `when~` remembers go on. The values are worked out by hand from the spec, in the comment of each test. `slot(f)` writes `s` at `sample / 2` (its grid) and counts the frames in `n`: 100 s + n.

use super::expr_tests::{def_named, with_checked};
use super::flow::Instance;
use super::sema_view::View;
use super::state_tests::{f32s, same};
use super::value::Value;

pub(super) const HEADS: &str = "flow acc(f: F32 at param) -> F32 at sample {
  let n = f + prev~(^n)
  n
}
flow slot(f: F32 at param) -> F32 at sample {
  let s = acc~(f).down~(2)
  let n = prev~(^n) + 1.0
  (s at sample) * 100.0 + n
}
flow slot4(f: F32 at param) -> F32 at sample {
  let s = acc~(f).down~(4)
  let n = prev~(^n) + 1.0
  (s at sample) * 100.0 + n
}
flow cnt() -> F32 at sample {
  let n = prev~(^n) + 1.0
  n
}
flow g2(x: F32 at (sample * 2)) -> F32 at sample { x[0] + x[1] * 10.0 }
flow sl(p: F32 at (sample / 2)) -> F32 at sample {
  let h = p + 1.0
  h at sample
}
";

/// The outputs of the flow `name` of `HEADS` and `src` for one call of `process` of the `sample` columns `cols` (by the input name, 0 and 1) and the `param` input `p`.
pub(super) fn outs(src: &str, name: &'static str, p: Option<bool>, cols: &[(&'static str, &[u8])]) -> Vec<f32> {
    let src = format!("{HEADS}{src}");
    let cols: Vec<(&'static str, Vec<Value>)> =
        cols.iter().map(|(n, c)| (*n, c.iter().map(|b| Value::Bool(*b == 1)).collect())).collect();
    with_checked(&src, true, move |a| {
        let mut me = Instance::init(View::new(a), def_named(a, name), 48000.0, &[], None).expect("init");
        let given: Vec<(&str, &[Value])> = cols.iter().map(|(n, c)| (*n, &c[..])).collect();
        let params: Vec<(&str, Value)> = p.map(|p| ("p", Value::Bool(p))).into_iter().collect();
        f32s(&me.process(&params, &given, cols[0].1.len(), None).expect("process"))
    })
}

#[test]
fn a_reset_at_a_frame_of_the_grid_comes_after_the_slower_stage_wrote_and_one_between_leaves_the_field_as_written() {
    // W = P = `sample`: r at the frame 4 (a grid): the grid writes s = 3, the reset takes n and the child back and leaves the field s (S-1567): 301 302, then the grid 6 gives s = 1 from the reset state, n = 3. r at
    // the frame 3 (no grid): s stays 2 until the grid 4 writes 1 (the counter did not move): 201, 102 103 204 205.
    let src = "flow top(r: Bool at sample) -> F32 at sample { slot~(1.0).reset_if~(r) }";
    same(
        &outs(src, "top", None, &[("r", &[0, 0, 0, 0, 1, 0, 0, 0])]),
        &[101.0, 102.0, 203.0, 204.0, 301.0, 302.0, 103.0, 104.0],
    );
    same(
        &outs(src, "top", None, &[("r", &[0, 0, 0, 1, 0, 0, 0, 0])]),
        &[101.0, 102.0, 203.0, 201.0, 102.0, 103.0, 204.0, 205.0],
    );
}

#[test]
fn a_reset_outside_a_when_puts_back_the_stopped_frames_and_the_held_output_and_one_inside_only_the_frames_that_run() {
    // c = 1 1 0 1 0 0 1 1 (the runs 0 .. 4 at the frames 0 1 3 6 7), r = 0 0 1 1 0 1 0 0. Outside: the stopped frame 2 resets (the held output 0); the run 2 at the frame 3 is a grid of the part, which the `when~` runs in
    // its W: the part is put back before it (S-1228), and it writes s = 1 from the start: n = 1, 101; the frame 4 holds 101; the stopped frame 5 is reset to 0; the run 3 (no grid) is n = 1 with the field s = 1 left (S-1567): 101;
    // the run 4 (a grid) s = 1, n = 2: 102. Inside: the stopped frames are not reset: the frame 2 holds 102; the run 2 (a grid) writes s = 2 and then the reset leaves it: 201, held at 4 and 5; the run 3 is 202; the run 4 is s = 1,
    // n = 3: 103.
    let cols: [(&str, &[u8]); 2] = [("c", &[1, 1, 0, 1, 0, 0, 1, 1]), ("r", &[0, 0, 1, 1, 0, 1, 0, 0])];
    let outside =
        "flow top(c: Bool at sample, r: Bool at sample) -> F32 at sample { slot~(1.0).when~(c).reset_if~(r) }";
    let inside = "flow top(c: Bool at sample, r: Bool at sample) -> F32 at sample { slot~(1.0).reset_if~(r).when~(c) }";
    same(&outs(outside, "top", None, &cols), &[101.0, 102.0, 0.0, 101.0, 101.0, 0.0, 101.0, 102.0]);
    same(&outs(inside, "top", None, &cols), &[101.0, 102.0, 102.0, 201.0, 201.0, 201.0, 202.0, 103.0]);
}

#[test]
fn a_reset_at_sample_over_two_comes_before_the_stage_that_a_when_inside_moves_to_its_w() {
    // `slot4` writes s at `sample / 4` of the grid of the part, which the `when~` runs in its W (`sample`), a stage after R; p is read at the frames 0 2 4 6 (`sample / 2`). c = 1 1 0 1 1 0 1 1: the runs at the frames 0 1 3 4 6 7,
    // the grid of the part at the runs 0 and 4 (the frames 0 and 6), where the reset comes first (S-1228) and s = 1 is written from the start; n starts again at each even frame: 101 102, the stopped frame 2 is reset to 0,
    // 101 (the frame 3, n from the reset at 2, the field s left, S-1567), 101, held 101 at 5, 101 102.
    let src = "flow top(c: Bool at sample, p: Bool at param) -> F32 at sample { slot4~(1.0).when~(c).reset_if~(p at (sample / 2)) }";
    same(
        &outs(src, "top", Some(true), &[("c", &[1, 1, 0, 1, 1, 0, 1, 1])]),
        &[101.0, 102.0, 0.0, 101.0, 101.0, 101.0, 101.0, 102.0],
    );
}

#[test]
fn a_reset_inside_or_outside_an_up_is_once_a_frame_before_the_first_of_its_runs() {
    // `cnt` gives 1 2 3 ... at its runs, two a frame: g2 = e0 + 10 e1 = 21 43 65 ...; r at the frames 2 and 5 starts the runs of that frame again: 21 43 21 43 65 21, in both orders (a reset before each run would give 11).
    let want = [21.0, 43.0, 21.0, 43.0, 65.0, 21.0];
    let r: [(&str, &[u8]); 1] = [("r", &[0, 0, 1, 0, 0, 1])];
    let inner = "flow top(r: Bool at sample) -> F32 at sample { g2~(cnt~().reset_if~(r).up~(2)) }";
    let outer = "flow top(r: Bool at sample) -> F32 at sample { g2~(cnt~().up~(2).reset_if~(r)) }";
    same(&outs(inner, "top", None, &r), &want);
    same(&outs(outer, "top", None, &r), &want);
    // A `when~` between, c = 1 1 0 0 1 1 and r at the frame 3: the stopped frame 2 reads the last value 4 twice (44), the stopped frame 3 is reset to [0; 2] (S-1222), and the runs start again: 21 43.
    let held =
        "flow top(c: Bool at sample, r: Bool at sample) -> F32 at sample { g2~(cnt~().up~(2).when~(c).reset_if~(r)) }";
    same(
        &outs(held, "top", None, &[("c", &[1, 1, 0, 0, 1, 1]), ("r", &[0, 0, 0, 1, 0, 0])]),
        &[21.0, 43.0, 44.0, 0.0, 21.0, 43.0],
    );
}

#[test]
fn a_head_input_slower_than_w_is_read_by_the_part_at_the_tick_of_its_own_grid() {
    // q = 1 1 2 2 3 3 ... (the frame / 2 + 1); c = 0 1 1 0 0 1 1 1 0 1 1 1: the runs at the frames 1 2 5 6 7 9 10 11, the ticks of `sample / 2` of the part at the runs 0 2 4 6 (the frames 1 5 7 10), which read the caller's
    // last q there (1 3 4 6): h = 2 4 5 7, held between; the frame 0 is `T.default()`.
    let src = "flow top(c: Bool at sample) -> F32 at sample {
  let q = cnt~().down~(2)
  sl~(q).when~(c)
}";
    let c: [(&str, &[u8]); 1] = [("c", &[0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1])];
    same(&outs(src, "top", None, &c), &[0.0, 2.0, 2.0, 2.0, 2.0, 4.0, 4.0, 5.0, 5.0, 5.0, 7.0, 7.0]);
}

#[test]
fn after_a_reset_a_when_inside_still_reads_the_field_of_the_tick_it_wrote_before() {
    // q = 1 2 3 4 at the frames 0 2 4 6 (in the caller, not in the part); c from the frame 1: the ticks of `sample / 2` of the part at the frames 1 3 5 7. The reset at the frame 4 leaves the field h = 3 (written at the
    // frame 3) and the value of q (S-1567): the frame 4 reads 3, the frame 5 reads q = 3 (h = 4), the frame 7 q = 4.
    let src = "flow top(c: Bool at sample, r: Bool at sample) -> F32 at sample {
  let q = cnt~().down~(2)
  sl~(q).when~(c).reset_if~(r)
}";
    let cols: [(&str, &[u8]); 2] = [("c", &[0, 1, 1, 1, 1, 1, 1, 1]), ("r", &[0, 0, 0, 0, 1, 0, 0, 0])];
    same(&outs(src, "top", None, &cols), &[0.0, 2.0, 2.0, 3.0, 3.0, 4.0, 4.0, 5.0]);
}

#[test]
fn the_tremolo_of_the_spec_reads_the_field_written_before_a_reset_until_its_next_tick() {
    // §11.10 `tremolo` (S-1567): `p` is of `sample / 4`, `g` is read at `sample`. The start is .9 .9 .9 .9 | .8; a `reset_if~` at the position 5 puts `p`'s delay back and leaves the field: .8 .8 .8 | .9 .9 .9 .9 | .8.
    let src = "flow tremolo(x: F32 at sample) -> F32 at sample {
  let p = prev~(^p) + (0.1 at (sample / 4))
  let g = 1.0 - p
  x * (g at sample)
}
flow top(r: Bool at sample) -> F32 at sample { tremolo~(1.0).reset_if~(r) }";
    let (one, two) = (1.0f32 - 0.1, 1.0f32 - (0.1 + 0.1));
    let mut r = [0; 13];
    r[5] = 1;
    same(&outs(src, "top", None, &[("r", &r)]), &[one, one, one, one, two, two, two, two, one, one, one, one, two]);
}

#[test]
fn a_reset_leaves_the_input_of_a_tick_that_the_part_reads_faster() {
    // S-1567, §11.10 (`at (sample / N)` の入力を速い段で読む欄): q = 1 2 3 at the ticks 0 4 8 is of the caller. The reset at the position 5 takes `n` back and leaves the input field 2 of the part, and of the part that the
    // part calls: 100 x + n.
    let src = "flow hold(x: F32 at (sample / 4)) -> F32 at sample {
  let n = prev~(^n) + 1.0
  (x at sample) * 100.0 + n
}
flow wrap(x: F32 at (sample / 4)) -> F32 at sample { hold~(x) }
flow top(r: Bool at sample) -> F32 at sample {
  let q = cnt~().down~(4)
  hold~(q).reset_if~(r)
}
flow nested(r: Bool at sample) -> F32 at sample {
  let q = cnt~().down~(4)
  wrap~(q).reset_if~(r)
}";
    let r: [(&str, &[u8]); 1] = [("r", &[0, 0, 0, 0, 0, 1, 0, 0, 0, 0])];
    let want = [101.0, 102.0, 103.0, 104.0, 205.0, 201.0, 202.0, 203.0, 304.0, 305.0];
    same(&outs(src, "top", None, &r), &want);
    same(&outs(src, "nested", None, &r), &want);
}

#[test]
fn a_reset_leaves_the_held_output_of_a_down_and_the_next_tick_is_computed_from_the_start() {
    // S-1567, §11.9 (the output of `.down~(N)` is a value of `sample / N`): the reset at the position 5, between two ticks, leaves 2, and the tick 8 counts from the start: 1. Read through a `let` of the part, as the output of
    // the part, and on a chain reset by an event.
    let src = "flow d4() -> F32 at sample {
  let v = cnt~().down~(4)
  let n = prev~(^n) + 1.0
  (v at sample) * 100.0 + n
}
flow d4o() -> F32 at sample { (cnt~().down~(4)) at sample }
flow ev(r: Bool at sample) -> F32 at event { if r { Some(1.0) } else { None } }
flow body(r: Bool at sample) -> F32 at sample { d4~().reset_if~(r) }
flow output(r: Bool at sample) -> F32 at sample { d4o~().reset_if~(r) }
flow event(r: Bool at sample) -> F32 at sample {
  let e = ev~(r)
  (cnt~().down~(4).reset_if~(e > 0.0)) at sample
}";
    let r: [(&str, &[u8]); 1] = [("r", &[0, 0, 0, 0, 0, 1, 0, 0, 0, 0])];
    let held = [1.0, 1.0, 1.0, 1.0, 2.0, 2.0, 2.0, 2.0, 1.0, 1.0];
    same(&outs(src, "body", None, &r), &[101.0, 102.0, 103.0, 104.0, 205.0, 201.0, 202.0, 203.0, 104.0, 105.0]);
    same(&outs(src, "output", None, &r), &held);
    same(&outs(src, "event", None, &r), &held);
}

#[test]
fn a_reset_leaves_a_value_of_a_tick_made_from_an_event_value() {
    // S-1567, §11.10: the value is of the kind of its clock, not of what it is made from. `y` (`m at (sample / 4)`) and the output of a `.down~(4)` of a flow that gives its event value are of `sample / 4` and stay; `m` goes
    // back to 0.0. The event 7 at the position 1, the reset at 5 (a `sample` condition for the first, an event for the second).
    let src = "flow gv(x: Bool at sample) -> F32 at event { if x { Some(7.0) } else { None } }
flow atf(m: F32 at event) -> F32 at sample {
  let y = m at (sample / 4)
  (y at sample) * 10.0 + m
}
flow evo(m: F32 at event) -> F32 at sample { m }
flow field(x: Bool at sample, r: Bool at sample) -> F32 at sample {
  let e = gv~(x)
  atf~(e).reset_if~(r)
}
flow down(x: Bool at sample, r: Bool at sample) -> F32 at sample {
  let e = gv~(x)
  let f = gv~(r)
  (evo~(e).down~(4).reset_if~(f > 0.0)) at sample
}";
    let cols: [(&str, &[u8]); 2] = [("x", &[0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), ("r", &[0, 0, 0, 0, 0, 1, 0, 0, 0, 0])];
    same(&outs(src, "field", None, &cols), &[0.0, 7.0, 7.0, 7.0, 77.0, 70.0, 70.0, 70.0, 0.0, 0.0]);
    same(&outs(src, "down", None, &cols), &[0.0, 0.0, 0.0, 0.0, 7.0, 7.0, 7.0, 7.0, 0.0, 0.0]);
}

#[test]
fn a_reset_leaves_the_fields_of_the_replicas_of_a_par_and_of_a_branch() {
    // S-1567: the same in each replica of a `par` (1 and 10 a tick) and in the call of a branch that is taken at every frame.
    let src = "flow pr() -> F32 at sample {
  let a = par i in 0 ..< 2 { (acc~(if i == 0 { 1.0 } else { 10.0 }).down~(4)) at sample }
  a[0] + a[1]
}
flow ad() -> F32 at sample { (acc~(1.0).down~(4)) at sample }
flow br(c: Bool at sample) -> F32 at sample { if c { ad~() } else { 0.0 } }
flow replicas(r: Bool at sample) -> F32 at sample { pr~().reset_if~(r) }
flow branch(c: Bool at sample, r: Bool at sample) -> F32 at sample { br~(c).reset_if~(r) }";
    let r = [0, 0, 0, 0, 0, 1, 0, 0, 0, 0];
    let want = [11.0, 11.0, 11.0, 11.0, 22.0, 22.0, 22.0, 22.0, 11.0, 11.0];
    same(&outs(src, "replicas", None, &[("r", &r)]), &want);
    let want = [1.0, 1.0, 1.0, 1.0, 2.0, 2.0, 2.0, 2.0, 1.0, 1.0];
    same(&outs(src, "branch", None, &[("c", &[1; 10]), ("r", &r)]), &want);
}

#[test]
fn a_reset_puts_an_event_value_back_and_leaves_a_value_of_a_tick_beside_it() {
    // S-1567, §11.10: the field of the event value `m` goes back (0.0, S-1518 の初期値はこの評価器にまだ無い) and `k` (of `sample / 4`) stays. The event 7 at the position 1, the reset at 5.
    let src = "flow gv(x: Bool at sample) -> F32 at event { if x { Some(7.0) } else { None } }
flow mix(m: F32 at event) -> F32 at sample {
  let k = cnt~().down~(4)
  (k at sample) * 100.0 + m
}
flow top(x: Bool at sample, r: Bool at sample) -> F32 at sample {
  let e = gv~(x)
  mix~(e).reset_if~(r)
}";
    let cols: [(&str, &[u8]); 2] = [("x", &[0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), ("r", &[0, 0, 0, 0, 0, 1, 0, 0, 0, 0])];
    same(&outs(src, "top", None, &cols), &[100.0, 107.0, 107.0, 107.0, 207.0, 200.0, 200.0, 200.0, 100.0, 100.0]);
}

const DEALS: &str = "flow mk4() -> F32 at (sample * 4) {
  let n = cnt~() * 10.0
  [n, n + 1.0, n + 2.0, n + 3.0]
}
flow pk4(x: Bool at (sample * 4)) -> Bool at sample { x[3] }
flow h4(c: Bool at sample) -> Bool at (sample / 4) { pk4~(c).down~(4) }
";

#[test]
fn a_reset_leaves_the_array_that_a_boundary_of_a_part_it_holds_deals() {
    // S-1567, §11.9 (配る配列には、どこに付けた `reset_if~` も触れず): [10 n ..] at each tick of `sample / 2`, two of them a frame, x0 + 10 x1. The reset at the position 3, between two ticks: 252 stays, the tick 4 is from the
    // start. The boundary is in a flow that the reset wraps, and on the chain itself.
    let src = format!(
        "{DEALS}flow nest() -> F32 at sample {{ g2~(mk4~().down~(2)) }}
flow wrapped(r: Bool at sample) -> F32 at sample {{ nest~().reset_if~(r) }}
flow chain(r: Bool at sample) -> F32 at sample {{ g2~(mk4~().down~(2).reset_if~(r)) }}"
    );
    let r: [(&str, &[u8]); 1] = [("r", &[0, 0, 0, 1, 0, 0])];
    let want = [120.0, 142.0, 230.0, 252.0, 120.0, 142.0];
    same(&outs(&src, "wrapped", None, &r), &want);
    same(&outs(&src, "chain", None, &r), &want);
}

#[test]
fn a_reset_comes_before_a_boundary_deals_at_its_tick_and_after_it_from_a_faster_one() {
    // `h4~(c)` is c(p - 1) at the position p, a multiple of 4. A `when~` inside the `.down~(4)`: at a stopped tick the four read the last output (S-1222: 13 four times), or `T.default()` where the reset of that tick came
    // first (`p at (sample / 4)`, a condition of the tick). A reset at `sample` comes after the tick dealt (§11.9: 遅い刻み、`sample` の刻みの順) and leaves what was dealt (S-1567).
    let src = format!(
        "{DEALS}flow slow(c: Bool at sample, p: Bool at param) -> F32 at sample {{ mk4~().when~(h4~(c)).down~(4).reset_if~(p at (sample / 4)) }}
flow fast(c: Bool at sample, r: Bool at sample) -> F32 at sample {{ mk4~().when~(h4~(c)).down~(4).reset_if~(r) }}"
    );
    let once: (&str, &[u8]) = ("c", &[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
    let want = [0.0, 0.0, 0.0, 0.0, 10.0, 11.0, 12.0, 13.0, 0.0, 0.0, 0.0, 0.0];
    same(&outs(&src, "slow", Some(true), &[once]), &want);
    let want = [0.0, 0.0, 0.0, 0.0, 10.0, 11.0, 12.0, 13.0, 13.0, 13.0, 13.0, 13.0];
    same(&outs(&src, "fast", None, &[once, ("r", &[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])]), &want);
    // Between two ticks, with the part run at the next one: the array stays, and the tick 8 counts from the start (10, not 20).
    let twice: (&str, &[u8]) = ("c", &[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]);
    let want = [0.0, 0.0, 0.0, 0.0, 10.0, 11.0, 12.0, 13.0, 10.0, 11.0, 12.0, 13.0];
    same(&outs(&src, "fast", None, &[twice, ("r", &[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])]), &want);
}

#[test]
fn a_reset_puts_back_the_held_output_of_a_when_of_a_tick_and_leaves_the_field_that_read_it() {
    // S-1567, S-1222: the `when~` ticks at `sample / 4`; c true at the frame 3 alone: the tick 4 runs (1), the tick 8 is stopped. A reset at the position 5 puts the held output back (not changed by S-1567) and leaves the
    // field of `sample / 4` that reads it: 1 until the tick 8, which reads the output put back.
    let src = format!(
        "{DEALS}flow d4w(c: Bool at sample) -> F32 at sample {{ (cnt~().down~(4).when~(h4~(c))) at sample }}
flow top(c: Bool at sample, r: Bool at sample) -> F32 at sample {{ d4w~(c).reset_if~(r) }}"
    );
    let cols: [(&str, &[u8]); 2] =
        [("c", &[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]), ("r", &[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0])];
    same(&outs(&src, "top", None, &cols), &[0.0, 0.0, 0.0, 0.0, 1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0]);
}

#[test]
fn a_reset_outside_a_named_flow_puts_back_the_gathered_condition_as_on_the_chain_written_there() {
    // §11.9, §11.10 (S-1567, S-1228): P = `sample / 2` for the `when~`, so the condition is gathered by the `.down~(4)`: the frame 0 reads `T.default()` twice. A reset outside the boundary makes the positions before it
    // `T.default()` in the array the next tick gathers: at the positions 0 1 2 (the values of 0 and 2), 4 5 6 (of 4 and 6); the frames 0 4 8 12 read false twice (the frame 8 gathers 4 and 6, the frame 12 the two false
    // values of 8 and 10). The part never runs: 0 in every position, in both forms.
    let src = "flow gp(k: Bool at (sample / 2)) -> F32 at sample { cnt~().up~(2).when~(k).up~(2).down~(4) }
flow named(c: Bool at sample) -> F32 at sample { gp~(sample_tick() % 3 == 0).reset_if~(c) }
flow direct(c: Bool at sample) -> F32 at sample { cnt~().up~(2).when~(sample_tick() % 3 == 0).up~(2).down~(4).reset_if~(c) }";
    let cols: [(&str, &[u8]); 1] = [("c", &[1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1])];
    same(&outs(src, "direct", None, &cols), &[0.0; 16]);
    same(&outs(src, "named", None, &cols), &[0.0; 16]);
}
