// M11-04 S-1604/t: inside a call of `process`, the events of `send` and the changes of an a-rate `AudioParam` do not change
// `beat` and `bar_start`. They move at the head of a call and at the position of `setTransport` only (spec 14.4).
// At 45000 BPM and 48000 Hz a beat is 64 samples (2 beats in a block), at 22500 BPM 128 samples; every value is exact.
// A bar of 1 / 4 is one beat, so a beat moved on inside a block would move `bar_start` too.
"use strict";

module.exports = async ({ createNode, context, render, errors, assert }) => {
  const sr = context.sampleRate;
  // A time whose position is `frame`.
  const at = (frame) => (frame - 0.5) / sr;
  // The value of a list of steps [from, value] at i; `first` before the first of them.
  const steps = (list, first = 0) => (i) => list.reduce((v, [from, w]) => (i >= from ? w : v), first);
  const frames = 768;
  const k = steps([[32, 1], [64, 2], [100, 3], [230, 4], [300, 5], [480, 6], [600, 7], [700, 8]]);

  const node = await createNode(context, "wh_held");
  node.setTransport({ tempo: 45000, beat: 0.25, bar_start: 0, sig_num: 1, sig_den: 4, playing: true });
  node.send("v", 3, at(70));
  node.setTransport({ beat: 10.5, bar_start: 10 }, at(200));
  node.send("v", 4, at(240));
  node.setTransport({ tempo: 22500 }, at(448));
  node.send("v", 5, at(620));
  const out = await render(node, { frames, params: { k: Array.from({ length: frames }, (_, i) => k(i)) } });

  const want = {
    // The head of each block, and 200 (a given beat) and 448 (only the tempo: the beat of that position).
    beat: steps([[128, 2.25], [200, 10.5], [256, 11.375], [384, 13.375], [448, 14.375], [512, 14.875], [640, 15.875]], 0.25),
    bar: steps([[128, 2], [200, 10], [256, 11], [384, 13], [448, 14], [640, 15]]),
    v: steps([[70, 3], [240, 4], [620, 5]]),
    k,
  };
  Object.keys(want).forEach((name, c) => {
    const got = out[c][0];
    assert.equal(got.length, frames, name);
    const i = got.findIndex((v, i) => v !== want[name](i));
    assert.ok(i < 0, `${name}: sample ${i}: got ${got[i]}, want ${want[name](i)}`);
  });
  assert.equal(errors.length, 0, String(errors));

  // A panic inside a block and the restart at frame 100 of it (spec 14.4, 14.3): the flow reads the beat of the head of the
  // block or of the last `setTransport`, and Start or Continue is chosen by the beat that the tempo gives from the last
  // `setTransport` to frame 100. At 45000 BPM that is 1 / 64 beat in a sample.
  const restarts = [
    // [the beat at the head, a later `setTransport` [frame, beat], the first frame that panics, the expected steps]
    // From a head of 0 the beat at frame 100 is not 0: Continue.
    [0, null, 30, { beat: [[0, 0], [128, 2]], hist: [[0, 1], [100, 2]] }],
    // From a head of -100 samples it is 0: Start.
    [-1.5625, null, 30, { beat: [[0, -1.5625], [128, 0.4375]], hist: [[0, 2], [100, 1]] }],
    // From the `setTransport` at frame 40 it is 0: Start, and not by the head of the block.
    [8, [40, -0.9375], 70, { beat: [[0, 8], [40, -0.9375], [128, 0.4375]], hist: [[0, 2], [100, 1]] }],
  ];
  for (const [n, [head, later, first, expected]] of restarts.entries()) {
    const node = await createNode(context, "wh_restart");
    const base = Math.round(context.currentTime * sr);
    node.setTransport({ tempo: 45000, beat: head, playing: true });
    if (later) node.setTransport({ beat: later[1] }, at(base + later[0]));
    const k = Array.from({ length: 256 }, (_, i) => (i >= first && i < 100 ? 2 : 0));
    const out = await render(node, { frames: 256, params: { k } });
    ["beat", "hist"].forEach((name, c) => {
      // The part that panicked is silent.
      const value = steps(expected[name]);
      const wanted = Array.from({ length: 256 }, (_, i) => (i >= first && i < 100 ? 0 : value(i)));
      assert.deepEqual(Array.from(out[c][0]), wanted, `restart ${n}: ${name}`);
    });
    assert.equal(errors.length, n + 1, String(errors));
  }
};
