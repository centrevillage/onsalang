// M6-04 U3a/t: inputs, outputs and the fade-in of the nodes (spec 14.3, 14.4, 11.6; S-1488 (1)(7)). The values are the F32
// operations of the bodies of fx.onsa and of line~ at 48000 Hz (96 samples).
"use strict";
const f = Math.fround;
const arr = (length, at) => Array.from({ length }, (_, i) => at(i));
// The factor after an initialization: line~(1.0, 0.002) of std.dsp over n = 0.002 * sample rate samples (spec 14.3).
const fade = (n) => (i) => (i < n - 1 ? f(1 - f((n - 1 - i) * f(1 / n))) : 1);
const gain = fade(96);

module.exports = async ({ createNode, context, render, errors, assert }) => {
  const same = (got, want, what) => {
    assert.equal(got.length, want.length, `${what}: length`);
    const i = want.findIndex((w, k) => !Object.is(got[k], w));
    assert.ok(i < 0, `${what}: sample ${i}: got ${got[i]}, want ${want[i]}`);
  };

  const x = arr(512, (i) => (i % 16) / 16 + 0.5);

  // One channel in and out. The fade runs over the two first blocks and does not start again at a later render; an input that
  // nothing is connected to is 0 and the state goes on.
  const feed = await createNode(context, "wi_feed");
  let y = 0;
  const step = (v) => (y = f(v + f(0.5 * y)));
  const first = await render(feed, { frames: 256, inputs: [[x.slice(0, 256)]] });
  assert.deepEqual([first.length, first[0].length], [1, 1], "feed: the outputs and channels");
  same(first[0][0], arr(256, (i) => step(f(x[i] * gain(i)))), "feed: the first render");
  const second = await render(feed, { frames: 128, inputs: [[x.slice(256, 384)]] });
  same(second[0][0], arr(128, (i) => step(x[256 + i])), "feed: the second render has no fade");
  const open = await render(feed, { frames: 128, inputs: [null] });
  same(open[0][0], arr(128, () => step(0)), "feed: nothing connected");

  // Two channels in and out: both are faded. A source of one channel reaches both (channelCount 2, "explicit").
  const wide = await createNode(context, "wi_wide");
  const left = x.slice(0, 256);
  const right = arr(256, () => 0.25);
  const both = await render(wide, { frames: 256, inputs: [[left, right]] });
  assert.deepEqual([both.length, both[0].length], [1, 2], "wide: the outputs and channels");
  same(both[0][0], arr(256, (i) => f(f(left[i] * gain(i)) + f(0.5 * f(right[i] * gain(i))))), "wide: left");
  same(both[0][1], arr(256, (i) => f(right[i] * gain(i))), "wide: right");
  const mono = await render(wide, { frames: 128, inputs: [[left.slice(0, 128)]] });
  same(mono[0][0], arr(128, (i) => f(left[i] + f(0.5 * left[i]))), "wide: a source of one channel, left");
  same(mono[0][1], left.slice(0, 128), "wide: a source of one channel, right");

  // Inputs of one and of two channels: the input of one channel gets the mean of the two it is given. The outputs are the
  // fields of the struct, in their order.
  const two = await createNode(context, "wi_two");
  const l = arr(128, () => 0.5);
  const r = arr(128, () => 0.25);
  const out = await render(two, { frames: 128, inputs: [[l, r], [left.slice(0, 128), r]] });
  assert.deepEqual([out.length, out[0].length, out[1].length], [2, 1, 2], "two: the outputs and channels");
  same(out[0][0], arr(128, (i) => f(0.375 * gain(i))), "two: the input of one channel");
  same(out[1][0], arr(128, (i) => f(left[i] * gain(i))), "two: the second input, left");
  same(out[1][1], arr(128, (i) => f(r[i] * gain(i))), "two: the second input, right");
  const half = await render(two, { frames: 128, inputs: [null, [left.slice(0, 128), r]] });
  same(half[0][0], arr(128, () => 0), "two: the first input has nothing connected");
  same(half[1][0], left.slice(0, 128), "two: the second input goes on");

  // An array of one element is one channel.
  const one = await createNode(context, "wi_one");
  const single = await render(one, { frames: 128, inputs: [[left.slice(0, 128)]] });
  assert.deepEqual([single.length, single[0].length], [1, 1], "one: the outputs and channels");
  same(single[0][0], arr(128, (i) => f(2 * f(left[i] * gain(i)))), "one");

  // No audio input: nothing to fade.
  const count = await createNode(context, "wi_count");
  const counted = await render(count, { frames: 256 });
  same(counted[0][0], arr(256, (i) => i + 1), "count");

  assert.equal(errors.length, 0, String(errors));
};
