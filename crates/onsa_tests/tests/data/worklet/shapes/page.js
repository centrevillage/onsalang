// M6-04 U3a/t: flows in modules, `par~`, a generic function, a closure, and a context of 44100 Hz (spec 14.3, 11.6, 14.2;
// S-1488 (1)). The fade is 2 ms: 88 samples at this rate.
"use strict";
const f = Math.fround;
const arr = (length, at) => Array.from({ length }, (_, i) => at(i));
// The factor after an initialization: line~(1.0, 0.002) of std.dsp over n = 0.002 * sample rate samples (spec 14.3).
const fade = (n) => (i) => (i < n - 1 ? f(1 - f((n - 1 - i) * f(1 / n))) : 1);
const gain = fade(88);

module.exports = async ({ createNode, context, render, errors, assert }) => {
  const same = (got, want, what) => {
    assert.equal(got.length, want.length, `${what}: length`);
    const i = want.findIndex((w, k) => !Object.is(got[k], w));
    assert.ok(i < 0, `${what}: sample ${i}: got ${got[i]}, want ${want[i]}`);
  };

  const x = arr(256, (i) => (i % 8) / 8 + 0.25);
  const faded = x.map((v, i) => f(v * gain(i)));

  // [s, 2 s] with s[n] = x[n] + 0.5 s[n-1].
  const voices = await createNode(context, "ws_voices");
  let s = 0;
  const sum = faded.map((v) => (s = f(v + f(0.5 * s))));
  const out = await render(voices, { frames: 256, inputs: [[x]] });
  assert.deepEqual([out.length, out[0].length], [1, 2], "voices: the outputs and channels");
  same(out[0][0], sum, "voices: the first copy");
  same(out[0][1], sum.map((v) => 2 * v), "voices: the second copy");

  // The rate of the context is the one of init; a computed value is not faded.
  const rate = await createNode(context, "ws_rate");
  const r = await render(rate, { frames: 256, inputs: [[x]] });
  same(r[0][0], arr(256, () => 44100), "rate");
  same(r[0][1], faded, "rate: the input");

  // The C name of a flow of a module has the last part of its path only.
  const twice = await createNode(context, "ws_twice");
  const t = await render(twice, { frames: 256, inputs: [[x]] });
  same(t[0][0], faded.map((v) => 2 * v), "twice");
  await assert.rejects(createNode(context, "ws_dsp_twice"), { name: "RangeError" });
  await assert.rejects(createNode(context, "ws_one_pole"), { name: "RangeError" });

  assert.equal(errors.length, 0, String(errors));
};
module.exports.sampleRate = 44100;
