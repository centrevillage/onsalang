// M6-04 U3a/t: flows with events and `@host` in the wrapper that sends none yet (spec 14.3, 11.7, 11.11, 14.2; S-1488 (7)):
// no event arrives, the events that go out are dropped with a silent output, and the `@host` inputs keep their defaults.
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

  const x = arr(512, () => 0.75);

  // Two event inputs and an audio input: no note and no change of the transport arrives, so the output is the faded input.
  const held = await createNode(context, "we_held");
  const out = await render(held, { frames: 512, inputs: [[x]] });
  same(out[0][0], arr(512, (i) => f(0.75 * gain(i))), "held");

  // An event at every sample: one silent output of one channel, block after block.
  const meter = await createNode(context, "we_meter");
  const silent = await render(meter, { frames: 512, inputs: [[x]] });
  assert.deepEqual([silent.length, silent[0].length], [1, 1], "meter: the outputs and channels");
  same(silent[0][0], arr(512, () => 0), "meter");

  // Neither an audio input nor an audio output.
  const keys = await createNode(context, "we_keys");
  const none = await render(keys, { frames: 256 });
  assert.deepEqual([none.length, none[0].length], [1, 1], "keys: the outputs and channels");
  same(none[0][0], arr(256, () => 0), "keys");

  // @host: tempo 120, beat 0, bar_start 0, 4 / 4, and they stay so when a parameter changes. They are not AudioParams.
  const info = await createNode(context, "we_info");
  for (const name of ["tempo", "beat", "bar", "num", "den"]) {
    assert.equal(info.parameters.get(name), undefined, name);
  }
  const g = arr(384, (i) => (i < 200 ? 1 : 3));
  const host = await render(info, { frames: 384, params: { g } });
  same(host[0][0], arr(384, () => 120), "tempo");
  same(host[1][0], arr(384, () => 0), "beat");
  same(host[2][0], arr(384, () => 0), "bar_start");
  same(host[3][0], arr(384, (i) => 4040 + g[i]), "the signature and g");

  assert.equal(errors.length, 0, String(errors));
};
