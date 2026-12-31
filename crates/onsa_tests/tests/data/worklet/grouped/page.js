// M11-05 U4b-2/t: one `AudioParam` for each knob of grouped and array knobs, named by its string ID (spec 14.4 "パラメータ",
// 11.7 the string ID and the outermost `default`, 14.3 the steps and the range; S-1515). No flow has an audio input.
"use strict";
const f = Math.fround;
const arr = (length, at) => Array.from({ length }, (_, i) => at(i));

module.exports = async ({ createNode, context, render, errors, assert }) => {
  const same = (got, want, what) => {
    assert.equal(got.length, want.length, `${what}: length`);
    const i = want.findIndex((w, k) => !Object.is(got[k], w));
    assert.ok(i < 0, `${what}: sample ${i}: got ${got[i]}, want ${want[i]}`);
  };

  // In the order of the fields of the output: [ID, the default, minValue, maxValue].
  const knobs = [
    ["eq.0.freq", 200, 20, 20000],
    ["eq.0.gain", 3, -24, 24],
    ["eq.1.freq", 400, 20, 20000],
    ["eq.1.gain", -3, -24, 24],
    ["gate.threshold", -30, -80, 0], // `id` on the input, the default of the input over that of the field
    ["cut.off", 1000, 20, 20000], // `id: ""` on the input, `id` on the field
    ["taps", 3, 1], // with a step: maxValue is not asked
    ["hard", 0, 0, 1],
    ["len.0", 5, 1, 16],
    ["len.1", 6, 1, 16],
    ["steps.0.0", 0, 0, 1],
    ["steps.0.1", 1, 0, 1],
    ["steps.1.0", 0, 0, 1],
    ["steps.1.1", 0, 0, 1],
    ["st.g.threshold", -40, -80, 0], // `id` on a field that is a struct
    ["st.pan.0", 0.5, -1, 1], // an array as a field
    ["st.pan.1", -0.5, -1, 1],
  ];
  const names = knobs.map(([id]) => id);
  const node = await createNode(context, "wg_read");
  assert.deepEqual([...node.parameters.keys()].sort(), [...names].sort(), "the AudioParams");
  for (const [id, ...want] of knobs) {
    const p = node.parameters.get(id);
    assert.equal(p.automationRate, "a-rate", id);
    assert.deepEqual([p.defaultValue, p.minValue, p.maxValue].slice(0, want.length), want, id);
  }

  const row = (values) => Object.fromEntries(names.map((id, k) => [id, values[k]]));
  const reads = async (values, want, what) => {
    const out = await render(node, { frames: 128, params: values });
    assert.equal(out.length, names.length, what);
    want.forEach((w, k) => same(out[k][0], arr(128, () => w), `${what}: ${names[k]}`));
  };
  await reads({}, knobs.map((k) => k[1]), "the defaults");
  const set = [125, -6, 8000, 12.5, -12.5, 440, 9, 1, 11, 2, 1, 0, 1, 1, -7.5, -0.25, 0.75];
  await reads(row(set), set, "every knob has its own value");
  // Each knob has the rules of a single one: the step (a tie goes up), the range, a `Bool` from 0.5.
  await reads(
    row([5, 100, 1e9, -100, 5, 0, 4, 0.5, 2.5, 99, 0.49, 0.5, 7, -1, -100, 5, -5]),
    [20, 24, 20000, -24, 0, 20, 5, 1, 3, 16, 0, 1, 1, 0, -80, 1, -1],
    "steps and ranges",
  );

  // One knob changes inside a block, two of them at their own places.
  const a = arr(256, (i) => (i < 40 ? 6 : 7));
  const b = arr(256, (i) => (i < 100 ? f(0.25) : i < 101 ? 1 : f(-0.125)));
  const out = await render(node, { frames: 256, params: { ...row(set), "eq.1.gain": a, "st.pan.1": b } });
  names.forEach((id, k) => {
    const want = id === "eq.1.gain" ? a : id === "st.pan.1" ? b : arr(256, () => set[k]);
    same(out[k][0], want, `inside a block: ${id}`);
  });

  // Values set on the `AudioParam`s before the first block.
  const early = await createNode(context, "wg_read");
  early.parameters.get("gate.threshold").value = -5;
  early.parameters.get("steps.1.0").value = 1;
  early.parameters.get("len.1").value = 12;
  const first = await render(early, { frames: 128 });
  assert.deepEqual([4, 12, 9].map((k) => first[k][0][0]), [-5, 1, 12], "set before");

  // `whole`: (freq + 1000 gain) of each band times 1, 2, 3, added.
  const whole = await createNode(context, "wg_whole");
  const bands = ["eq.0.freq", "eq.0.gain", "eq.1.freq", "eq.1.gain", "eq.2.freq", "eq.2.gain"];
  assert.deepEqual([...whole.parameters.keys()].sort(), [...bands].sort(), "whole: the AudioParams");
  const sum = async (params, want, what) => {
    const out = await render(whole, { frames: 128, params });
    same(out[0][0], arr(128, () => want), `whole: ${what}`);
  };
  await sum({}, 6000, "the defaults of the fields");
  await sum({ "eq.2.gain": 2 }, 12000, "one leaf");
  await sum({ "eq.0.freq": 100, "eq.1.freq": 200, "eq.1.gain": -1, "eq.2.freq": 300 }, -600, "four leaves");

  // `ends`: an integer knob whose bounds are 2^24 at the most is in the wrapper, and every integer up to them comes exact.
  const ends = await createNode(context, "wg_ends");
  const limit = 16777216;
  const ids = ["n", "u", "r.0.bits", "r.1.bits"];
  const attributes = ids.map((id) => {
    const p = ends.parameters.get(id);
    return [p.defaultValue, p.minValue, p.maxValue];
  });
  const bits = [limit, 0, limit];
  assert.deepEqual(attributes, [[limit - 1, -limit, limit], [0, 0, limit], bits, bits], "ends: the AudioParams");
  const edge = async (values, want, what) => {
    const params = Object.fromEntries(values.map((v, k) => [ids[k], v]));
    const out = await render(ends, { frames: 128, params });
    want.forEach((w, k) => same(out[k][0], arr(128, () => w), `ends, ${what}: ${ids[k]}`));
  };
  await edge([], [limit - 1, 0, limit, limit], "the defaults");
  await edge([-limit, limit, limit - 1, 1], [-limit, limit, limit - 1, 1], "the ends");
  await edge([limit, limit - 1, 0, limit - 2], [limit, limit - 1, 0, limit - 2], "next to the ends");
  await edge([1e9, -1e9, 1e9, -1], [limit, 0, limit, 0], "outside the range");
  await edge([-1e9, 1e9, -0.75, 4294967296], [-limit, limit, 0, limit], "outside, the other side");

  assert.equal(errors.length, 0, String(errors));
};
