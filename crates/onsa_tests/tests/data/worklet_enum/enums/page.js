// M11-05 U4b-2/t: the enum knobs of the wrapper (spec 14.4 "パラメータ", 14.3 "パラメータ", 11.7; S-1516). The `AudioParam` has
// no `minValue` and `maxValue`; a value is not brought into a range: it goes to the nearest integer (a tie to the larger one),
// and what is not the ID of a variant, NaN too, is the default of that knob. No flow has an audio input.
"use strict";
const f = Math.fround;
const arr = (length, at) => Array.from({ length }, (_, i) => at(i));
const F32_MAX = 3.4028234663852886e38;

module.exports = async ({ createNode, context, render, errors, assert }) => {
  const same = (got, want, what) => {
    assert.equal(got.length, want.length, `${what}: length`);
    const i = want.findIndex((w, k) => !Object.is(got[k], w));
    assert.ok(i < 0, `${what}: sample ${i}: got ${got[i]}, want ${want[i]}`);
  };

  // In the order of the fields of the output. `Mode` is read as 10 + ID (4 variants), `Wide` as its ID (257 variants).
  const names = ["m", "big", "arr.0", "arr.1", "v.mode", "level"];
  const defaults = [2, 200, 3, 1, 0, 0.5]; // `v.mode`: the default of the input over that of the field
  const read = (k, id) => (k === 1 || k === 5 ? id : 10 + id);
  const node = await createNode(context, "we_read");
  assert.deepEqual([...node.parameters.keys()].sort(), [...names].sort(), "the AudioParams");
  names.forEach((id, k) => {
    const p = node.parameters.get(id);
    assert.equal(p.automationRate, "a-rate", id);
    assert.equal(p.defaultValue, defaults[k], `${id}: the default`);
  });
  // Not decided: nothing, or what Web Audio gives an `AudioParam` of which the bounds are not written.
  for (const id of names.slice(0, 5)) {
    const p = node.parameters.get(id);
    assert.ok([undefined, -F32_MAX].includes(p.minValue), `${id}: minValue ${p.minValue}`);
    assert.ok([undefined, F32_MAX].includes(p.maxValue), `${id}: maxValue ${p.maxValue}`);
  }
  assert.deepEqual([node.parameters.get("level").minValue, node.parameters.get("level").maxValue], [0, 1], "level");

  // [the value of the AudioParam, the ID that the flow reads]
  const m = [
    [0, 0], [1, 1], [2, 2], [3, 3],
    [0.5, 1], [2.5, 3], [1.5, 2], [0.75, 1], [1.25, 1], [f(0.5 - 2 ** -25), 0],
    [-0.25, 0], [-0.5, 0], [f(-0.5 - 2 ** -24), 2], [1, 1], [-0.75, 2], [0, 0], [-1, 2],
    [3.25, 3], [f(3.5 - 2 ** -22), 3], [3.5, 2], [3, 3], [4, 2], [0, 0], [100, 2], [0, 0], [-100, 2],
    // Numbers that are an ID again if only the low bits are kept.
    [0, 0], [256, 2], [3, 3], [257, 2], [3, 3], [-255, 2], [3, 3], [4294967296, 2],
    [3, 3], [1e30, 2], [0, 0], [-1e30, 2], [3, 3], [NaN, 2], [0, 0], [Infinity, 2], [3, 3], [-Infinity, 2], [1, 1],
  ];
  const big = [
    [100, 100], [256, 256], [255.5, 256], [0, 0], [256.25, 256], [256.5, 200], [255, 255], [257, 200], [-0.5, 0],
    [-0.75, 200], [128, 128], [65792, 200], [1, 1], [65537, 200], [2, 2], [-65535, 200], [3, 3], [4294967296, 200],
    [4, 4], [NaN, 200], [5, 5], [1e30, 200], [199.5, 200], [198.5, 199],
  ];
  // Every row holds for three samples, so that both knobs change inside a block, at places of their own.
  const frames = 256;
  const row = (list, step, i) => list[Math.min(Math.floor(i / step), list.length - 1)];
  const values = {
    m: arr(frames, (i) => row(m, 3, i)[0]),
    big: arr(frames, (i) => row(big, 5, i)[0]),
  };
  const ids = [arr(frames, (i) => row(m, 3, i)[1]), arr(frames, (i) => row(big, 5, i)[1])];
  assert.ok(3 * m.length <= frames && 5 * big.length <= frames);
  const out = await render(node, { frames, params: values });
  assert.equal(out.length, names.length, "the outputs");
  names.forEach((id, k) => {
    const want = arr(frames, (i) => (k < 2 ? read(k, ids[k][i]) : read(k, defaults[k])));
    const i = want.findIndex((w, n) => out[k][0][n] !== w);
    assert.ok(i < 0, `${id}: sample ${i} (value ${values[id]?.[i]}): got ${out[k][0][i]}, want ${want[i]}`);
  });

  // One value for the whole block.
  const reads = async (params, want, what) => {
    const out = await render(node, { frames: 128, params });
    want.forEach((id, k) => same(out[k][0], arr(128, () => read(k, id)), `${what}: ${names[k]}`));
  };
  await reads({}, defaults, "the defaults");
  await reads(
    { m: -0.5, big: 256.5, "arr.0": 0.5, "arr.1": 2.5, "v.mode": 1.25, level: 5 },
    [0, 200, 1, 3, 1, 1],
    "each knob by itself; a number knob is still brought into its range",
  );
  await reads(
    { m: 3.5, big: -0.5, "arr.0": 9, "arr.1": -1, "v.mode": 4, level: -5 },
    [2, 0, 3, 1, 0, 0],
    "each knob goes to its own default",
  );
  await reads({ m: NaN, big: NaN, "arr.0": NaN, "arr.1": NaN, "v.mode": NaN }, defaults, "NaN");

  // Values set on the `AudioParam`s before the first block.
  const early = await createNode(context, "we_read");
  early.parameters.get("m").value = 2.5;
  early.parameters.get("big").value = 257;
  early.parameters.get("arr.0").value = -7;
  early.parameters.get("v.mode").value = 3;
  const first = await render(early, { frames: 128 });
  assert.deepEqual([0, 1, 2, 3, 4].map((k) => first[k][0][0]), [13, 200, 13, 11, 13], "set before");

  assert.equal(errors.length, 0, String(errors));
};
