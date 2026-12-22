// M6-04 U3a/t: the parameters (spec 14.3 "パラメータ", 11.7 "値の段"; S-1488 (2), S-1479). The points of a step are the
// decimal ones of 11.7, a tie goes to the larger point, and the last point is the last one inside the range.
"use strict";
const f = Math.fround;
const arr = (length, at) => Array.from({ length }, (_, i) => at(i));

module.exports = async ({ createNode, context, render, errors, assert }) => {
  const same = (got, want, what) => {
    assert.equal(got.length, want.length, `${what}: length`);
    const i = want.findIndex((w, k) => !Object.is(got[k], w));
    assert.ok(i < 0, `${what}: sample ${i}: got ${got[i]}, want ${want[i]}`);
  };

  const names = ["level", "quarter", "odd", "plain", "on", "freq", "free", "off.step"];
  const node = await createNode(context, "wk_read");
  const param = (id) => node.parameters.get(id);
  const F32_MAX = 3.4028234663852886e38;

  // The AudioParam of each @param, under its id: a-rate, with the values themselves (a "log" scale too).
  for (const id of names) {
    assert.equal(param(id).automationRate, "a-rate", id);
  }
  assert.equal(param("off"), undefined, "the name of the input is not its id");
  const range = (id) => [param(id).defaultValue, param(id).minValue, param(id).maxValue];
  assert.deepEqual(range("level"), [0.5, -1, 1], "level");
  assert.deepEqual(range("quarter"), [1, 0, 2], "quarter");
  assert.deepEqual([param("odd").defaultValue, param("odd").minValue], [3, 1], "odd");
  assert.deepEqual(range("plain"), [3, -128, 127], "plain: an I8 with no range");
  assert.deepEqual(range("on"), [1, 0, 1], "on: a Bool");
  assert.deepEqual(range("freq"), [1000, 20, 20000], "freq");
  assert.deepEqual(range("free"), [0.25, -F32_MAX, F32_MAX], "free: an F32 with no range");

  // One block with the values of a row; the eight outputs are what the flow reads, in the order of the names.
  const reads = async (values, want, what) => {
    const out = await render(node, { frames: 128, params: values });
    assert.equal(out.length, 8, what);
    want.forEach((w, k) => same(out[k][0], arr(128, () => w), `${what}: ${names[k]}`));
  };
  // The defaults: the default 0.27 of off.step is between two points and is read as 0.3.
  await reads({}, [0.5, 1, 3, 3, 1, 1000, 0.25, f(0.3)], "the defaults");
  const row = (v) => Object.fromEntries(names.map((id, k) => [id, v[k]]));
  // The nearest decimal point (-1.0 + 9 * 0.1 is -0.1) and the ties; 0.5 is true for a Bool.
  await reads(
    row([-0.0999, 0.375, 4, 2.5, 0.5, 440, -1234.5, 0.44]),
    [f(-0.1), 0.5, 5, 3, 1, 440, -1234.5, f(0.4)],
    "steps and ties",
  );
  // Outside the range; the last point of odd is 15; -2.5 goes to the larger point -2.
  await reads(row([5, 1.9, 16, -2.5, 0.49, 5, 1e30, -3]), [1, 2, 15, -2, 0, 20, f(1e30), 0], "outside the range");
  await reads(row([-5, 0.3, -7, 200, 7, 1e9, 0, 9]), [-1, 0.25, 1, 127, 1, 20000, 0, 1], "outside, the other side");

  // A value set on the AudioParam before the first block is what the first call reads.
  const set = await createNode(context, "wk_read");
  set.parameters.get("level").value = -0.3;
  set.parameters.get("odd").value = 9;
  const out = await render(set, { frames: 128 });
  assert.deepEqual([out[0][0][0], out[2][0][0], out[0][0][127], out[2][0][127]], [f(-0.3), 9, f(-0.3), 9], "set before");

  // A change inside a block takes effect at its sample, two parameters at their own places, and the state goes on.
  const trace = await createNode(context, "wk_trace");
  const a = arr(512, (i) => (i < 40 ? 1.5 : i < 100 ? 4 : i < 200 ? 4.25 : i < 232 ? i % 2 : 0.5));
  const b = arr(512, (i) => (i < 100 ? 2 : i === 100 ? 8 : 7));
  const t = await render(trace, { frames: 512, params: { a, b } });
  assert.deepEqual([t.length, t[0].length], [1, 2], "trace: the outputs and channels");
  same(t[0][0], arr(512, (i) => (i + 1) * 100 + a[i]), "trace: a");
  same(t[0][1], arr(512, (i) => (i + 1) * 100 + b[i]), "trace: b");

  assert.equal(errors.length, 0, String(errors));
};
