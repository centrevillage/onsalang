// M6-04 U3a/t: a panic and the recovery (spec 14.3, 14.4, 9.2; S-1487 (2), S-1488 (6), S-1479 (4)). The lines are those of
// the two `panic` of fx.onsa.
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

  // hit: [the number of the sample since init, g x] with g = 3 and x = 0.5.
  const listen = (node) => {
    const told = [];
    node.addEventListener("panic", (e) => told.push(e.detail));
    return told;
  };
  const a = await createNode(context, "wb_hit");
  const b = await createNode(context, "wb_hit");
  const toldA = listen(a);
  const toldB = listen(b);
  a.parameters.get("g").value = 3;
  b.parameters.get("g").value = 3;
  const x = arr(512, () => 0.5);
  const bad = x.slice();
  bad[128 + 50] = 1.0e6;
  const fresh = (i) => f(3 * f(0.5 * gain(i)));

  const start = await render(a, { frames: 256, inputs: [[x.slice(0, 256)]] });
  same(start[0][0], arr(256, (i) => i + 1), "before: the count");
  same(start[0][1], arr(256, fresh), "before: g x");
  await render(b, { frames: 256, inputs: [[x.slice(0, 256)]] });

  // The second block panics: it is zero in both channels. The third starts again from init, with the fade and with the same g.
  const hit = await render(a, { frames: 512, inputs: [[bad]] });
  same(hit[0][0], arr(512, (i) => (i < 128 ? 257 + i : i < 256 ? 0 : i - 255)), "the count around the panic");
  same(hit[0][1], arr(512, (i) => (i < 128 ? 1.5 : i < 256 ? 0 : fresh(i - 256))), "g x around the panic");
  assert.equal(errors.length, 1, "one line in console.error");
  assert.equal(toldA.length, 1, "one panic event");
  assert.ok(toldA[0].message.includes("zq_sample_boom"), toldA[0].message);
  assert.ok(toldA[0].file.endsWith("fx.onsa"), toldA[0].file);
  assert.equal(toldA[0].line, 8);

  // The same node panics again: the same recovery, and no second notice.
  const again = await render(a, { frames: 512, inputs: [[bad]] });
  same(again[0][0].slice(128, 384), arr(256, (i) => (i < 128 ? 0 : i - 127)), "the second panic");
  assert.deepEqual([errors.length, toldA.length], [1, 1], "a node tells once");

  // The other node of the flow goes on, and tells its own panic.
  const other = await render(b, { frames: 128, inputs: [[x.slice(0, 128)]] });
  same(other[0][0], arr(128, (i) => 257 + i), "the other node: its count");
  assert.equal(toldB.length, 0, "the other node has no panic event");
  await render(b, { frames: 512, inputs: [[bad]] });
  assert.deepEqual([errors.length, toldA.length, toldB.length], [2, 1, 1], "one notice for each node");

  // knob: [the count, k]; k above 5 panics. The values change inside a block: the frames before the change stay, those of the
  // call that panicked are zero, and the next call starts from init.
  const knob = await createNode(context, "wb_knob");
  const told = listen(knob);
  const k = arr(128, (i) => (i < 40 ? 2 : i < 80 ? 7 : 3));
  const cut = await render(knob, { frames: 128, params: { k } });
  same(cut[0][0], arr(128, (i) => (i < 40 ? i + 1 : i < 80 ? 0 : i - 79)), "cut: the count");
  same(cut[0][1], arr(128, (i) => (i < 40 ? 2 : i < 80 ? 0 : 3)), "cut: k");

  // While the value stays bad every block is zero; a good value brings the node back.
  const held = await render(knob, { frames: 384, params: { k: 7 } });
  same(held[0][0], arr(384, () => 0), "held: the count");
  same(held[0][1], arr(384, () => 0), "held: k");
  const back = await render(knob, { frames: 256, params: { k: 4 } });
  same(back[0][0], arr(256, (i) => i + 1), "back: the count");
  same(back[0][1], arr(256, () => 4), "back: k");
  assert.deepEqual(told.map((d) => [d.line, d.message.includes("zq_param_boom")]), [[15, true]], "knob tells once");
  assert.equal(errors.length, 3);
};
