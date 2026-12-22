// M6-04 U3b/t: the `output` events of a node: `detail.value` and `detail.time` (spec 11.11, 11.3, 9.2, 14.3; S-1488 (4)(6)).
// The flows are those of fx.onsa.
"use strict";
const f = Math.fround;
const arr = (length, at) => Array.from({ length }, (_, i) => at(i));

module.exports = async ({ createNode, context, render, errors, assert }) => {
  const sr = context.sampleRate;
  const now = () => Math.round(context.currentTime * sr);
  const at = (frame) => (frame - 0.5) / sr;
  const listen = (node, type) => {
    const got = [];
    node.addEventListener(type, (e) => got.push(e.detail));
    return got;
  };
  // The frame of a time in seconds of the context.
  const frameOf = (d) => {
    const x = d.time * sr;
    assert.ok(Math.abs(x - Math.round(x)) < 1e-3, `the time ${d.time} is not that of a sample`);
    return Math.round(x);
  };
  // Renders `frames` and one block more (so that the events of the last block have arrived), and gives [position, value] of
  // the events of the first `frames`.
  const run = async (node, got, frames, options = {}) => {
    const base = now();
    got.length = 0;
    const out = await render(node, { frames, ...options });
    await render(node, { frames: 128 });
    const events = got.map((d) => [frameOf(d) - base, d.value]).filter(([p]) => p >= 0 && p < frames);
    return { out, events };
  };

  // Each type: a value at the frame 5 and one in the next block.
  const types = {
    wo_one_f32: [[5, f(0.1)], [200, -2.5]],
    wo_one_f64: [[5, 1 + 2 ** -30], [200, 0.1]],
    wo_one_bool: [[5, true], [200, false]],
    wo_one_u32: [[5, 4294967295], [200, 0]],
    wo_one_i8: [[5, -128], [200, 127]],
    wo_one_unit: [[5, undefined], [200, undefined]],
    wo_one_transport: [[5, 1], [6, 2], [7, 0]],
  };
  for (const [name, want] of Object.entries(types)) {
    const node = await createNode(context, name);
    const { out, events } = await run(node, listen(node, "output"), 256);
    assert.deepEqual(events, want, name);
    // No audio output: one silent output of one channel.
    assert.deepEqual([out.length, out[0].length], [1, 1], `${name}: the outputs and channels`);
    assert.ok(out[0][0].every((v) => v === 0), `${name}: silent`);
  }

  // Events in the middle of the blocks, over several renders; the time is that of the context, not of the node.
  const tens = await createNode(context, "wo_tens");
  assert.ok(now() > 0, "the context has run before this node");
  const got = listen(tens, "output");
  const first = now();
  const { events } = await run(tens, got, 512);
  assert.deepEqual(events, arr(51, (k) => [9 + 10 * k, 10 + 10 * k]), "tens");
  const next = now() - first;
  const more = await run(tens, got, 128);
  const counted = arr(200, (k) => [9 + 10 * k - next, 10 + 10 * k]).filter(([p]) => p >= 0 && p < 128);
  assert.deepEqual(more.events, counted, "tens: a later render");

  // midi.Message: a Uint8Array whose length is that of the kind of the message.
  const kinds = await createNode(context, "wo_kinds");
  const made = await run(kinds, listen(kinds, "output"), 128);
  for (const [, v] of made.events) assert.equal(Object.prototype.toString.call(v), "[object Uint8Array]");
  assert.deepEqual(
    made.events.map(([p, v]) => [p, Array.from(v)]),
    [
      [0, [0x90, 60, 100]],
      [1, [0x81, 61, 0]],
      [2, [0xb2, 7, 127]],
      [3, [0xe3, 0, 0]],
      [4, [0xd4, 99]],
      [5, [0xc5, 7]],
      [6, [0xa6, 62, 33]],
    ],
    "the messages",
  );

  // What is sent comes out at the same position and, at one position, in the same order.
  const echo = await createNode(context, "wo_echo");
  let base = now();
  for (const v of [3, 1, 2]) echo.send("v", v, at(base + 300));
  echo.send("v", 7, at(base + 10));
  echo.send("v", 9);
  const back = await run(echo, listen(echo, "output"), 384);
  assert.deepEqual(back.events, [[0, 9], [10, 7], [300, 3], [300, 1], [300, 2]], "echo");

  const thru = await createNode(context, "wo_thru");
  base = now();
  thru.send("m", [0xc5, 7], at(base + 40));
  thru.send("m", [0x90, 60, 100], at(base + 40));
  thru.send("m", [], at(base + 41));
  thru.send("m", [1, 2, 3, 4], at(base + 42));
  thru.send("m", new Uint8Array([0xd4, 99]), at(base + 130));
  const passed = await run(thru, listen(thru, "output"), 256);
  assert.deepEqual(
    passed.events.map(([p, v]) => [p, Array.from(v)]),
    [[40, [0xc5, 7]], [40, [0x90, 60, 100]], [130, [0xd4, 99]]],
    "thru",
  );

  // A call that panics gives none of its events: the sample 300 is in the third block, whose events of the frames 259 to 289
  // are before it. The next call starts from init.
  assert.equal(errors.length, 0, String(errors));
  const boom = await createNode(context, "wo_boom");
  const told = listen(boom, "panic");
  const hit = await run(boom, listen(boom, "output"), 512);
  const before = arr(25, (k) => [9 + 10 * k, 10 + 10 * k]);
  const after = arr(12, (k) => [393 + 10 * k, 10 + 10 * k]);
  assert.deepEqual(hit.events, [...before, ...after], "around the panic");
  assert.equal(told.length, 1, "one panic event");
  assert.ok(told[0].message.includes("zq_event_boom"), told[0].message);
  assert.equal(errors.length, 1, "one line in console.error");
};
