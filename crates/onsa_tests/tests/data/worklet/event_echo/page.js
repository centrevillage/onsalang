module.exports = async ({ createNode, context, render, assert }) => {
  const got = [];
  async function listen(name) {
    const n = await createNode(context, "wb_" + name);
    n.addEventListener("output", e => got.push(e.detail));
    got.length = 0;
    return n;
  }
  const m = await listen("thru");
  for (const v of [[], [0xf0, 1, 2, 0xf7]]) assert.throws(() => m.send("m", v), TypeError);
  const messages = [[0x91, 60, 99], [0xc3, 7], [0xd1, 4], [0xf1, 6], [0xf2, 1, 2], [0xf3, 9], [0xf8]];
  messages.forEach((v, i) => m.send("m", i % 2 ? Uint8Array.from(v) : v));
  await render(m, {frames: 128});
  assert.deepEqual(got, messages.map(v => ({value: Uint8Array.from(v), time: 0})));
  const b = await listen("flip");
  b.send("x", true);
  await render(b, {frames: 128});
  assert.deepEqual(got, [{value: false, time: 128 / context.sampleRate}]);
  const p = await listen("pulse");
  p.send("x", undefined, 259 / context.sampleRate);
  await render(p, {frames: 128});
  assert.deepEqual(got, [{value: undefined, time: 259 / context.sampleRate}]);
};
