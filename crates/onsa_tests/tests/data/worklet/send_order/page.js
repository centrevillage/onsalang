module.exports = async ({ createNode, context, render, assert }) => {
  const n = await createNode(context, "wb_echo");
  const got = [], warnings = [];
  const rate = context.sampleRate;
  n.addEventListener("output", e => got.push([e.detail.value, e.detail.time]));
  assert.throws(() => n.send("missing", 0), RangeError);
  n.send("x", 5, 129.5 / rate);
  await render(n, {frames: 128});
  n.send("x", 1);
  n.send("x", 2, 100 / rate);
  n.send("x", 3, NaN);
  n.send("x", 4, 0);
  await render(n, {frames: 128});
  assert.deepEqual(got, [1, 2, 3, 4, 5].map(v => [v, (v === 5 ? 130 : 128) / rate]));
  got.length = 0;
  const saved = console.warn;
  console.warn = text => warnings.push(text);
  try {
    n.send("x", 0);
    for (let i = 1; i <= 2310; i++) n.send("x", i, 256.5 / rate);
    for (let i = 1; i <= 260; i++) n.send("x", i, 382.5 / rate);
    await render(n, {frames: 256});
    assert.equal(warnings.length, 1);
  } finally {
    console.warn = saved;
  }
  assert.equal(got.length, 1 + 2304 + 256);
  assert.deepEqual(got[0], [0, 256 / rate]);
  for (let i = 1; i <= 2304; i++)
    assert.deepEqual(got[i], [i, (257 + Math.floor((i - 1) / 256)) / rate]);
  assert.deepEqual(got.at(-1), [256, 383 / rate]);
};
