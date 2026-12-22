// §14.3, S-1488. Mixed widths, 1 -> 2 and 2 -> 1, then a disconnected input.
module.exports = async ({ createNode, context, render, finished, assert }) => {
  const node = await createNode(context, "wt_mix", { init: { bias: 1 } });
  const signal = x => Array(256).fill(x);
  const gain = signal(2).fill(1, 37);
  const out = await render(node, { frames: 256, inputs: [[signal(1), signal(3)], [signal(1)]], params: {gain} });
  const f = Math.fround;
  const fade = gain.map((_, i) => f(1 - f(Math.max(0, 95 - i) * f(1 / 96))));
  assert.deepEqual(out, [[fade.map((v, i) => f(2 * v * gain[i] + 1))], [fade, fade]]);
  assert.deepEqual((await render(node, { frames: 128 }))[0][0], Array(128).fill(1));
  node.close();
  node.close();
  assert.deepEqual((await render(node, { frames: 128 }))[0][0], Array(128).fill(0));
  assert(finished(node));
};
