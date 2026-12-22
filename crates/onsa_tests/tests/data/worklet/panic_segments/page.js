// S-1487, S-1479. Keep the output on either side of a failed call.
module.exports = async ({ createNode, context, render, errors, assert }) => {
  const node = await createNode(context, "wt_fragile", {init: {slot: 0}});
  const panics = [];
  node.addEventListener("panic", e => panics.push(e.detail));
  const k = Array(128).fill(1).fill(2, 3, 7).fill(3, 8, 9);
  const out = await render(node, { frames: 128, params: {k} });
  assert.deepEqual(out[0][0].slice(0, 10), [6,6,6,0,0,0,0,6,0,6]);
  assert.equal(errors.length, 1);
  assert.equal(panics.length, 1);
  assert.equal(panics[0].line, 5);
  assert.match(panics[0].file, /main\.onsa/);
  assert(panics[0].message.length > 0);
  await assert.rejects(createNode(context, "wt_fragile", {init: {slot: 2}}), /main\.onsa:4/);
};
