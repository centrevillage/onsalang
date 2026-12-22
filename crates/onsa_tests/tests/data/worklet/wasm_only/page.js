// S-1488 (7). The remaining node gets no input events.
module.exports = async ({ createNode, context, render, errors, assert }) => {
  await assert.rejects(createNode(context, "wt_wide"), {name: "RangeError", message: /the input `x` is `F64`/});
  await assert.rejects(createNode(context, "wt_four"), /the output `out` has 4 channels/);
  await assert.rejects(createNode(context, "wt_missing"), RangeError);
  await assert.rejects(createNode(context, "wt_emit", {init: {extra: 1}}), RangeError);
  const node = await createNode(context, "wt_emit");
  assert.deepEqual(await render(node, {frames: 128}), [[Array(128).fill(0)]]);
  assert.deepEqual(errors, []);
};
