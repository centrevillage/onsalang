module.exports = async ({ createNode, context, render, assert }) => {
  const n = await createNode(context, "wb_steps");
  assert.throws(() => n.send("t", 1), /setTransport/);
  assert.throws(() => n.setTransport({bogus: 1}), RangeError);
  n.setTransport({playing: true, tempo: "480"});
  n.setTransport({playing: false}, 96 / 1024);
  n.setTransport({tempo: 240}, 32 / 1024);
  n.setTransport({playing: true, beat: 1}, 112 / 1024);
  const want = Array(128).fill(0);
  want[0] = 1;
  want[32] = 2;
  want[112] = 5;
  assert.deepEqual((await render(n, {frames: 128}))[0][0], want);
};
module.exports.sampleRate = 1024;
