// M6-04 U3a/t: `createNode`, the values of `init`, `module` and `close` (S-1488 (6)(7); spec 14.2, 14.4). `wasm` is the bytes of
// the .wasm of this package.
"use strict";
const f = Math.fround;
const arr = (length, at) => Array.from({ length }, (_, i) => at(i));

module.exports = async ({ createNode, context, render, finished, errors, assert, wasm }) => {
  const same = (got, want, what) => {
    assert.equal(got.length, want.length, `${what}: length`);
    const i = want.findIndex((w, k) => !Object.is(got[k], w));
    assert.ok(i < 0, `${what}: sample ${i}: got ${got[i]}, want ${want[i]}`);
  };

  // voice: [slot + 100 (flag), base] in every frame; no audio input.
  const of = (slot) => ({ slot, flag: false, base: 0 });
  const reads = async (options, left, right, what) => {
    const node = await createNode(context, "wc_voice", options);
    const out = await render(node, { frames: 256 });
    same(out[0][0], arr(256, () => left), `${what}: the first channel`);
    same(out[0][1], arr(256, () => right), `${what}: the second channel`);
  };
  await reads({ init: { slot: 3, flag: true, base: 0.25 } }, 103, 0.25, "every init value");
  await reads({ init: { slot: 0, flag: false, base: 0 } }, 0, 0, "the values 0 and false");
  await reads({ init: { slot: "4", flag: 1, base: "0.5" } }, 104, 0.5, "values that convert, as in Web Audio");
  await reads({ init: { ...of(1), flag: "x", other: undefined } }, 101, 0, "a text is true, and undefined is a field that is not written");
  await reads({ init: { ...of(1), flag: "" } }, 1, 0, "the empty text is false");
  // An I64 comes whole, and a fraction does not convert to it.
  const exact = await createNode(context, "wc_exact", { init: { n: "9007199254740993" } });
  same((await render(exact, { frames: 128 }))[0][0], arr(128, () => 1), "2^53 + 1");
  await assert.rejects(createNode(context, "wc_exact", { init: { n: 1.5 } }), { name: "TypeError", message: "n takes a value of I64" });
  await reads({ init: of(2), module: await WebAssembly.compile(wasm) }, 2, 0, "a compiled module");

  // Every field of init is needed, and undefined is a field that is not written; a value that does not convert is an
  // error too. The error names the fields (S-1499).
  const refuses = (options, words, what) =>
    assert.rejects(createNode(context, "wc_voice", options), (e) => {
      assert.equal(e.name, "TypeError", what);
      for (const word of words) assert.ok(e.message.includes(word), `${what}: no ${word} in: ${e.message}`);
      return true;
    });
  await refuses(undefined, ["slot", "flag", "base"], "no options");
  await refuses({ init: { slot: 7 } }, ["flag", "base"], "two fields left out");
  await refuses({ init: { ...of(7), base: undefined } }, ["base"], "undefined");
  for (const base of ["abc", NaN, {}, 5n]) await refuses({ init: { ...of(7), base } }, ["base", "F32"], `base: ${typeof base}`);

  // No such name (the prefix is a part of the name), no such field of init: a RangeError.
  await assert.rejects(createNode(context, "wc_nothing"), { name: "RangeError" });
  await assert.rejects(createNode(context, "voice"), { name: "RangeError", message: /wc_voice/ });
  await assert.rejects(createNode(context, "wc_voice", { init: { slots: 1 } }), { name: "RangeError" });

  // A panic of init: an Error with the message, the file and the line.
  await assert.rejects(createNode(context, "wc_voice", { init: of(10) }), (e) => {
    assert.equal(e.name, "Error");
    for (const word of ["zq_init_boom", "fx.onsa", "6"]) {
      assert.ok(e.message.includes(word), `no ${word} in: ${e.message}`);
    }
    return true;
  });

  // A flow that is in the .wasm only: a RangeError with the reason, the first one of inputs, outputs, parameters.
  const only = (name, reason) =>
    assert.rejects(createNode(context, name), (e) => {
      assert.equal(e.name, "RangeError", name);
      assert.ok(e.message.includes(reason), `${name}: no "${reason}" in: ${e.message}`);
      return true;
    });
  await only("wc_f64_in", "the input `x` is `F64` (the wrapper takes `F32`)");
  await only("wc_four", "the output `out` has 4 channels (the wrapper takes 1 or 2)");
  await only("wc_f64_knob", "the parameter `g` is `F64`");

  // A closed node ends: process gives false and its outputs are 0. Closing twice is fine, and the other node goes on.
  const a = await createNode(context, "wc_voice", { init: of(5) });
  const b = await createNode(context, "wc_voice", { init: of(6) });
  await render(a, { frames: 128 });
  a.close();
  a.close();
  // (A message reaches the other thread at the edge of a block: the first block may still be the old one.)
  const closed = await render(a, { frames: 384 });
  same(closed[0][0].slice(128), arr(256, () => 0), "closed");
  assert.equal(finished(a), true, "a closed node has ended");
  const open = await render(b, { frames: 256 });
  same(open[0][0], arr(256, () => 6), "the other node");
  assert.equal(finished(b), false, "the other node goes on");

  assert.equal(errors.length, 0, String(errors));
};
