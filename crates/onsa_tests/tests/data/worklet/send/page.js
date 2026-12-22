// M6-04 U3b/t: `send` (spec 11.11, 14.3, 14.4, 11.6; S-1488 (3), S-1495). The position of an event is
// ceil(time * sampleRate); a time that is omitted, past or not finite is the head of the next call; the events of one position
// keep the order they were sent in. The flows are those of fx.onsa.
"use strict";
const f = Math.fround;
const arr = (length, at) => Array.from({ length }, (_, i) => at(i));
// The factor after an initialization: line~(1.0, 0.002) of std.dsp over n = 0.002 * sample rate samples (spec 14.3).
const fade = (n) => (i) => (i < n - 1 ? f(1 - f((n - 1 - i) * f(1 / n))) : 1);
const gain = fade(96);
// The value of a list of steps [from, value] at i; `first` before the first of them.
const steps = (list, first = 0) => (i) => list.reduce((v, [from, w]) => (i >= from ? w : v), first);

module.exports = async ({ createNode, context, render, errors, assert }) => {
  const same = (got, want, what) => {
    assert.equal(got.length, want.length, `${what}: length`);
    const i = want.findIndex((w, k) => got[k] !== w);
    assert.ok(i < 0, `${what}: sample ${i}: got ${got[i]}, want ${want[i]}`);
  };
  const sr = context.sampleRate;
  const now = () => Math.round(context.currentTime * sr);
  // A time whose position is `frame`, half a sample before it: it does not turn on the last bit of the product.
  const at = (frame) => (frame - 0.5) / sr;

  const refuses = (node, name, ...args) =>
    assert.throws(() => node.send(name, ...args), { name: "TypeError", message: new RegExp(`^${name} takes`) });

  // Every position from 1 to 1000 of the first render, sent as position / sampleRate: the frame is ceil(time * sampleRate)
  // in binary64, as Chrome and WebKit place setValueAtTime (7 / 48000 * 48000 is above 7, so frame 8), so a knob and a note of one time meet.
  const sweep = await createNode(context, "ws_last");
  let base = now();
  for (let p = 1; p <= 1000; p++) sweep.send("v", p, (base + p) / sr);
  const all = await render(sweep, { frames: 1152 });
  const placed = (p) => Math.ceil(((base + p) / sr) * sr) - base;
  same(all[0][0], arr(1152, (i) => { let v = 0; for (let p = 1; p <= 1000; p++) if (placed(p) <= i) v = p; return v; }), "every position");

  // A time many blocks ahead waits for its block.
  const late = await createNode(context, "ws_last");
  base = now();
  late.send("v", 7, at(base + 700));
  for (let k = 0; k < 6; k++) {
    const out = await render(late, { frames: 128 });
    same(out[0][0], arr(128, (i) => (128 * k + i < 700 ? 0 : 7)), `far ahead: block ${k}`);
  }

  // Between two samples: the next one.
  const between = await createNode(context, "ws_last");
  base = now();
  between.send("v", 1, (base + 10.5) / sr);
  between.send("v", 2, (base + 20.01) / sr);
  between.send("v", 3, (base + 29.99) / sr);
  const half = await render(between, { frames: 128 });
  same(half[0][0], arr(128, steps([[11, 1], [21, 2], [30, 3]])), "between two samples");

  // No time, a past time and a time that is not finite: the head of the next call.
  const head = await createNode(context, "ws_last");
  await render(head, { frames: 256 });
  const times = {
    "no time": () => [],
    "a past time": () => [at(now() - 100)],
    "the time 0": () => [0],
    "a negative time": () => [-1],
    "the time of the head": () => [now() / sr],
    NaN: () => [NaN],
    Infinity: () => [Infinity],
    "-Infinity": () => [-Infinity],
  };
  let value = 0;
  for (const [what, time] of Object.entries(times)) {
    value += 1;
    head.send("v", value, ...time());
    const out = await render(head, { frames: 128 });
    same(out[0][0], arr(128, () => value), what);
  }

  // One position: the order of `send`. Positions: their own order, whatever the order of `send`.
  const order = await createNode(context, "ws_hist");
  base = now();
  for (const v of [3, 1, 2]) order.send("v", v, at(base + 50));
  const one = await render(order, { frames: 128 });
  same(one[0][0], arr(128, steps([[50, 3]])), "one position: the count");
  same(one[1][0], arr(128, steps([[50, 312]])), "one position: the order of send");

  const sorted = await createNode(context, "ws_hist");
  base = now();
  sorted.send("v", 2, at(base + 200));
  sorted.send("v", 1, at(base + 100));
  const two = await render(sorted, { frames: 256 });
  same(two[1][0], arr(256, steps([[100, 1], [200, 12]])), "the positions, not the order of send");

  // Past times and no time are all the head of the next call, so the order of `send` stays.
  const past = await createNode(context, "ws_hist");
  await render(past, { frames: 256 });
  base = now();
  past.send("v", 4, at(base - 10));
  past.send("v", 5, at(base - 100));
  past.send("v", 6);
  past.send("v", 7, at(base));
  const flat = await render(past, { frames: 128 });
  same(flat[1][0], arr(128, () => 4567), "past times: the order of send");

  // Two inputs at one position: a reset by `b` and an addition by `a` in the order they were sent.
  const both = await createNode(context, "ws_order");
  base = now();
  const to = (name, v, p) => both.send(name, v, at(base + p));
  to("b", 1, 20);
  to("a", 5, 20);
  to("a", 7, 40);
  to("b", 1, 40);
  to("a", 2, 60);
  to("b", 1, 80);
  to("a", 9, 80);
  const crossed = await render(both, { frames: 128 });
  same(crossed[0][0], arr(128, steps([[20, 5], [40, 0], [60, 2], [80, 9]])), "two inputs");

  // A note at the position of a change of a knob sees the new value; a note before it sees the old one.
  const knob = await createNode(context, "ws_knob");
  const on = [0x90, 60, 100];
  base = now();
  knob.send("m", on, at(base + 39));
  knob.send("m", on, at(base + 40));
  const turned = await render(knob, { frames: 128, params: { g: arr(128, (i) => (i < 40 ? 1 : 5)) } });
  same(turned[0][0], arr(128, steps([[39, 1], [40, 5]])), "a note where the knob changes");
  same(turned[1][0], arr(128, (i) => (i < 40 ? 1 : 5)), "the knob");

  const later = await createNode(context, "ws_knob");
  base = now();
  later.send("m", on, at(base + 40));
  const same40 = await render(later, { frames: 128, params: { g: arr(128, (i) => (i < 40 ? 1 : 5)) } });
  same(same40[0][0], arr(128, steps([[40, 5]])), "one note where the knob changes");
  // At the head of a block, and before a change inside it.
  later.send("m", on);
  const headed = await render(later, { frames: 128, params: { g: 8 } });
  same(headed[0][0], arr(128, () => 8), "a note with no time sees the knob of its block");
  later.send("m", on, at(now() + 10));
  const early = await render(later, { frames: 128, params: { g: arr(128, (i) => (i < 64 ? 2 : 9)) } });
  same(early[0][0], arr(128, steps([[10, 2]], 8)), "a note before the change keeps the old value");

  // Each type of an input.
  const flag = await createNode(context, "ws_flag");
  base = now();
  flag.send("e", true, at(base + 5));
  flag.send("e", false, at(base + 10));
  flag.send("e", true, at(base + 15));
  const bools = await render(flag, { frames: 128 });
  same(bools[0][0], arr(128, steps([[5, 1], [10, 2], [15, 3]])), "Bool: the count");
  same(bools[1][0], arr(128, steps([[5, 2], [10, 21], [15, 212]])), "Bool: the values");

  for (const [v, want] of [["x", 2], ["", 1], [0, 1]]) {
    flag.send("e", v);
    const out = await render(flag, { frames: 128 });
    assert.equal(out[1][0][0] % 10, want, `Bool: ${JSON.stringify(v)}`);
  }

  const byte = await createNode(context, "ws_byte");
  base = now();
  byte.send("v", 200, at(base + 5));
  byte.send("v", 0, at(base + 10));
  byte.send("v", 255, at(base + 20));
  const bytes = await render(byte, { frames: 128 });
  same(bytes[0][0], arr(128, steps([[5, 200], [10, 0], [20, 255]])), "U8");

  // An integer outside its type wraps, and a value that converts to a number is that number.
  for (const [v, want] of [[300, 44], [-1, 255], [1.7, 1], ["60", 60], [true, 1], [null, 0]]) {
    byte.send("v", v);
    same((await render(byte, { frames: 128 }))[0][0], arr(128, () => want), `U8: ${v}`);
  }

  const single = await createNode(context, "ws_last");
  base = now();
  single.send("v", 0.1, at(base + 5));
  const rounded = await render(single, { frames: 128 });
  same(rounded[0][0], arr(128, steps([[5, f(0.1)]])), "F32");

  const fine = await createNode(context, "ws_fine");
  base = now();
  fine.send("v", 1 + 2 ** -30, at(base + 5));
  fine.send("v", 1, at(base + 10));
  fine.send("v", 1 + 2 ** -29, at(base + 20));
  const doubles = await render(fine, { frames: 128 });
  same(doubles[0][0], arr(128, steps([[5, 1], [10, 0], [20, 2]])), "F64 keeps its bits");

  // A value that does not convert is an error where it is sent; nothing comes to the flow, and the node goes on.
  for (const v of [undefined, "abc", NaN, {}, 5n]) refuses(single, "v", v);
  same((await render(single, { frames: 128 }))[0][0], arr(128, () => f(0.1)), "after the values that do not convert");

  const ticks = await createNode(context, "ws_ticks");
  refuses(ticks, "t", now() / sr); // the time without the value
  ticks.send("t");
  ticks.send("t");
  ticks.send("t");
  const three = await render(ticks, { frames: 128 });
  same(three[0][0], arr(128, () => 3), "(): three events");
  ticks.send("t");
  const four = await render(ticks, { frames: 128 });
  same(four[0][0], arr(128, () => 4), "(): one more");

  // midi.Message: one to three bytes, an array or a Uint8Array. Other values are an error (S-1499).
  // The rows are [position, bytes, kind, channel, first data byte, second data byte, the count].
  const midi = await createNode(context, "ws_midi_in");
  const rows = [
    [10, [0x90, 60, 100], 1, 0, 60, 100, 1],
    [20, new Uint8Array([0x81, 61, 5]), 2, 1, 61, 5, 2],
    [30, [0x92, 62, 0], 2, 2, 62, 0, 3],
    [40, [0xb2, 7, 127], 3, 2, 7, 127, 4],
    [50, new Uint8Array([0xe3, 127, 64]), 4, 3, 127, 64, 5],
    [60, [0xd4, 99], 5, 4, 99, 0, 6],
    [70, new Uint8Array([0xc5, 7]), 6, 5, 7, 0, 7],
    [80, [0xa6, 62, 33], 7, 6, 62, 33, 8],
    [90, [0xf8], 0, 8, 0, 0, 9],
  ];
  base = now();
  for (const [p, message] of rows) midi.send("m", message, at(base + p));
  for (const v of [[], [0x90, 60, 100, 0], new Uint8Array(5), 0x90, { note: 60 }, undefined, null, "abc", [0x90, undefined, 100]]) refuses(midi, "m", v, at(base + 100));
  refuses(midi, "m", 0x90, 60, 100);
  const messages = await render(midi, { frames: 128 });
  ["kind", "channel", "first data byte", "second data byte", "count"].forEach((what, k) => {
    same(messages[k][0], arr(128, steps(rows.map((r) => [r[0], r[2 + k]]))), `midi: ${what}`);
  });

  // With an audio input, the events inside the fade-in and at the edges of the blocks keep their positions.
  const mix = await createNode(context, "ws_mix");
  base = now();
  const marks = [[10, 1], [95, 2], [96, 3], [100, 4], [127, 5], [128, 6], [255, 7], [256, 8]];
  for (const [p, v] of marks) mix.send("v", v, at(base + p));
  const x = arr(384, () => 0.5);
  const mixed = await render(mix, { frames: 384, inputs: [[x]] });
  const v = steps(marks);
  same(mixed[0][0], arr(384, (i) => f(f(0.5 * gain(i)) + v(i))), "events with an audio input");

  // A name that is not an event input.
  const names = await createNode(context, "ws_knob");
  assert.equal(typeof names.send, "function");
  assert.throws(() => names.send("nope", 1), "no such input");
  assert.throws(() => names.send("g", 1), "a parameter");
  assert.throws(() => names.send("seen", 1), "an output");
  const audio = await createNode(context, "ws_mix");
  assert.throws(() => audio.send("x", 1), "an audio input");
  names.send("m", on);
  const still = await render(names, { frames: 128 });
  same(still[0][0], arr(128, () => 1), "the node goes on after the errors");

  // Two nodes of one flow have their own events.
  const a = await createNode(context, "ws_last");
  const b = await createNode(context, "ws_last");
  a.send("v", 1);
  b.send("v", 2);
  same((await render(a, { frames: 128 }))[0][0], arr(128, () => 1), "the first node");
  same((await render(b, { frames: 128 }))[0][0], arr(128, () => 2), "the second node");

  assert.equal(errors.length, 0, String(errors));
};
