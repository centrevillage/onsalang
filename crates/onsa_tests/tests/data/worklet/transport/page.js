// M6-04 U3b/t: `setTransport` (spec 14.3, 11.7, 11.11, 9.2; S-1495, S-1488 (3)). The flows are those of fx.onsa.
// At 22500 BPM and 48000 Hz a beat is 128 samples, so one block of 128 samples is one beat and every value is exact. A
// position of `beat` is read at the head of each call; a call is split only where something changes.
"use strict";
const f = Math.fround;
const arr = (length, at) => Array.from({ length }, (_, i) => at(i));

module.exports = async ({ createNode, context, render, errors, assert }) => {
  const same = (got, want, what) => {
    assert.equal(got.length, want.length, `${what}: length`);
    const i = want.findIndex((w, k) => got[k] !== w);
    assert.ok(i < 0, `${what}: sample ${i}: got ${got[i]}, want ${want[i]}`);
  };
  const sr = context.sampleRate;
  const now = () => Math.round(context.currentTime * sr);
  // A time whose position is `frame`.
  const at = (frame) => (frame - 0.5) / sr;
  // The value of a list of steps [from, value] at i; `first` before the first of them.
  const steps = (list, first = 0) => (i) => list.reduce((v, [from, w]) => (i >= from ? w : v), first);
  const blocks = (...values) => (i) => values[Math.floor(i / 128)];

  // The five outputs of wr_host; a number is a constant, a function is of the sample.
  const names = ["hist", "tempo", "beat", "bar", "sig"];
  const reads = async (node, frames, want, what) => {
    const out = await render(node, { frames });
    assert.equal(out.length, 5, what);
    names.forEach((name, k) => {
      if (want[name] === undefined) return;
      const w = typeof want[name] === "function" ? want[name] : () => want[name];
      same(out[k][0], arr(frames, w), `${what}: ${name}`);
    });
  };
  const host = () => createNode(context, "wr_host");
  const idle = { hist: 0, tempo: 120, beat: 0, bar: 0, sig: 404 };

  // Never passed: 120, beat 0, bar_start 0, 4 / 4, stopped.
  await reads(await host(), 512, idle, "never passed");

  // Playing from the head of the first call: a Start (the beat is 0), the beat and the bar advance.
  const run = await host();
  run.setTransport({ tempo: 22500, playing: true });
  await reads(run, 1280, { hist: 1, tempo: 22500, beat: (i) => Math.floor(i / 128), bar: (i) => 4 * Math.floor(i / 512), sig: 404 }, "playing");
  await reads(run, 128, { hist: 1, beat: 10, bar: 8 }, "playing: a later render");

  // A change of the tempo inside a block: the beat goes on from where it is; no event. The bar goes on too. The second call
  // is made first: the times order the changes, not the calls.
  const faster = await host();
  let base = now();
  faster.setTransport({ tempo: 45000 }, at(base + 200));
  faster.setTransport({ tempo: 22500, playing: true });
  await reads(
    faster,
    768,
    {
      hist: 1,
      tempo: steps([[200, 45000]], 22500),
      beat: steps([[128, 1], [200, 1.5625], [256, 2.4375], [384, 4.4375], [512, 6.4375], [640, 8.4375]]),
      bar: steps([[384, 4], [640, 8]]),
    },
    "a change of the tempo",
  );

  // Stop keeps the position; playing again at a beat that is not 0 is a Continue.
  const paused = await host();
  base = now();
  paused.setTransport({ tempo: 22500, playing: true });
  paused.setTransport({ playing: false }, at(base + 384));
  paused.setTransport({ playing: true }, at(base + 768));
  await reads(
    paused,
    1024,
    {
      hist: steps([[384, 13], [768, 132]], 1),
      tempo: 22500,
      beat: blocks(0, 1, 2, 3, 3, 3, 3, 4),
      bar: steps([[896, 4]]),
    },
    "stop and continue",
  );

  // Stopped after the first bar: the bar stays.
  const late = await host();
  base = now();
  late.setTransport({ tempo: 22500, playing: true });
  late.setTransport({ playing: false }, at(base + 640));
  await reads(late, 768, { hist: steps([[640, 13]], 1), beat: blocks(0, 1, 2, 3, 4, 5), bar: steps([[512, 4]]) }, "a stop in the second bar");

  // Jumps while playing, and `playing: true` while playing: no event. A second Stop: no event.
  const jumps = await host();
  base = now();
  jumps.setTransport({ tempo: 22500, playing: true });
  jumps.setTransport({ beat: 32, bar_start: 32 }, at(base + 384));
  jumps.setTransport({ beat: 8, bar_start: 8, playing: true }, at(base + 640));
  jumps.setTransport({ playing: false }, at(base + 840));
  jumps.setTransport({ playing: false }, at(base + 900));
  await reads(
    jumps,
    1024,
    {
      hist: steps([[840, 13]], 1),
      beat: steps([[128, 1], [256, 2], [384, 32], [512, 33], [640, 8], [768, 9], [840, 9.5625]]),
      bar: steps([[384, 32], [640, 8]]),
      sig: 404,
    },
    "jumps",
  );

  // A time ahead: nothing changes before it; the values are those of its position.
  const ahead = await host();
  base = now();
  ahead.setTransport({ tempo: 22500, playing: true }, at(base + 1000));
  for (let k = 0; k < 9; k++) {
    const p = (i) => 128 * k + i;
    await reads(
      ahead,
      128,
      {
        hist: (i) => (p(i) < 1000 ? 0 : 1),
        tempo: (i) => (p(i) < 1000 ? 120 : 22500),
        beat: () => (k < 8 ? 0 : 0.1875),
      },
      `a time ahead: block ${k}`,
    );
  }

  // A past time and a time that is not finite: the head of the next call, with the values as they are given.
  const behind = await host();
  await reads(behind, 256, idle, "before a past time");
  behind.setTransport({ tempo: 22500, beat: 5, playing: true }, at(now() - 246));
  await reads(behind, 256, { hist: 2, tempo: 22500, beat: blocks(5, 6) }, "a past time");
  behind.setTransport({ beat: 20 }, NaN);
  await reads(behind, 128, { hist: 2, beat: 20 }, "the time NaN");
  behind.setTransport({ beat: 40 }, Infinity);
  await reads(behind, 128, { hist: 2, beat: 40 }, "the time Infinity");

  // Start or Continue by the beat of the position where it starts to play.
  const where = await host();
  where.setTransport({ tempo: 22500, beat: 8 });
  await reads(where, 128, { hist: 0, tempo: 22500, beat: 8 }, "stopped at 8");
  where.setTransport({ playing: true });
  await reads(where, 256, { hist: 2, beat: blocks(8, 9) }, "from 8: a Continue");
  where.setTransport({ playing: false });
  await reads(where, 128, { hist: 23, beat: 10 }, "stopped at 10");
  where.setTransport({ beat: 0, playing: true });
  await reads(where, 256, { hist: 231, beat: blocks(0, 1) }, "from 0: a Start");

  // bar_start advances by bars of sig_num * 4 / sig_den beats.
  const signature = async (values, sig, beats, bars, what) => {
    const node = await host();
    node.setTransport({ tempo: 22500, playing: true, ...values });
    await reads(node, 128 * beats.length, { beat: blocks(...beats), bar: blocks(...bars), sig }, what);
  };
  const nine = [0, 1, 2, 3, 4, 5, 6, 7, 8];
  await signature({ sig_num: 3, sig_den: 4 }, 304, nine, [0, 0, 0, 3, 3, 3, 6, 6, 6], "3/4");
  await signature({ sig_num: 6, sig_den: 8 }, 608, nine, [0, 0, 0, 3, 3, 3, 6, 6, 6], "6/8");
  await signature({ sig_num: 7, sig_den: 8 }, 708, nine, [0, 0, 0, 0, 3.5, 3.5, 3.5, 7, 7], "7/8");
  await signature({ sig_num: 3, beat: 5, bar_start: 4 }, 304, [5, 6, 7, 8, 9, 10], [4, 4, 7, 7, 7, 10], "a given bar_start");
  const changed = await host();
  base = now();
  changed.setTransport({ tempo: 22500, playing: true });
  changed.setTransport({ sig_num: 3, bar_start: 6 }, at(base + 768));
  await reads(
    changed,
    1280,
    { beat: (i) => Math.floor(i / 128), bar: steps([[512, 4], [768, 6], [1152, 9]]), sig: steps([[768, 304]], 404) },
    "a change of the signature",
  );

  // A field that is left out is not changed.
  const kept = await host();
  kept.setTransport({ tempo: 90, beat: 2.5, bar_start: 1.5, sig_num: 5, sig_den: 8 });
  await reads(kept, 128, { hist: 0, tempo: 90, beat: 2.5, bar: 1.5, sig: 508 }, "all fields");
  kept.setTransport({ tempo: 100 });
  await reads(kept, 128, { hist: 0, tempo: 100, beat: 2.5, bar: 1.5, sig: 508 }, "the tempo alone");
  kept.setTransport({ sig_den: 16 });
  await reads(kept, 128, { tempo: 100, beat: 2.5, bar: 1.5, sig: 516 }, "sig_den alone");
  kept.setTransport({});
  await reads(kept, 128, { hist: 0, tempo: 100, beat: 2.5, bar: 1.5, sig: 516 }, "no field");
  kept.setTransport({ tempo: undefined, beat: undefined, bar_start: undefined, sig_num: undefined, playing: undefined, other: undefined });
  await reads(kept, 128, { hist: 0, tempo: 100, beat: 2.5, bar: 1.5, sig: 516 }, "undefined is a field that is left out");
  kept.setTransport({ beat: -8, bar_start: -12 });
  await reads(kept, 128, { tempo: 100, beat: -8, bar: -12, sig: 516 }, "negative positions");
  base = now();
  kept.setTransport({ tempo: 60 }, at(base + 40));
  kept.setTransport({ beat: 3 }, at(base + 40));
  kept.setTransport({ tempo: 70 }, at(base + 80));
  kept.setTransport({ tempo: 80 }, at(base + 80));
  await reads(kept, 128, { tempo: steps([[40, 60], [80, 80]], 100), beat: steps([[40, 3]], -8) }, "two calls at one position");

  // A field it does not know is an error.
  const unknown = await host();
  assert.equal(typeof unknown.setTransport, "function");
  assert.throws(() => unknown.setTransport({ bpm: 90 }), "bpm");
  assert.throws(() => unknown.setTransport({ barStart: 1 }), "barStart");
  assert.throws(() => unknown.setTransport({ sigNum: 3 }), "sigNum");
  await reads(unknown, 128, idle, "after the unknown fields");

  // A number field is made a number, and one that does not convert is an error (S-1499); a number that does not pass the
  // checks of 14.3 is read as the default.
  const odd = await host();
  const value = async (values, want, what) => {
    odd.setTransport(values);
    await reads(odd, 128, want, what);
  };
  await value({ tempo: "90", sig_num: "3" }, { tempo: 90, sig: 304 }, "strings");
  for (const key of ["tempo", "beat", "bar_start", "sig_num", "sig_den"]) for (const v of ["abc", NaN, {}, 5n]) {
    assert.throws(() => odd.setTransport({ tempo: 60, [key]: v }), { name: "TypeError", message: new RegExp(`^${key} takes`) });
  }
  await reads(odd, 128, { tempo: 90, sig: 304 }, "after the values that do not convert");
  for (const tempo of [0, -60, Infinity]) {
    await value({ tempo: 90 }, { tempo: 90 }, "a good tempo");
    await value({ tempo }, { tempo: 120 }, `the tempo ${tempo}`);
  }
  await value({ beat: 7, bar_start: 4 }, { beat: 7, bar: 4 }, "good positions");
  await value({ beat: -Infinity, bar_start: Infinity }, { beat: 0, bar: 0 }, "positions that are not finite");
  await value({ sig_num: 0, sig_den: 2.5 }, { sig: 404 }, "a signature of 0 and of 2.5");
  await value({ sig_num: 65536, sig_den: 65535 }, { sig: 400 + 65535 }, "the edge of U16");
  await value({ sig_num: 2.5, sig_den: -4 }, { sig: 404 }, "a signature of 2.5 and of -4");
  await value({ sig_num: 1, sig_den: 1 }, { sig: 101 }, "1 / 1");

  // Playing with a tempo that does not pass: the beat advances at the tempo that is written, 120.
  const zero = await host();
  zero.setTransport({ tempo: 0, playing: true });
  const slow = await render(zero, { frames: 384 });
  same(slow[1][0], arr(384, () => 120), "the tempo 0 while playing");
  slow[2][0].forEach((v, i) => assert.ok(Math.abs(v - (128 * Math.floor(i / 128)) / 24000) < 1e-7, `beat at 120: ${i}: ${v}`));

  // `@host` inputs and no transport.Event input; a transport.Event input and no `@host` input; neither.
  const only = await createNode(context, "wr_only_host");
  let pair = await render(only, { frames: 128 });
  same(pair[0][0], arr(128, () => 0), "only @host: the beat");
  same(pair[0][1], arr(128, () => 120), "only @host: the tempo");
  only.setTransport({ tempo: 22500, playing: true });
  pair = await render(only, { frames: 384 });
  same(pair[0][0], arr(384, blocks(0, 1, 2)), "only @host: playing");
  same(pair[0][1], arr(384, () => 22500), "only @host: the new tempo");

  const plays = await createNode(context, "wr_plays");
  const state = async (values, want, what) => {
    plays.setTransport(values);
    same((await render(plays, { frames: 128 }))[0][0], arr(128, () => want), `only transport.Event: ${what}`);
  };
  await state({ tempo: 90 }, 0, "a tempo is no event");
  await state({ playing: true }, 1, "a Start");
  await state({ playing: false }, 13, "a Stop");
  await state({ beat: 4, playing: true }, 132, "a Continue");

  const neither = await createNode(context, "wr_neither");
  assert.doesNotThrow(() => neither.setTransport({ tempo: 90, beat: 3, playing: true }));
  const n = await render(neither, { frames: 256 });
  same(n[0][0], arr(256, (i) => 10 * (i + 1) + 1), "neither: playing");
  assert.doesNotThrow(() => neither.setTransport({ playing: false }, at(now() + 5)));
  const m = await render(neither, { frames: 128 });
  same(m[0][0], arr(128, (i) => 10 * (i + 257) + 1), "neither: stopped");

  // A transport.Event input takes no `send`.
  const no = await host();
  assert.throws(() => no.send("t", 1), { name: "RangeError" });
  await reads(no, 128, idle, "after the send");

  // At one position the change of the play state is before the events of `send`, whatever the order of the calls: a Start
  // resets the sum and then the value is added. A Continue does not reset.
  const marked = await createNode(context, "wr_marked");
  base = now();
  marked.send("v", 3, at(base + 10));
  marked.send("v", 5, at(base + 40));
  marked.setTransport({ playing: true }, at(base + 40));
  marked.send("v", 1, at(base + 80));
  marked.setTransport({ playing: false }, at(base + 90));
  marked.setTransport({ playing: true }, at(base + 100));
  marked.setTransport({ playing: false }, at(base + 110));
  marked.send("v", 2, at(base + 120));
  marked.setTransport({ beat: 0, playing: true }, at(base + 120));
  const sums = await render(marked, { frames: 128 });
  same(sums[0][0], arr(128, steps([[10, 3], [40, 5], [80, 6], [120, 2]])), "the order at one position");

  // Two nodes have their own transports.
  const a = await host();
  const b = await host();
  a.setTransport({ tempo: 22500, playing: true });
  await reads(a, 256, { hist: 1, tempo: 22500, beat: blocks(0, 1) }, "the first node");
  await reads(b, 256, idle, "the second node");

  // A delay that follows the tempo: 0.75 beats are 18000 samples at 120 and 375 samples at 5760 BPM. The impulse is after
  // the fade-in.
  const echoes = async (tempo, frames, delay, what) => {
    const node = await createNode(context, "wr_sync_delay");
    node.parameters.get("feedback").value = 0.5;
    if (tempo !== undefined) node.setTransport({ tempo });
    const x = arr(frames, (i) => (i === 128 ? 1 : 0));
    const out = await render(node, { frames, inputs: [[x]] });
    same(out[0][0], arr(frames, (i) => (i >= 128 && (i - 128) % delay === 0 ? 2 ** -((i - 128) / delay) : 0)), what);
  };
  await echoes(undefined, 18304, 18000, "the delay with no tempo passed");
  await echoes(5760, 1280, 375, "the delay at 5760");

  // A sequencer of 16 steps: a step is a sixteenth note, 32 samples at 22500; it gives its number + 1.
  const seq = await createNode(context, "wr_seq16");
  const plays16 = async (frames, want, what) => same((await render(seq, { frames }))[0][0], arr(frames, want), `the sequencer: ${what}`);
  const clicks = (from) => (i) => (i % 32 === 0 ? ((from + i / 32) % 16) + 1 : 0);
  await plays16(512, () => 0, "stopped");
  seq.setTransport({ tempo: 22500, playing: true });
  await plays16(768, clicks(0), "from the start");
  seq.setTransport({ playing: false });
  await plays16(256, () => 0, "stopped at the beat 6");
  seq.setTransport({ playing: true });
  await plays16(256, clicks(8), "goes on");
  base = now();
  seq.setTransport({ beat: 2 }, at(base + 200));
  await plays16(384, (i) => (i < 200 ? clicks(0)(i) : (i - 200) % 32 === 0 ? 9 + (i - 200) / 32 : 0), "a jump to the beat 2");
  assert.equal(errors.length, 0, String(errors));

  // Two nodes told with one time start at one frame, and their beats stay together; the one told nothing stays at rest.
  const together = [await createNode(context, "wr_only_host"), await createNode(context, "wr_only_host")];
  const still = await createNode(context, "wr_only_host");
  const start = context.currentTime + 200 / context.sampleRate;
  for (const node of together) node.setTransport({ tempo: 90, beat: 1, playing: true }, start);
  const [one, two, rest] = await render([...together, still], { frames: 512 });
  assert.deepEqual(one, two, "two nodes with one time");
  assert.ok(one[0][0].slice(200).some((v) => v > 1), "the beat goes on");
  assert.notDeepEqual(one, rest, "a node that was told nothing");

  // A panic and the recovery: the next call starts from init, the page's values stay, and a playing transport comes to the
  // flow again as a Continue at its position 0.
  const fragile = async (node, frames, k, want, what) => {
    const out = await render(node, { frames, params: k === undefined ? {} : { k } });
    ["hist", "beat", "n"].forEach((name, j) => same(out[j][0], arr(frames, want[name]), `${what}: ${name}`));
  };
  const zeros = { hist: () => 0, beat: () => 0, n: () => 0 };
  const hurt = await createNode(context, "wr_fragile");
  const told = [];
  hurt.addEventListener("panic", (e) => told.push(e.detail));
  hurt.setTransport({ tempo: 22500, playing: true });
  await fragile(hurt, 256, undefined, { hist: () => 1, beat: blocks(0, 1), n: (i) => i + 1 }, "before the panic");
  await fragile(hurt, 128, 7, zeros, "the panic");
  await fragile(hurt, 256, undefined, { hist: () => 2, beat: blocks(3, 4), n: (i) => i + 1 }, "after the panic");
  assert.equal(told.length, 1, "one panic event");
  assert.ok(told[0].message.includes("zq_transport_boom"), told[0].message);
  assert.equal(errors.length, 1, "one line in console.error");

  // Stopped: nothing comes after the recovery.
  const calm = await createNode(context, "wr_fragile");
  await fragile(calm, 128, 7, zeros, "stopped: the panic");
  await fragile(calm, 128, undefined, { hist: () => 0, beat: () => 0, n: (i) => i + 1 }, "stopped: after the panic");

  // The recovery at the position of a change: the flow counts from "stopped", so it is told the state after the change.
  const meets = async (change, hist, beat, what, playing = true) => {
    const node = await createNode(context, "wr_fragile");
    node.setTransport({ tempo: 22500, playing });
    await fragile(node, 256, undefined, { hist: () => +playing, beat: playing ? blocks(0, 1) : () => 0, n: (i) => i + 1 }, `${what}: before`);
    await fragile(node, 128, 7, zeros, `${what}: the panic`);
    for (const c of change) node.setTransport(c);
    await fragile(node, 128, undefined, { hist: () => hist, beat: () => beat, n: (i) => i + 1 }, what);
  };
  await meets([{ playing: false }], 0, 3, "a stop at the recovery");
  await meets([{ beat: 0 }], 1, 0, "a jump to the start at the recovery");
  await meets([{ tempo: 22500 }, { beat: 0 }], 1, 0, "two changes at the recovery");
  await meets([{ playing: false }, { beat: 8, playing: true }], 2, 8, "a stop and a continue at the recovery");
  await meets([{ playing: true }, { playing: false }], 0, 0, "a start and a stop at the recovery", false);
};
