// The web wrapper of today (runtime/js/onsa_worklet.js), in Node with a small stand-in of the audio thread: where the sixteenths begin, and where bar_start turns.
// usage: node web.mjs <tempo> <grid> <seconds> [rate]
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
const [tempo, grid, seconds, rate = 48000] = process.argv.slice(2).map(Number);
const dir = new URL('./' + (process.env.PKG ?? 'pkg') + '/target/web/', import.meta.url);
globalThis.sampleRate = rate; globalThis.currentFrame = 0;
globalThis.AudioWorkletProcessor = class { constructor() { this.port = { postMessage() {}, onmessage: null }; } };
const made = {}; globalThis.registerProcessor = (name, c) => { made[name.split('#')[1]] = c; };
await import(new URL('bt_beat.js', dir));
const module = new WebAssembly.Module(readFileSync(new URL('bt_beat.wasm', dir)));
const p = new made.bt_steps({ processorOptions: { init: {}, module } });
p.port.onmessage({ data: { at: 0, move: { tempo, beat: 0, playing: true } } });
const total = Math.floor(seconds * rate / 128) * 128, A = new Float32Array(total), D = new Float32Array(total), bars = [];
let bar = 0;
for (let n = 0; n < total; n += 128) {
  globalThis.currentFrame = n;
  p.process([], [[A.subarray(n, n + 128), D.subarray(n, n + 128)]], { grid: Float32Array.of(grid) });
  const b = p.schedule.bar(p.schedule.state.beat + (n - p.schedule.state.frame) * tempo / 60 / rate);
  if (b !== bar) { bars.push([b, n]); bar = b; }
}
const B = BigInt(Math.round(tempo * 1000)) * BigInt(grid), R = 60000n * BigInt(rate);
for (const [name, x] of [['A add', A], ['D mul+ahead', D]]) {
  let steps = 0, late = 0, early = 0, on = 0;
  for (let m = 1n; ; m++) {
    const want = Number((m * R + B - 1n) / B); if (want >= total - 2) break;
    steps++; on += (m * R) % B === 0n; if (x[want] < Number(m) + 1) late++; else if (x[want - 1] >= Number(m) + 1) early++;
  }
  console.log(`${tempo} BPM, 1/${grid} beat, ${rate} Hz, ${name}: ${steps} steps, ${on} on a sample, late ${late}, early ${early}`);
}
// The bar is written for a whole call: the right call is the first whose head is at or after the bar.
let wrong = 0; for (const [b, n] of bars) { const want = Number((BigInt(Math.round(b)) * R + BigInt(Math.round(tempo * 1000)) - 1n) / BigInt(Math.round(tempo * 1000))); if (Math.ceil(want / 128) * 128 !== n) wrong++; }
console.log(`  bar_start: ${bars.length} bars, ${wrong} written a call late`);
