// Same trace as driver.c. Copy the snapshots before the next process call.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
// hot_swap.rs runs node -e in crates/onsa_tests.
import { moveState } from '../onsa_web/onsa_state.js';
const cases = JSON.parse(readFileSync(0, 'utf8'));
const out = [];

function guards() {
  const make = id => ({id, memory: new WebAssembly.Memory({initial: 1}), state: 4, bulk: 0});
  const a = make('A'), b = make('B');
  const bytes = v => new Uint8Array(v.memory.buffer, v.state, 2);
  bytes(a).set([7, 8]);
  bytes(b).set([1, 2]);
  const map = {from: 'stale', to: 'B', copies: [0, 1].map(i =>
    ({old_bulk: false, new_bulk: false, old: i, new: i, size: 1, below: 8, ready: []}))};
  assert.equal(moveState(a, b, map), false);
  assert.deepEqual([...bytes(b)], [1, 2]);
  map.from = 'A';
  assert.equal(moveState(a, b, map), true);
  assert.deepEqual([...bytes(b)], [7, 2]);
}

function open({id, wasm}) {
  const mod = new WebAssembly.Module(Uint8Array.from(wasm));
  const [section] = WebAssembly.Module.customSections(mod, 'onsa');
  const [flow] = JSON.parse(new TextDecoder().decode(section)).flows;
  const w = new WebAssembly.Instance(mod).exports;
  const base = w.memory.grow(Math.ceil((flow.size + 100) / 65536)) * 65536;
  const state = new Uint8Array(w.memory.buffer, base, flow.size);
  const x = new Float32Array(w.memory.buffer, base + Math.ceil(flow.size / 4) * 4, 12);
  const y = x.byteOffset + x.byteLength;
  function run(t, n) {
    for (let i = 0; i < n; i++) x[i] = [-1, 1, 3, 3, -1][(t + i) % 5];
    assert.equal(w.play_f_process(base, x.byteOffset, y, n), 0);
    out.push(Buffer.from(state));
    if (n === 1) out.push(Buffer.from(new Uint8Array(w.memory.buffer, y, 4)));
  }
  function init() {
    state.fill(0xa5);
    assert.equal(w.play_f_init(base, 0, 48000), 0);
  }
  return {id, memory: w.memory, state: base, bulk: 0, bytes: state, run, init};
}

guards();
for (const c of cases) {
  const a = open(c.old), b = open(c.new);
  a.init();
  for (let t = 0; t < 12; t++) a.run(t, 1);
  for (const n of [11, 12]) {
    a.init();
    a.run(0, n);
    b.init();
    assert.equal(moveState(a, b, c.map), c.map !== null);
    out.push(Buffer.from(b.bytes));
    for (let t = n; t < n + 40; t++) {
      a.run(t, 1);
      b.run(t, 1);
    }
    if (c.fresh) {
      b.init();
      for (let t = n; t < n + 40; t++) b.run(t, 1);
    }
  }
}
process.stdout.write(Buffer.concat(out));
