import fs from 'node:fs';
const SR = 48000; const [, , plain, taps, flow, tapsJson] = process.argv;
export class F {
  constructor(file, name) {
    const m = new WebAssembly.Module(fs.readFileSync(file));
    this.f = JSON.parse(new TextDecoder().decode(WebAssembly.Module.customSections(m, 'onsa')[0])).flows.find(f => f.name === name);
    this.api = new WebAssembly.Instance(m).exports; const mem = this.api.memory; this.s = mem.buffer.byteLength; mem.grow(Math.ceil((this.f.size + 65536) / 65536) + 1);
    this.p = (this.s + this.f.size + 63) & ~63; this.o = this.p + 1024; this.api[name + '_init'](this.s, 0, SR);
    const v = this.v = new DataView(mem.buffer); this.v32 = new Float32Array(mem.buffer);
    for (const x of this.f.params?.fields ?? []) if (x.ty === 'F32') v.setFloat32(this.p + x.offset, x.param.default, true);
    this.go = this.api[name + '_process'];
  }
  call(n, params) { const r = this.go(this.s, params, this.o, n); if (r) throw Error('process ' + r); }
}
const N = 48000 * 4, B = 128, ns = (f) => { const t = performance.now(); f(); return ((performance.now() - t) * 1e6 / N).toFixed(1); };
const list = Object.fromEntries(JSON.parse(tapsJson));
const block = (x) => { const out = new Float32Array(N); for (let i = 0; i < N; i += B) { x.call(B, x.p); out.set(x.v32.subarray(x.o / 4, x.o / 4 + B), i); } return out; };
let a, b, c; const rec = Object.fromEntries(Object.keys(list).map(k => [k, new Float32Array(N)])); const keys = Object.keys(list).map(k => [rec[k], list[k]]);
for (let r = 0; r < 3; r++) { // the last round is the one printed
  const A = new F(plain, flow), T = new F(taps, flow), P = new F(taps, flow), Q = new F(taps, flow);
  const t1 = ns(() => { a = block(A); }), t2 = ns(() => { b = block(T); });
  c = new Float32Array(N);
  const t3 = ns(() => { for (let i = 0; i < N; i++) { P.call(1, i % B ? 0 : P.p); c[i] = P.v32[P.o / 4]; } });
  const t4 = ns(() => { for (let i = 0; i < N; i++) { Q.call(1, i % B ? 0 : Q.p); for (const [d, off] of keys) d[i] = Q.v32[(Q.s + off) / 4]; } });
  if (r === 2) console.log({ size: [A.f.size, T.f.size], 'ns/sample: plain, block 128': t1, 'signals kept, block 128': t2, 'one frame a call': t3, [`one frame a call and ${keys.length} signals read`]: t4 });
}
const same = (x, y) => x.every((v, i) => Object.is(v, y[i]));
console.log({ 'output of the kept build is the same': same(a, b), 'one frame a call is the same': same(a, c) });
if (rec.src) console.log('src == 2 phase - 1', rec.src.every((v, i) => v === Math.fround(Math.fround(2 * rec['src.phase'][i]) - 1)), 'out == (f1 + f2) * smooth', a.every((v, i) => v === Math.fround(Math.fround(rec.f1[i] + rec.f2[i]) * rec['_out.smooth_0.y'][i])));
