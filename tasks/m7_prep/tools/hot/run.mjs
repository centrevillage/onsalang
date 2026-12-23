// Hot reload across two builds of a flow: run the old N samples, start the new, copy the mapped bytes, go on.
import fs from 'node:fs'; import { execFileSync } from 'node:child_process';
import { ONSA, OUT, bin } from '../env.mjs';
const MAP = bin('statemap'); process.chdir(OUT);
const TOML = '[package]\nname = "hot"\nedition = "2026"\n\n[export]\nprefix = "h_"\n\n[targets.web]\nkind = "wasm-worklet"\n';
const SR = 48000, B = 64, N = 6016;
function pack(dir, src) {
  fs.mkdirSync(dir, { recursive: true }); fs.writeFileSync(dir + '/onsa.toml', TOML); fs.writeFileSync(dir + '/m.onsa', src);
  try { execFileSync(ONSA, ['build', '--target', 'web', dir]); } catch (e) { throw Error(dir + '\n' + e.stdout + e.stderr); }
  return dir;
}
class Flow {
  constructor(dir, name = 'f') {
    const mod = new WebAssembly.Module(fs.readFileSync(`${dir}/target/web/h_hot.wasm`));
    this.meta = JSON.parse(new TextDecoder().decode(WebAssembly.Module.customSections(mod, 'onsa')[0])).flows.find(f => f.name === 'h_' + name);
    this.api = new WebAssembly.Instance(mod).exports;
    const m = this.api.memory; this.s = m.buffer.byteLength; m.grow(4);
    this.p = this.s + ((this.meta.size + 15) & ~15); this.i = this.p + 256; this.o = this.i + 4 * B; this.t = 0;
    this.api[this.meta.name + '_init'](this.s, 0, SR);
    const v = new DataView(m.buffer);
    for (const f of this.meta.params?.fields ?? []) if (f.ty === 'F32') v.setFloat32(this.p + f.offset, f.param.default, true);
    this.first = true;
  }
  run(n, input) {
    const out = [];
    for (let k = 0; k < n; k += B) {
      const mem = new Float32Array(this.api.memory.buffer);
      for (let j = 0; j < B; j++) mem[this.i / 4 + j] = input(this.t + j);
      const a = { s: this.s, params: this.p, input: this.i, output: this.o, frames: B };
      const r = this.api[this.meta.name + '_process'](...this.meta.process.map(x => a[x]));
      if (r) throw Error('process ' + r);
      out.push(...new Float32Array(this.api.memory.buffer).subarray(this.o / 4, this.o / 4 + B)); this.t += B;
    }
    return out;
  }
}
export function swap(old, neu, map, guard = true) {
  const a = new DataView(old.api.memory.buffer), b = new Uint8Array(neu.api.memory.buffer); const refused = [];
  for (const c of map.copies) {
    if (guard && c.below !== null && a.getUint32(old.s + c.from, true) >= c.below) { refused.push(c.name); continue; }
    b.set(new Uint8Array(old.api.memory.buffer, old.s + c.from, c.size), neu.s + c.to);
  }
  neu.t = old.t; return refused;
}
export { pack, Flow, MAP, SR, B, N, cases };
const HEAD = `use std.dsp.smooth
use std.math.{exp, cos}

flow res(x: F32 at sample, fc: F32 at param, bw: F32 at param) -> F32 at sample {
  let r = exp(-(F32.PI * bw) / sample_rate())
  let w = (2.0 * F32.PI * fc) / sample_rate()
  let b1 = 2.0 * r * cos(w)
  let b2 = r * r
  let y1 = prev~(^y)
  let y2 = prev~(y1)
  let y = ((1.0 - r) * x) + (b1 * y1) - (b2 * y2)
  y
}

flow lp~~(x: F32 at sample, g: F32 at param) -> F32 at sample {
  let y = (g * x) + ((1.0 - g) * prev~(^y))
  y
}
`.replace('lp~~', 'lp');
const F = (body, head = HEAD) => `${head}
@export
pub flow f(x: F32 at sample, @param(min: 20.0, max: 4000.0, default: 500.0) fc: F32 at param) -> F32 at sample {
${body.trim().split('\n').map(l => '  ' + l.trim()).join('\n')}
}
`;
const base = F(`let a = res~(x, fc, 80.0)
let g = lp~(x, 0.3)
let e = delay~(a, 1000)
let b = lp~(a, 0.1) + lp~(e, 0.2)
let v = par~ i in 0..<4 { lp~(b, 0.1 * (F32.from(i) + 1.0)) }
b + g + v[0] + v[1] + v[2] + v[3]`);
const cases = {
  '変更なし': [base, base, 'same'],
  'コメントと空白だけ': [base, base.replace('let e =', '// ここから遅延\n  let e  ='), 'same'],
  'let の順を入れ替え（値は同じ）': [base, base.replace('let a = res~(x, fc, 80.0)\n  let g = lp~(x, 0.3)', 'let g = lp~(x, 0.3)\n  let a = res~(x, fc, 80.0)'), 'same'],
  '0 を掛けた新しい部品を間に足す': [base, base.replace('let b =', 'let z = lp~(x, 0.5)\n  let b =').replace('b + g', '(0.0 * z) + b + g'), 'same'],
  '同じ let の前に同じ種類の部品を足す（0 倍）': [base, base.replace('let b = lp~(a, 0.1)', 'let b = (0.0 * lp~(x, 0.7)) + lp~(a, 0.1)'), 'same'],
  '同じ let の中の二つを入れ替え': [base, base.replace('lp~(a, 0.1) + lp~(e, 0.2)', 'lp~(e, 0.2) + lp~(a, 0.1)'), 'same'],
  '上流の定数を変える': [base, base.replace('fc, 80.0', 'fc, 90.0'), 'near'],
  'let の名前を変える': [base, base.replace(/\be\b(?= =|, 0\.2)/g, 'tail'), 'fresh'],
  '遅延の長さを変える': [base, base.replace('1000', '1200'), 'fresh'],
  '別の呼び出しで包む': [base, base.replace('lp~(a, 0.1) +', 'lp~(lp~(a, 0.1), 0.9) +'), 'fresh'],
  'par~ の数を変える': [base, base.replace('0..<4', '0..<8'), 'fresh'],
};
if (process.argv[1].endsWith('hot/run.mjs')) {
  const saw = (t) => 0.3 * (((t * 110 / SR) % 1) * 2 - 1);
  for (const [name, [o, n, want]] of Object.entries(cases)) {
    try {
      const od = pack('c/old', o), nd = pack('c/new', n);
      const map = JSON.parse(execFileSync(MAP, [od, nd, 'web', 'm.f'], { stdio: ['ignore', 'pipe', 'ignore'] }));
      const plain = new Flow(od), whole = plain.run(2 * N, saw);
      const a = new Flow(od); const head = a.run(N, saw);
      const cold = new Flow(nd); cold.t = N; const c = cold.run(N, saw);
      const b = new Flow(nd); swap(a, b, map); const t = b.run(N, saw);
      const diff = (p, q) => Math.max(...p.map((x, i) => Math.abs(x - q[i])));
      const ref = whole.slice(N), bytes = map.copies.reduce((s, c) => s + c.size, 0);
      const jump = (x) => Math.abs(x[0] - head[N - 1]);
      console.log([name, want, `写した ${bytes}/${b.meta.size} B`, `初めから: ${map.fresh.join(' ') || 'なし'}`, `途切れない版との差 引き継ぎ ${diff(t, ref).toExponential(2)} / 全て初期化 ${diff(c, ref).toExponential(2)}`, `境目の段差 ${jump(t).toFixed(4)} / ${jump(c).toFixed(4)} (ふつうの最大 ${Math.max(...whole.slice(1).map((x, i) => Math.abs(x - whole[i]))).toFixed(4)})`].join(' | '));
    } catch (e) { console.log(name, 'ERR', String(e.message).slice(0, 600)); }
  }
}
