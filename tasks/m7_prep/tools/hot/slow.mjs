import { execFileSync } from 'node:child_process'; import { pack, Flow, swap, MAP, SR } from './run.mjs';
const src = (body) => `flow lp(x: F32 at sample, c: F32 at param) -> F32 at sample {
  let y = (c * x) + ((1.0 - c) * prev~(^y))
  y
}

@export
pub flow f(x: F32 at sample, @param(min: 0.0, max: 1.0, default: 0.5) p: F32 at param) -> F32 at sample {
${body}
}
`;
const base = `  let e = lp~(p, 0.2).down~(256) at sample
  let g = lp~(e, 0.01)
  let h = lp~(x, 0.3).when~(g > 0.02)
  (x * e) + g + h`;
const cases = { '同じ意味の挿入（先頭に部品、0 倍）': [base, base.replace('  let e =', '  let z = lp~(x, 0.5)\n  let e =').replace('(x * e)', '(0.0 * z) + (x * e)')], '遅い部品を新しく足す': [base, base.replace('  let g =', '  let q = lp~(p, 0.9).down~(256) at sample\n  let g =').replace('(x * e)', 'q + (x * e)')] };
const saw = (t) => 0.3 * (((t * 110 / SR) % 1) * 2 - 1);
for (const [k, [o, n]] of Object.entries(cases)) {
  const od = pack('c/old', src(o)), nd = pack('c/new', src(n)); const map = JSON.parse(execFileSync(MAP, [od, nd, 'web', 'm.f'], { stdio: ['ignore', 'pipe', 'ignore'] }));
  const N = 6016; const whole = new Flow(od).run(2 * N, saw); const a = new Flow(od); a.run(N, saw); const b = new Flow(nd); swap(a, b, map); const t = b.run(N, saw);
  const cold = new Flow(nd); cold.t = 0; const always = cold.run(2 * N, saw).slice(N); const d = (p) => { const i = t.findIndex((x, i) => x !== p[N === p.length ? i : i + N]); return i; };
  console.log(k, { phase: N % 256, copied: map.copies.length, fresh: map.fresh, waits: map.waits, slowest: map.slowest, 'first sample unlike the old flow': d(whole), 'unlike the new flow run from the start': t.findIndex((x, i) => x !== always[i]), 'max after 256': Math.max(...t.slice(256).map((x, i) => Math.abs(x - always[i + 256]))).toExponential(1), 'max before': Math.max(...t.slice(0, 256).map((x, i) => Math.abs(x - always[i]))).toFixed(3) });
}
console.log('--- with the tick moved to a whole slow tick when a part waits');
for (const [k, [o, n]] of Object.entries(cases)) {
  const od = pack('c/old', src(o)), nd = pack('c/new', src(n)); const map = JSON.parse(execFileSync(MAP, [od, nd, 'web', 'm.f'], { stdio: ['ignore', 'pipe', 'ignore'] }));
  const N = 6016; const a = new Flow(od); a.run(N, saw); const b = new Flow(nd); swap(a, b, map);
  const tick = map.copies.find(c => c.name === '_tick'); if (map.waits.length && tick) { const v = new DataView(b.api.memory.buffer); const t = v.getUint32(b.s + tick.to, true); v.setUint32(b.s + tick.to, Math.ceil(t / map.slowest) * map.slowest, true); }
  const t = b.run(N, saw); const always = new Flow(nd).run(2 * N, saw).slice(N);
  console.log(k, { waits: map.waits, 'unlike the new flow run from the start': t.findIndex((x, i) => x !== always[i]), 'max before': Math.max(...t.slice(0, 256).map((x, i) => Math.abs(x - always[i]))).toFixed(3), 'max after 256': Math.max(...t.slice(256).map((x, i) => Math.abs(x - always[i + 256]))).toExponential(1) });
}
