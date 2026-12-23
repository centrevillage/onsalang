import { execFileSync } from 'node:child_process'; import { pack, Flow, swap, MAP, N } from './run.mjs';
const FORM = process.argv[2] === 'b' ? (n) => `(n + 1) % ${n}` : (n) => `if n < ${n - 1} { n + 1 } else { 0 }`;
const src = (n) => `const TAB: [F32; ${n}] = [${Array.from({ length: n }, (_, i) => ((i + 1) / n).toFixed(4)).join(', ')}]

@export
pub flow f(x: F32 at sample) -> F32 at sample {
  let n = prev~(^m)
  let m = ${FORM(n)}
  x + TAB[n]
}
`.replace('prev~(^m)', 'prev~(^m, 0u)'.replace('0u', '0'));
const u = (s) => s.replace('let m =', 'let m: U32 =');
const od = pack('c/old', u(src(64))), nd = pack('c/new', u(src(8)));
const map = JSON.parse(execFileSync(MAP, [od, nd, 'web', 'm.f'], { stdio: ['ignore', 'pipe', 'inherit'] }));
console.log(JSON.stringify(map));
for (const guard of [false, true]) {
  const a = new Flow(od); a.run(N + 64 - 64 + 64 * 0, () => 0); a.run(64 * 1, () => 0);
  // stop in the middle of the table
  const v = new DataView(a.api.memory.buffer); v.setUint32(a.s + map.copies[0].from, 40, true);
  const b = new Flow(nd); const refused = swap(a, b, map, guard);
  try { console.log('guard', guard, 'refused', refused, b.run(64, () => 0).slice(0, 12)); } catch (e) { console.log('guard', guard, String(e)); }
}
