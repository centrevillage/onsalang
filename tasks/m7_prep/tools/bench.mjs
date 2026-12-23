import fs from 'node:fs'; import path from 'node:path'; import { load } from './host.mjs'; import { WEB } from './env.mjs';
const wasm = WEB, dirs = process.argv.slice(2); const R = +(process.env.R || 12);
const med = (a) => a.sort((x, y) => x - y)[a.length >> 1];
const fresh = []; for (let i = 0; i < 3; i++) { const c = await load(wasm); const t = performance.now(); c.request({ cmd: 'check', files: [['a.onsa', 'fn f() -> F32 { 1.0 }\n']] }); fresh.push([c.times.compile + c.times.instantiate, performance.now() - t]); }
console.log(path.basename(wasm), 'compile+instantiate', med(fresh.map(x => x[0])).toFixed(1), 'first check of one line', med(fresh.map(x => x[1])).toFixed(1));
const c = await load(wasm);
console.log(' std', JSON.stringify(c.request({ cmd: 'std' })));
for (const d of dirs) {
  const files = fs.readdirSync(d).filter(f => f.endsWith('.onsa')).sort().map(f => [f, fs.readFileSync(d + '/' + f, 'utf8')]);
  const manifest = fs.readFileSync(d + '/onsa.toml', 'utf8'); const row = [];
  for (const cmd of ['analyze', 'check', 'build']) {
    const ts = []; let r;
    for (let i = 0; i < R; i++) {
      const fs2 = files.map(([n, t], j) => [n, j ? t : t.replace('80.0)', `${80 + i}.0)`)]);
      const t = performance.now(); r = c.request({ cmd, manifest, files: fs2 }); ts.push(performance.now() - t);
    }
    if (r.error || r.diagnostics?.length) console.log(JSON.stringify(r).slice(0, 300));
    row.push(`${cmd} ${med(ts.slice(2)).toFixed(1)} (first ${ts[0].toFixed(0)})`);
  }
  console.log(' ', path.basename(d), row.join(' | '), 'memory', (c.e.memory.buffer.byteLength / 2 ** 20).toFixed(0) + ' MB');
}
const p = c.request; try { console.log(' panic', p({ cmd: 'panic' })); } catch (e) { console.log(' panic ->', String(e)); try { console.log(' after', JSON.stringify(p({ cmd: 'check', files: [['a.onsa', 'fn f() -> F32 { 1.0 }\n']] }))); } catch (e) { console.log(' after ->', String(e)); } }
