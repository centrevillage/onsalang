// Every .onsa of the tests as a package of one file: the diagnostics of the WASM build against the native ones.
import fs from 'node:fs'; import path from 'node:path'; import { spawnSync } from 'node:child_process'; import { load } from './host.mjs'; import { REPO, WEB, bin } from './env.mjs';
const files = []; const walk = d => { for (const e of fs.readdirSync(d, { withFileTypes: true })) { const p = d + '/' + e.name; if (e.isDirectory()) walk(p); else if (e.name.endsWith('.onsa')) files.push(p); } };
for (const d of ['tests/spec', 'tests/conformance', 'tests/pipeline', 'tests/precision', 'std', 'examples']) walk(REPO + '/' + d);
const reqs = files.flatMap(f => { let t; try { t = new TextDecoder('utf-8', { fatal: true }).decode(fs.readFileSync(f)); } catch { return []; } return [[f, JSON.stringify({ cmd: 'check', files: [[path.basename(f), t]] })]]; });
const t0 = performance.now();
const n = spawnSync(bin('lines'), { input: reqs.map(r => r[1]).join('\n') + '\n', maxBuffer: 2 ** 30 }).stdout.toString().trimEnd().split('\n');
const t1 = performance.now(); let c = await load(WEB), same = 0, bad = [], trap = [], errs = 0;
for (const [i, [f, r]] of reqs.entries()) {
  try { const a = JSON.stringify(c.request(JSON.parse(r))); if (a === JSON.stringify(JSON.parse(n[i]))) same++; else bad.push(f); if (JSON.parse(a).diagnostics?.length) errs++; }
  catch (e) { trap.push([f, String(e).slice(0, 80), n[i].slice(0, 160)]); c = await load(WEB); }
}
console.log({ files: reqs.length, answers: n.length, same, withDiagnostics: errs, different: bad.length, trapped: trap.length, native_ms: Math.round(t1 - t0), wasm_ms: Math.round(performance.now() - t1) }); console.log(bad.slice(0, 5), trap.slice(0, 12));
