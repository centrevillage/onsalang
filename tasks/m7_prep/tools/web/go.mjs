// Real Chrome: the times of the compiler in a worker, then a change of a flow while an AudioWorklet plays it.
import http from 'node:http'; import fs from 'node:fs'; import { execFileSync } from 'node:child_process'; import { createRequire } from 'node:module';
import { ONSA, OUT, REPO, HERE, WEB, bin } from '../env.mjs';
// CHROME: the browser. PUPPETEER: a directory where puppeteer-core is installed.
const puppeteer = createRequire(process.env.PUPPETEER + '/')('puppeteer-core'), exe = process.env.CHROME, dir = HERE + '/tools/web/';
const srv = http.createServer((q, r) => { const n = q.url.slice(1) || 'page.html', f = n === 'compiler.wasm' ? WEB : dir + n; if (!fs.existsSync(f)) { r.statusCode = 404; return r.end(); } r.setHeader('Content-Type', { wasm: 'application/wasm', js: 'text/javascript', html: 'text/html' }[f.split('.').pop()]); fs.createReadStream(f).pipe(r); });
await new Promise(r => srv.listen(0, r));
const b = await puppeteer.launch({ executablePath: exe, headless: true, args: ['--no-sandbox', '--autoplay-policy=no-user-gesture-required', '--disable-audio-output'] });
const page = await b.newPage(); page.on('pageerror', e => console.log('page', String(e))); await page.goto(`http://localhost:${srv.address().port}/`);
const pack = (d, sub = {}) => ({ manifest: fs.readFileSync(d + '/onsa.toml', 'utf8'), files: fs.readdirSync(d).filter(f => f.endsWith('.onsa')).sort().map(f => [f, sub[f] ?? fs.readFileSync(d + '/' + f, 'utf8')]) });
const deep = Object.fromEntries(['boundary_blocks', 'boundary_expr', 'boundary_units'].map(f => [f, fs.readFileSync(`${REPO}/tests/spec/nesting/${f}.onsa`, 'utf8')]));
const big = Object.fromEntries([300, 1000, 5000].map(k => ['p' + k, pack(OUT + '/p' + k)]));
console.log(await page.evaluate((p, d) => bench(p, d), big, deep));
// Hot reload with sound running.
const old = OUT + '/voice', next = OUT + '/voice2'; fs.mkdirSync(old, { recursive: true });
fs.writeFileSync(old + '/onsa.toml', '[package]\nname = "voice"\nedition = "2026"\n\n[export]\nprefix = "vh_"\n\n[targets.web]\nkind = "wasm-worklet"\n');
fs.copyFileSync(REPO + '/examples/voice_host/dsp.onsa', old + '/dsp.onsa'); execFileSync(ONSA, ['build', '--target', 'web', old]);
const src = fs.readFileSync(old + '/dsp.onsa', 'utf8'), neu = src.replace('  (f1 + f2) * smooth~(gain, 0.01)', '  let z = resonator~(src, vowel_f1, 200.0)\n  let sum = f1 + f2 + (0.0 * z)\n  sum * smooth~(gain, 0.01)');
fs.mkdirSync(next, { recursive: true }); fs.copyFileSync(old + '/onsa.toml', next + '/onsa.toml'); fs.writeFileSync(next + '/dsp.onsa', neu);
const map = JSON.parse(execFileSync(bin('statemap'), [old, next, 'web', 'dsp.voice'], { stdio: ['ignore', 'pipe', 'ignore'] }));
const h = await page.evaluate((a, b, m) => hot(a, b, m), pack(old), pack(next), map);
const bytes = fs.readFileSync(old + '/target/web/vh_voice.wasm'), mod = new WebAssembly.Module(bytes), meta = JSON.parse(new TextDecoder().decode(WebAssembly.Module.customSections(mod, 'onsa')[0])).flows[0];
const api = new WebAssembly.Instance(mod).exports, s = api.memory.buffer.byteLength; api.memory.grow(2); const p = (s + meta.size + 63) & ~63, o = p + 1024; api.vh_voice_init(s, 0, 48000); const v = new DataView(api.memory.buffer); for (const f of meta.params.fields) v.setFloat32(p + f.offset, f.param.default, true);
let diff = 0, at = -1; for (let k = 0; k < h.blocks; k++) { api.vh_voice_process(s, p, o, 128); const x = new Float32Array(api.memory.buffer, o, 128); for (let i = 0; i < 128; i++) if (x[i] !== h.rec[k * 128 + i]) { diff++; if (at < 0) at = k * 128 + i; } }
console.log({ context: h.state, 'build and compile ms': h.build.toFixed(1), swap: h.swap, blocks: h.blocks, 'samples unlike the uninterrupted old flow': diff, at, fresh: map.fresh });
await b.close(); srv.close();
