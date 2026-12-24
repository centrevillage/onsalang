// M7-09 U4: the check page (`page/`, beside this file) in a real Chrome, over the CDP pipe.
//   node chrome.mjs <onsa_web.wasm>
// What is played is compared bit for bit with the `.wasm` that `audition` gives in Node (§14.2).
// Exit code 0: all hold; 1: the first difference, no Chrome, an exception or 45 s; 2: the arguments.
import { spawn } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { createServer } from 'node:http';
import { tmpdir } from 'node:os';
import { delimiter, join } from 'node:path';
import { setTimeout as sleep } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { Compiler } from '../../../onsa_web/onsa_web.js';

// Chrome: `CHROME`, else that of macOS, else `google-chrome` or `chromium` on `PATH`.
const MAC = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';
const onPath = (name) => (process.env.PATH ?? '').split(delimiter).filter(Boolean).map((dir) => join(dir, name));
const CHROME = process.env.CHROME || ([MAC, ...['google-chrome', 'chromium'].flatMap(onPath)].find(existsSync) ?? MAC);
const [LIMIT_MS, WAIT_MS, QUANTUM] = [45000, 15000, 128];
const MARGIN = 16 * QUANTUM; // frames to hear on each side of a change
const [KNOB, TURNED] = [0.75, 0.25];

// The sample of the page, and the edits.
const SOURCE = `use std.math.sin

@export
pub flow tone(
    @param(min: 0.0, max: 1.0, default: 0.5)
    g: F32 at param,
) -> F32 at sample {
    let y = prev~(^y) + 1.0
    sin(y * 0.03) * g
}
`;
// No name `h` (E0302, §15.1), at line 9 column 25 and at line 8 column 25.
const BAD_OUTPUT = SOURCE.replace('* g\n', '* g + h\n');
const BAD_STATE = SOURCE.replace('(^y) + 1.0', '(^y) + h');
// A state before `y` that nothing reads: the layout changes, the sound does not.
const MOVED = SOURCE.replace('    let y', '    let _ = prev~(^y)\n    let y');
const MOVED_AGAIN = MOVED.replace('    let y', '    let _ = prev~(^y)\n    let y');
const tree = (main) => ({ 'onsa.toml': '[package]\nname = "page"\nedition = "2026"\n', 'main.onsa': main });

const [wasm] = process.argv.slice(2);
if (!wasm) {
  console.error('usage: node chrome.mjs <onsa_web.wasm>');
  process.exit(2);
}
const beside = (p) => fileURLToPath(new URL(p, import.meta.url));
const JS = 'text/javascript; charset=utf-8';
const routes = new Map([
  ['/', [beside('page/page.html'), 'text/html; charset=utf-8']],
  ['/worker.js', [beside('page/worker.js'), JS]],
  ['/processor.js', [beside('page/processor.js'), JS]],
  ['/onsa_web.js', [beside('../../../onsa_web/onsa_web.js'), JS]],
  ['/onsa_state.js', [beside('../../../onsa_web/onsa_state.js'), JS]],
  ['/compiler.wasm', [wasm, 'application/wasm']],
]);

// The observer: every render quantum of what reaches it, as bits.
const OBSERVER = `registerProcessor('observe', class extends AudioWorkletProcessor {
  process(inputs) {
    const bits = new Uint32Array(${QUANTUM});
    if (inputs[0][0]) bits.set(new Uint32Array(inputs[0][0].slice().buffer));
    this.port.postMessage({ frame: currentFrame, bits }, [bits.buffer]);
    return true;
  }
});`;
const INSTALL = `(async () => {
  const { context, output } = window.page;
  const module = new Blob([${JSON.stringify(OBSERVER)}], { type: 'text/javascript' });
  await context.audioWorklet.addModule(URL.createObjectURL(module));
  const node = new AudioWorkletNode(context, 'observe', { channelCount: 1, channelCountMode: 'explicit' });
  const rec = window.observed = { first: null, n: 0, broken: null, data: new Uint32Array(context.sampleRate * 60) };
  node.port.onmessage = ({ data: { frame, bits } }) => {
    rec.first ??= frame;
    if (frame !== rec.first + rec.n) rec.broken ??= { expected: rec.first + rec.n, got: frame };
    rec.data.set(bits, rec.n);
    rec.n += bits.length;
  };
  const silent = new GainNode(context, { gain: 0 });
  output.connect(node).connect(silent).connect(context.destination);
  return context.sampleRate;
})()`;

class Difference extends Error {}
let checks = 0;
function check(ok, what) {
  checks++;
  if (!ok) throw new Difference(what);
}

const started = performance.now();
// `CHROME` may be a name on `PATH`: `spawn` reports it.
const needed = [...(process.env.CHROME ? [] : [CHROME]), ...[...routes.values()].map(([path]) => path)];
const missing = needed.find((path) => !existsSync(path));
if (missing) {
  console.error('chrome: FAIL: no file ' + missing);
  process.exit(1);
}
const server = createServer((request, response) => {
  const route = routes.get(new URL(request.url, 'http://127.0.0.1').pathname);
  if (!route) return response.writeHead(404).end();
  response.writeHead(200, { 'content-type': route[1], 'cache-control': 'no-store' }).end(readFileSync(route[0]));
});
await new Promise((done) => server.listen(0, '127.0.0.1', done));
const profile = mkdtempSync(join(tmpdir(), 'onsa-chrome-'));
const child = spawn(CHROME, [
  '--headless=new', '--mute-audio', '--user-data-dir=' + profile, '--no-first-run', '--no-default-browser-check',
  '--disable-background-networking', '--disable-sync', '--disable-component-update', '--use-mock-keychain',
  '--remote-debugging-pipe', 'about:blank',
], { stdio: ['ignore', 'ignore', 'ignore', 'pipe', 'pipe'] });
// Killing Chrome ends every wait, so the clean-up at the bottom runs.
const stop = () => child.kill('SIGKILL');
process.on('exit', stop).on('SIGINT', stop).on('SIGTERM', stop).on('SIGHUP', stop);

const pending = new Map();
const exceptions = [];
let [id, session, buffered, ended] = [0, undefined, '', false];
const gone = new Promise((done) => {
  const end = (why) => {
    ended = true;
    for (const [, reject] of pending.values()) reject(new Difference('Chrome ended: ' + (why?.message ?? why ?? 'killed')));
    done();
  };
  child.once('exit', end).once('error', end);
});
child.stdio[3].on('error', () => {});
// `sessionId`: that of the page once attached; `null` for the browser itself.
function send(method, params = {}, sessionId = session) {
  return new Promise((resolve, reject) => {
    if (ended) return reject(new Difference('Chrome ended'));
    pending.set(++id, [resolve, reject]);
    child.stdio[3].write(JSON.stringify({ id, method, params, sessionId: sessionId ?? undefined }) + '\0');
  });
}
child.stdio[4].setEncoding('utf8');
child.stdio[4].on('data', (chunk) => {
  const parts = (buffered + chunk).split('\0');
  buffered = parts.pop();
  for (const { id, error, result, method, params, sessionId } of parts.map((part) => JSON.parse(part))) {
    if (id !== undefined) {
      const [resolve, reject] = pending.get(id) ?? [];
      pending.delete(id);
      if (error) reject?.(new Error(error.message));
      else resolve?.(result);
    } else if (method === 'Target.attachedToTarget' && sessionId) {
      // The workers of the page: their exceptions are ours.
      send('Runtime.enable', {}, params.sessionId).catch(() => {});
    } else if (method === 'Runtime.exceptionThrown') {
      const d = params.exceptionDetails;
      exceptions.push(d.exception?.description ?? d.text);
    }
  }
});

async function evaluate(expression) {
  const r = await send('Runtime.evaluate', { expression, returnByValue: true, awaitPromise: true });
  if (r.exceptionDetails) throw new Difference(r.exceptionDetails.exception?.description ?? r.exceptionDetails.text);
  return r.result.value;
}
// Waits for a condition of the page, never for a time.
async function until(condition, what) {
  const deadline = performance.now() + WAIT_MS;
  while (!(await evaluate(condition))) {
    if (exceptions.length) throw new Difference('an exception while waiting for ' + what);
    if (performance.now() > deadline) {
      const state = await evaluate(`JSON.stringify([{ ...document.body.dataset },
        [...document.querySelectorAll('#diagnostics li')].map((li) => li.textContent),
        document.querySelector('#error')?.textContent])`);
      throw new Difference(`waited ${WAIT_MS / 1000} s for ${what}; dataset, diagnostics, #error: ${state}`);
    }
    await sleep(25);
  }
}
async function click(selector) {
  const at = await evaluate(`(() => { const e = document.querySelector('${selector}');
    e.scrollIntoView({ block: 'center' });
    const r = e.getBoundingClientRect(); return { x: r.x + r.width / 2, y: r.y + r.height / 2 }; })()`);
  for (const type of ['mousePressed', 'mouseReleased']) {
    await send('Input.dispatchMouseEvent', { type, ...at, button: 'left', clickCount: 1 });
  }
}

let edits = 0;
// One edit of the source, then the answer for it with these diagnostics (and no `#error`).
async function edit(text, what, expected) {
  await evaluate(`(() => { const s = document.querySelector('#source'); s.value = ${JSON.stringify(text)};
    s.dispatchEvent(new Event('input', { bubbles: true })); })()`);
  edits++;
  await until(`document.body.dataset.checked === '${edits}'`, `data-checked "${edits}" (${what})`);
  await answered(what, expected);
}
async function answered(what, expected) {
  const [items, error] = await evaluate(`[[...document.querySelectorAll('#diagnostics li')].map((li) => li.textContent),
    document.querySelector('#error').textContent]`);
  const at = (item, [line, col, code]) => new RegExp(`^main\\.onsa:${line}:${col}: ${code}(?!\\d)`).test(item);
  const ok = items.length === expected.length && expected.every((e, i) => at(items[i], e));
  check(ok, `${what}: diagnostics ${JSON.stringify(items)}, not ${JSON.stringify(expected)}`);
  check(error === '', `${what}: #error ${JSON.stringify(error)}`);
}

// The frames of the context: what the page has played, and what the observer has.
const now = () => evaluate('Math.round(window.page.context.currentTime * window.page.context.sampleRate)');
const heard = (frame) => until(`observed.first + observed.n >= ${frame}`, 'samples up to frame ' + frame);
const got = [];
// `start`: the index in `got` of the first frame of the flow. `first`: the frame of the context of `got[0]`.
let [start, first, reference, quieter] = [null, 0, null, null];
// The frame of the flow where the knob was turned, and the first one heard with the new value.
let [turned, cut] = [null, Infinity];
async function sound(what) {
  const r = await evaluate(`({ first: observed.first, broken: observed.broken,
    bits: Array.from(observed.data.subarray(${got.length}, observed.n)) })`);
  first = r.first;
  for (const bits of r.bits) got.push(bits);
  check(r.broken === null, `${what}: the record has a gap or an overlap ${JSON.stringify(r.broken)}`);
  if (start === null) {
    const head = reference(1)[0];
    const loud = got.findIndex((bits) => (bits << 1) !== 0);
    start = got.indexOf(head);
    check(start >= 0, `${what}: no frame is the first sample ${show(head)}; the first one not silent: ` +
      (loud < 0 ? 'none' : `${show(got[loud])} at frame ${first + loud} of the context`));
    check(loud === start, `${what}: ${show(got[loud])} before the flow starts, at frame ${first + loud}`);
  }
  const [loud, quiet] = [reference(got.length - start), quieter(got.length - start)];
  if (turned !== null && cut === Infinity) {
    cut = loud.findIndex((bits, k) => bits !== got[start + k]);
    check(cut >= turned, `${what}: with the knob turned at frame ${turned}, g = ${KNOB} is left at frame ${cut}`);
  }
  const expected = loud.map((bits, k) => (k < cut ? bits : quiet[k]));
  const i = expected.findIndex((bits, k) => bits !== got[start + k]);
  const [a, b] = [show(got[start + i]), show(expected[i])];
  check(expected.length > 0 && i < 0, `${what}: frame ${i} of the flow is ${a}, not ${b}`);
}
const show = (bits) => `${new Float32Array(Uint32Array.of(bits).buffer)[0]} (0x${bits?.toString(16).padStart(8, '0')})`;

// `page.wave` against `y = prev~(^y) + 1.0`: frame n holds n + 1.
let points = 0;
async function wave(what, frame) {
  await until(`window.page.wave?.at(-1)?.[0] >= ${frame}`, `page.wave up to frame ${frame} (${what})`);
  const w = await evaluate('window.page.wave.map(([frame, value]) => [frame, value])');
  const next = (k) => k === 0 || w[k][0] === w[k - 1][0] + 1;
  const i = w.findIndex(([f, v], k) => !Number.isInteger(f) || f < 0 || v !== f + 1 || !next(k));
  check(i < 0, `${what}: page.wave[${i}] is ${JSON.stringify(w[i])} after ${JSON.stringify(w[i - 1])}, not [n, n + 1]`);
  check(w.length <= 2048, `${what}: page.wave has ${w.length} entries`);
  points += w.length;
}

// The `.wasm` of the sample as `audition` gives it, played as §14.2 and §14.4 say: for a value of
// the knob g, the first n samples from `_init`.
async function references(rate) {
  const compiler = new Compiler(new WebAssembly.Module(readFileSync(wasm)));
  const answer = await compiler.request({ cmd: 'audition', files: tree(SOURCE), flow: 'tone' });
  const moved = await compiler.request({ cmd: 'audition', files: tree(MOVED), flow: 'tone' });
  check(answer.exit === 0 && moved.exit === 0, 'audition in Node: exit ' + answer.exit + ', ' + moved.exit);
  const again = await compiler.request({ cmd: 'audition', files: tree(MOVED_AGAIN), flow: 'tone' });
  check(again.exit === 0 && answer.plan.id !== moved.plan.id && moved.plan.id !== again.plan.id,
    'the edits that move the state do not change the plan');
  const module = new WebAssembly.Module(Object.values(answer.files)[0]);
  const [section] = WebAssembly.Module.customSections(module, 'onsa');
  const [flow] = JSON.parse(new TextDecoder().decode(section)).flows;
  return (g) => {
    const w = new WebAssembly.Instance(module).exports;
    const state = w.memory.grow(2 + Math.ceil(flow.size / 65536)) * 65536;
    const params = state + Math.ceil(flow.size / 64) * 64;
    const output = params + 32768;
    check(w[flow.name + '_init'](state, 0, rate) === 0, '_init in Node');
    w[flow.name + '_params_default'](params);
    const knob = flow.params.fields.find((f) => f.name === 'g') ?? flow.params.fields[0];
    new DataView(w.memory.buffer).setFloat32(params + knob.offset, g, true);
    const samples = [];
    return (n) => {
      while (samples.length < n) {
        const status = w[flow.name + '_process'](state, samples.length ? 0 : params, output, QUANTUM);
        if (status !== 0) throw new Difference('_process in Node');
        for (const bits of new Uint32Array(w.memory.buffer, output, QUANTUM)) samples.push(bits);
      }
      return samples.slice(0, n);
    };
  };
}
async function turn(value) {
  const taken = await evaluate(`(() => { const k = document.querySelector('[data-id="g"]'); k.value = '${value}';
    for (const t of ['input', 'change']) k.dispatchEvent(new Event(t, { bubbles: true })); return +k.value; })()`);
  check(taken === value, 'the knob g takes ' + taken);
}
// A fix that only moves the state while playing: one more swap, the same sound.
async function swap(text, count, what) {
  const before = await now();
  await edit(text, what, []);
  await until(`document.body.dataset.swaps === '${count}'`, `data-swaps "${count}"`);
  const after = await now();
  check(await evaluate('document.body.dataset.moved') === 'true', what + ': data-moved is not "true"');
  await heard(after + MARGIN);
  await sound(what);
  const origin = first + start;
  check(before - origin >= MARGIN && first + got.length - after >= MARGIN, what + ': too few samples around the swap');
  return after - origin;
}

async function run() {
  const { targetId } = await send('Target.createTarget', { url: 'about:blank' }, null);
  ({ sessionId: session } = await send('Target.attachToTarget', { targetId, flatten: true }, null));
  await send('Runtime.enable');
  await send('Target.setAutoAttach', { autoAttach: true, waitForDebuggerOnStart: false, flatten: true });
  await send('Page.enable');
  await send('Page.navigate', { url: `http://127.0.0.1:${server.address().port}/` });

  // 1. Opened.
  await until(`document.body?.dataset.checked === '0' && !!document.querySelector('[data-id="g"]')`,
    'data-checked "0" and the knob g');
  await answered('the sample', []);
  const [text, knob] = await evaluate(`(() => { const k = document.querySelector('[data-id="g"]');
    return [document.querySelector('#source').value, [k.type, +k.min, +k.max, +k.value]]; })()`);
  check(text.trimEnd() === SOURCE.trimEnd(), '#source is not the sample: ' + JSON.stringify(text));
  check(String(knob) === 'range,0,1,0.5', 'the knob g is (type, min, max, value) ' + knob);
  const rate = await evaluate(INSTALL);
  const played = await references(rate);
  [reference, quieter] = [played(KNOB), played(TURNED)];

  // 2. An error and its fix.
  await edit(BAD_OUTPUT, 'an error', [[9, 25, 'E0302']]);
  await edit(SOURCE, 'the fix', []);

  // 3. The knob and play.
  await turn(KNOB);
  await click('#play');
  await until(`document.body.dataset.swaps === '0'`, 'data-swaps "0"');
  await until(`window.page.wave?.length > 0`, 'the first entries of page.wave');
  await heard(await now() + MARGIN);
  await sound('playing');

  // 4. An error while playing: the sound goes on.
  await edit(BAD_STATE, 'an error while playing', [[8, 25, 'E0302']]);
  await heard(await now() + MARGIN);
  await sound('after the error');
  check(await evaluate('document.body.dataset.swaps') === '0', 'data-swaps changes on an error');
  await wave('before the swap', MARGIN);
  // The knob still turns the version that plays.
  turned = await now() - (first + start);
  await turn(TURNED);
  await heard(await now() + MARGIN);
  await sound('after the knob');

  // 5. The fix that moves the state: one swap, the same sound.
  const swapped = await swap(MOVED, 1, 'across the swap');

  // 6. The wave after the swap (the one before it was taken in 4).
  await wave('after the swap', swapped + MARGIN);

  // Once more (contract 16).
  await swap(MOVED_AGAIN, 2, 'across the second swap');
  check(await evaluate('document.body.dataset.swaps') === '2', 'more than two swaps');
  check(exceptions.length === 0, 'an exception');
}

function fail(what) {
  console.error('chrome: FAIL: ' + what);
  for (const e of exceptions) console.error('  exception: ' + e);
  process.exitCode = 1;
}
let late = false;
const limit = setTimeout(() => {
  late = true;
  stop();
}, LIMIT_MS);
try {
  await run();
  console.log(`chrome: ${checks} checks, ${got.length - start} samples bit for bit, ${points} wave points, ` +
    `${((performance.now() - started) / 1000).toFixed(1)} s`);
} catch (error) {
  const what = error instanceof Difference ? error.message : error.stack;
  fail(late ? `${LIMIT_MS / 1000} s have passed (${what})` : what);
} finally {
  send('Browser.close', {}, null).catch(() => {});
  const kill = setTimeout(() => child.kill('SIGKILL'), 3000);
  await gone;
  clearTimeout(kill);
  clearTimeout(limit);
  server.closeAllConnections();
  server.close();
  rmSync(profile, { recursive: true, force: true, maxRetries: 5 });
}
