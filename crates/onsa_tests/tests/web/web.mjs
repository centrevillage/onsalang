// M7-01 U1b (S-1504): the requests through `onsa_web.js` and the built `.wasm`, in Node.
//   node web.mjs <onsa_web.wasm> [<onsa_web.js>]
// Runs the table of `web_cases.json` (as web.rs does), then what only the part has: the bytes of an
// answer stay, a fallen compiler is made anew, deep sources, and a flow built to be played.
// Exit code 0: all hold; 1: something differs; 2: the arguments.
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { isDeepStrictEqual } from 'node:util';
import { Worker } from 'node:worker_threads';
import { moveState } from '../../../onsa_web/onsa_state.js';

const beside = (p) => fileURLToPath(new URL(p, import.meta.url));
const [wasmPath, jsPath = beside('../../../onsa_web/onsa_web.js')] = process.argv.slice(2);
if (!wasmPath) {
  console.error('usage: node web.mjs <onsa_web.wasm> [<onsa_web.js>]');
  process.exit(2);
}
const js = pathToFileURL(resolve(jsPath)).href;
const { Compiler } = await import(js);
const bytes = readFileSync(wasmPath);
const module = new WebAssembly.Module(bytes);

// wasm-ld puts __stack_pointer first, a mutable i32 initialized with i32.const.
function stackPointer() {
  let pos = 8;
  function leb() {
    let value = 0, shift = 0;
    do {
      value |= (bytes[pos] & 127) << shift;
      shift += 7;
    } while (bytes[pos++] & 128);
    return value;
  }
  while (pos < bytes.length) {
    const section = bytes[pos++], size = leb();
    if (section === 6) {
      if (leb() && bytes[pos++] === 0x7f && bytes[pos++] === 1 && bytes[pos++] === 0x41) return leb();
      break;
    }
    pos += size;
  }
  throw new Error('missing __stack_pointer initializer');
}
const stack = stackPointer();
if (stack !== 16 << 20) throw new Error('expected a 16 MiB stack, got ' + stack);
const compiler = new Compiler(module);
const table = JSON.parse(readFileSync(beside('web_cases.json'), 'utf8'));

// `"@name"` stands for the tree of that name.
function expand(v) {
  if (typeof v?.files !== 'string' || !v.files.startsWith('@')) return v;
  const name = v.files.slice(1);
  if (!Object.hasOwn(table.trees, name)) throw new Error('no tree ' + name);
  return { ...v, files: table.trees[name] };
}
const ask = (request) => compiler.request(expand(request));

const wrong = [];
let checks = 0;
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
function expect(ok, what) {
  checks++;
  if (!ok) wrong.push(what);
}
// A step that throws is one failure; the others still run.
async function step(name, run) {
  try {
    await run((ok, what) => expect(ok, name + ': ' + what));
  } catch (e) {
    expect(false, name + ': threw ' + String(e).slice(0, 300));
  }
}
const places = (a) => (a.diagnostics ?? []).map((d) => [d.code, d.span.file, d.span.line, d.span.col]);
const show = (a) => JSON.stringify(a, (k, v) => (v instanceof Uint8Array ? `<${v.length} bytes>` : v)).slice(0, 400);

// ---- the table -------------------------------------------------------------------------------------

// S-1505: compare whole lists, but only the specified fields (wording can change).
function messages(w, g) {
  if (Array.isArray(w)) return Array.isArray(g) && w.length === g.length && w.every((v, i) => messages(v, g[i]));
  if (w && typeof w === 'object') return g && Object.keys(w).every(k => messages(w[k], g[k]));
  return w === g;
}

function differences(c, a, expect) {
  expect(a.exit === c.exit, 'exit ' + show(a));
  if (c.messages !== undefined) expect(messages(c.messages, a.messages), 'messages ' + show(a));
  if (c.diagnostics === undefined) expect(!('diagnostics' in a), 'diagnostics where none belong');
  else {
    const found = places(a);
    expect(Array.isArray(a.diagnostics) && found.length === c.diagnostics.length, 'diagnostics ' + show(a));
    c.diagnostics.forEach((w, i) =>
      expect(found[i] && w.every((x, k) => x === null || x === found[i][k]), 'diagnostic ' + i + ' ' + show(a)));
  }
  const said = (k) => typeof a[k] === 'string' && a[k] !== '';
  expect(c.error ? said('error') : !('error' in a), 'error ' + show(a));
  if (c.note !== undefined) expect(c.note ? said('note') : !('note' in a), 'note ' + show(a));
  if (c.version) expect(/^onsa (\d+\.\d+\.\d+)\nstd \1\n?$/.test(a.text), 'version ' + show(a));
  else if (c.text) {
    const t = a.text ?? '';
    if (c.text.equals !== undefined) expect(t === c.text.equals, 'text ' + show(a));
    if (c.text.starts !== undefined) expect(t.startsWith(c.text.starts), 'the start of text');
    for (const has of c.text.has ?? []) expect(t.includes(has), 'text has no ' + has);
  } else expect(!('text' in a), 'text where none belongs');
  if (c.interface) {
    const i = JSON.stringify(a.interface ?? null);
    expect(typeof a.interface === 'object' && a.interface !== null, 'interface');
    for (const has of c.interface.has) expect(i.includes(has), 'interface has no ' + has);
    for (const lacks of c.interface.lacks) expect(!i.includes(lacks), 'interface has ' + lacks);
  } else expect(!('interface' in a), 'interface where none belongs');
  const names = Object.keys(a.files ?? {}).sort();
  if (c.files) expect('files' in a && same(names, c.files), 'files ' + show(a));
  else if (c.wasm) expect(names.length === 1 && names[0].endsWith('.wasm'), 'one .wasm ' + show(a));
  else expect(!('files' in a), 'files where none belong');
  for (const n of names) expect(a.files[n] instanceof Uint8Array && a.files[n].length > 0, n + ' is not a Uint8Array');
}

// `raw` cases are text that is not a request object: `request` takes the object.
const rows = table.cases.filter((c) => c.raw === undefined);
for (const c of rows) {
  await step(c.name, async (expect) => differences(c, await ask(c.request), expect));
}

// ---- the part --------------------------------------------------------------------------------------

await step('definition in std and its text', async (expect) => {
  const files = { 'main.onsa': 'use std.math.sin\npub fn f(x: F32) -> F32 { sin(x) }\n' };
  const params = { textDocument: { uri: 'file:///main.onsa' }, position: { line: 0, character: 14 } };
  const definition = await ask({ cmd: 'lsp', files,
    message: { jsonrpc: '2.0', id: 1, method: 'textDocument/definition', params } });
  const uri = 'onsa:///std/math.onsa';
  const text = readFileSync(beside('../../../../std/math.onsa'), 'utf8');
  const lines = text.split('\n');
  const line = lines.findIndex(s => s.includes('fn sin['));
  const character = lines[line].indexOf('sin[');
  const range = { start: { line, character }, end: { line, character: character + 3 } };
  expect(definition.exit === 0 && messages([{ id: 1, result: { uri, range } }], definition.messages), show(definition));
  const content = uri => ask({ cmd: 'lsp', files: {},
    message: { jsonrpc: '2.0', id: 2, method: 'workspace/textDocumentContent', params: { uri } } });
  const std = await content(uri);
  expect(std.exit === 0 && messages([{ id: 2, result: { text } }], std.messages), show(std));
  const missing = await content('onsa:///std/../main.onsa');
  expect(missing.exit === 0 && messages([{ id: 2, error: { code: -32602 } }], missing.messages), show(missing));
});

await step('LSP interface and flow plan', async (expect) => {
  const files = '@flow_bare';
  const textDocument = { uri: 'file:///main.onsa' };
  const request = (method, params) => ask({ cmd: 'lsp', files, message: { jsonrpc: '2.0', id: 1, method, params } });
  const iface = await ask({ cmd: 'interface', files });
  const plan = await ask({ cmd: 'audition', files, flow: 'gain' });
  const a = await request('onsa/interface', { textDocument });
  const b = await request('onsa/flowPlan', { textDocument, flow: 'main.gain' });
  const answers = (a, result) => a.exit === 0 && isDeepStrictEqual(a.messages, [{ jsonrpc: '2.0', id: 1, result }]);
  expect(iface.exit === 0 && answers(a, iface.interface), show(a));
  expect(plan.exit === 0 && answers(b, plan.plan), show(b));
});

const good = { cmd: 'check', files: '@ok' };
const answersWell = async (expect, when) => {
  const a = await ask(good);
  expect(a.exit === 0 && same(a.diagnostics, []) && !('error' in a), when + ': ' + show(a));
};
const falls = async (expect) => {
  const a = await ask({ cmd: 'bug' });
  expect(a.exit === 101 && typeof a.error === 'string' && a.error.includes('requested compiler failure') &&
    !('diagnostics' in a), 'bug ' + show(a));
};

await step('request with a BigInt', async (expect) => {
  const a = await ask({ cmd: 'check', files: { 'main.onsa': 1n } });
  expect(a.exit === 2 && typeof a.error === 'string' && a.error !== '' && !('diagnostics' in a), show(a));
});

await step('requests made at once', async (expect) => {
  await Promise.all([falls(expect), answersWell(expect, 'after bug'), falls(expect), answersWell(expect, 'last')]);
});

await step('the bytes of an answer stay', async (expect) => {
  const first = await ask({ cmd: 'build', files: '@exported', target: 'web' });
  const held = Object.entries(first.files);
  const copies = held.map(([, bytes]) => Buffer.from(bytes).toString('base64'));
  const unchanged = (when) =>
    held.forEach(([name, bytes], i) => expect(Buffer.from(bytes).toString('base64') === copies[i], name + ' ' + when));
  expect(held.length === 2, 'two files ' + show(first));
  await ask({ cmd: 'build', files: '@exported', target: 'c' });
  await ask({ cmd: 'audition', files: '@flow_bare', flow: 'gain' });
  unchanged('after other builds');
  await falls(expect);
  await answersWell(expect, 'after bug');
  unchanged('after a fall');
});

await step('a fallen compiler is made anew', async (expect) => {
  const before = await ask({ cmd: 'build', files: '@exported', target: 'web' });
  for (let i = 0; i < 60; i++) await falls(expect);
  await answersWell(expect, 'after 60 falls');
  for (let i = 0; i < 60; i++) {
    await falls(expect);
    await answersWell(expect, 'fall ' + i);
  }
  const after = await ask({ cmd: 'build', files: '@exported', target: 'web' });
  expect(after.exit === 0 && same(Object.keys(after.files).sort(), Object.keys(before.files).sort()) &&
    Object.keys(before.files).every((n) => Buffer.from(before.files[n]).equals(Buffer.from(after.files[n]))),
  'the same build after the falls ' + show(after));
});

// §2.5: 256 levels on every machine, E0006 at the token that makes the 257th. The body of a function
// is the first level; the initializer of a `const` counts its own forms.
const pkg = table.trees.ok['onsa.toml'];
const source = (text) => ({ 'onsa.toml': pkg, 'main.onsa': text });
await step('audition plans and map', async (expect) => {
  const plan = async (text) => {
    const a = await ask({ cmd: 'audition', files: source(text), flow: 'f' });
    expect(a.exit === 0 && typeof a.plan?.id === 'string', show(a));
    return a.plan;
  };
  const map = (old, next) => ask({ cmd: 'map', old, new: next });
  const src = `flow g(x: F32 at sample) -> F32 at sample { prev~(x) }
flow f(x: F32 at sample) -> F32 at sample {
  let a = g~(x)
  let b = delay~(x, 3)
  a + b
}`;
  const old = await plan(src);
  const again = await plan(src);
  const keep = await map(old, again);
  expect(old.id === again.id && keep.exit === 0 && same(keep.map.init, []), show(keep));
  const copies = keep.map.copies;
  expect(copies.every(c => !c.old_bulk && !c.new_bulk && c.old === c.new) &&
    same(copies.map(c => [c.old, c.size, c.below]).sort((a, b) => a[0] - b[0]),
      [[0, 4, null], [8, 12, null], [20, 4, 3]]), show(keep));
  const next = await plan(src.replaceAll(/\ba\b/g, 'c'));
  const edit = await map(old, next);
  expect(edit.exit === 0 && next.id !== old.id && edit.map.from === old.id && edit.map.to === next.id &&
    same(edit.map.init, ['c']) && edit.map.copies.length === 2, show(edit));
  const slow = (n) => plan(`flow blk(x: F32 at (sample * 4)) -> F32 at (sample * 4) { x }
flow slow() -> F32 at sample {
  let n = prev~(^n) + 1.0
  let b = blk~(n).down~(4)
  n + b
}
flow f(x: F32 at sample) -> F32 at sample { slow~().down~(${n}) at sample }`);
  const reset = await map(await slow(4), await slow(2));
  expect(reset.exit === 0 && reset.map === null, show(reset));

  // S-1504, S-1456. Insert an inaudible state before the feedback in a non-exported flow.
  const gain = `flow f(x: F32 at sample, @param(min: 0.0, max: 4.0, default: 1.0) g: F32 at param) -> F32 at sample {
  let y = x * g + 0.5 * prev~(^y)
  y
}`;
  const audition = text => ask({ cmd: 'audition', files: source(text), flow: 'f' });
  const before = await audition(gain);
  const after = await audition(gain.replace('let y', 'let _ = prev~(x)\n  let y'));
  const swap = await map(before.plan, after.plan);
  expect(swap.exit === 0 && swap.map && before.plan.id !== after.plan.id, show(swap));
  const playing = openGain(before, expect), reference = openGain(before, expect);
  const target = openGain(after, expect), defaults = openGain(after, expect);
  for (const p of [playing, reference]) expect(same(p.play(p.params, [1]), [2]), 'warm up');
  for (const [name, wrong] of [
    ['null', reset.map],
    ['from', (await map(after.plan, after.plan)).map],
    ['to', (await map(before.plan, before.plan)).map],
  ]) {
    const fresh = openGain(after, expect);
    const initial = fresh.bytes.slice();
    if (name !== 'null') expect(wrong != null, 'map with wrong ' + name);
    expect(moveState(playing, fresh, wrong) === false, 'reject ' + name);
    expect(same(initial, fresh.bytes), 'no writes for ' + name);
  }
  expect(moveState(playing, target, swap.map) === true, 'move');
  expect(moveState(playing, defaults, swap.map) === true, 'move for NULL params');
  const samples = [1, 0, 1];
  expect(same(reference.play(0, samples), [3, 1.5, 2.75]), 'uninterrupted gain');
  target.play(target.params, samples);
  expect(same(target.bits(samples.length), reference.bits(samples.length)), 'identical output bits');
  expect(same(defaults.play(0, samples), [2, 1, 1.5]), 'NULL starts at default gain');

  const bad = async (query) => {
    const a = await ask(query);
    expect(a.exit === 2 && typeof a.error === 'string' && a.error.length > 0, show(a));
  };
  await bad({ cmd: 'map', old, new: next, files: {} });
  for (const breakPlan of [
    p => delete p.id,
    p => delete p.bodies[0].rows[0].text,
    p => p.bodies[0].rows[0].kind.Node[0].Child = p.bodies.length,
    p => p.bodies[0].rows[0].kind.Node[0].Child = 0,
    p => p.bodies[0].rows[0].text = [1, 0xffffffff],
    p => p.bodies[0].rows.at(-1).kind.Piece[0] = 999,
  ]) {
    const broken = structuredClone(old);
    breakPlan(broken);
    await bad({ cmd: 'map', old: broken, new: next });
    await bad({ cmd: 'map', old, new: broken });
  }
});

await step('moveState bulk and unsigned bounds', async (expect) => {
  const a = { memory: new WebAssembly.Memory({ initial: 1 }), state: 8, bulk: 64, id: 'A' };
  const b = { memory: new WebAssembly.Memory({ initial: 1 }), state: 16, bulk: 96, id: 'B' };
  const old = new DataView(a.memory.buffer);
  old.setBigUint64(a.bulk, 257n, true);
  old.setBigUint64(a.bulk + 8, 1n << 63n, true);
  old.setUint8(a.state, 7);
  const map = { from: a.id, to: b.id, copies: [
    { old_bulk: true, old: 0, new_bulk: true, new: 8, size: 8, below: 258, ready: [] },
    { old_bulk: true, old: 8, new_bulk: false, new: 16, size: 8, below: 258, ready: [] },
    { old_bulk: false, old: 0, new_bulk: true, new: 0, size: 1, below: null, ready: [] },
  ] };
  expect(moveState(a, b, map) === true, 'move');
  const next = new DataView(b.memory.buffer);
  expect(next.getBigUint64(b.bulk + 8, true) === 257n, 'bulk to bulk');
  expect(next.getBigUint64(b.state + 16, true) === 0n, 'high bit exceeds bound');
  expect(next.getUint8(b.bulk) === 7, 'state to bulk');
});

const head = 'pub const A: I32 = ';
const parens = (n) => source(head + '('.repeat(n) + '1' + ')'.repeat(n) + '\n');
const blocks = (n) => source('pub fn f() -> I32 ' + '{ '.repeat(n) + '1' + ' }'.repeat(n) + '\n');
const guards = (n) =>
  source('pub fn f(x: I32) -> I32 { ' + 'match x { 1 if x > 0 => '.repeat(n) + 'x' + ', _ => 0 }'.repeat(n) + ' }\n');
const e0006 = [['E0006', 'main.onsa', 1, head.length + 257]];

await step('deep sources', async (expect) => {
  const deepest = [['256 parentheses', parens(256)], ['256 blocks', blocks(256)], ['254 guards', guards(254)]];
  for (const [what, tree] of deepest) {
    const a = await ask({ cmd: 'check', files: tree });
    expect(a.exit === 0 && same(a.diagnostics, []), what + ' ' + show(a));
  }
  for (const n of [257, 5000]) {
    const a = await ask({ cmd: 'check', files: parens(n) });
    expect(a.exit === 1 && same(places(a), e0006), n + ' parentheses ' + show(a));
    await answersWell(expect, 'after ' + n);
    const f = await ask({ cmd: 'fmt', files: parens(n), path: 'main.onsa' });
    expect(f.exit === 2 && same(places(f), e0006) && !('text' in f), 'fmt ' + n + ' ' + show(f));
    await falls(expect);
    const b = await ask({ cmd: 'check', files: blocks(n) });
    expect(b.exit === 1 && same(places(b).map((p) => p[0]), ['E0006']), n + ' blocks ' + show(b));
    await answersWell(expect, 'after ' + n + ' blocks');
  }
});

// The body takes one level of §2.5. S-1530 keeps the boxes flat at the limit.
await step('deep flow values', async (expect) => {
  const flow = (name, expr) => `pub flow ${name}(x: F32 at sample) -> F32 at sample { ${expr} }\n`;
  const n = 255;
  for (const [what, expr, exit] of [
    ['sum', 'x + '.repeat(n) + 'x', 0],
    ['calls', 'g~('.repeat(n) + 'x' + ')'.repeat(n), 0],
    ['fields', 'x' + '.u'.repeat(n), 1],
  ]) {
    const files = source(flow('g', 'x') + flow('f', expr));
    const plain = await ask({ cmd: 'check', files });
    const a = await ask({ cmd: 'check', files, flows: true });
    expect(plain.exit === exit && a.exit === exit && same(plain.diagnostics, a.diagnostics), what + ' ' + show(a));
    const boxes = a.flows?.find(f => f.name === 'f')?.output;
    if (what === 'calls') {
      expect(boxes?.length === n && boxes.every(b => b.kind === 'flow' && b.name === 'g'), what);
    } else if (what === 'fields') {
      expect(boxes?.[0]?.reads?.[0]?.fields?.length === n, what);
    } else {
      expect(boxes?.[0]?.reads?.length === n + 1, what);
    }
  }
});

// As in the Worker of a browser: its stack is too small for §2.5, the one of JSPI is not.
const inWorker = (jspi, request) => new Promise((done, fail) => {
  const code = `const { parentPort, workerData: d } = require('node:worker_threads');
    if (!d.jspi) WebAssembly.promising = undefined;
    import(d.js).then(({ Compiler }) => {
      const compiler = new Compiler(d.module);
      return Promise.all([compiler.request(d.request), compiler.request({ cmd: 'version' })]);
    }).then((answers) => parentPort.postMessage(answers));`;
  new Worker(code, { eval: true, workerData: { jspi, js, module, request }, resourceLimits: { stackSizeMb: 0.5 } })
    .once('message', done).once('error', fail);
});

await step('the small stack of a Worker', async (expect) => {
  const request = { cmd: 'check', files: guards(254) };
  const [deep, next] = await inWorker(true, request);
  expect(deep.exit === 0 && same(deep.diagnostics, []) && next.exit === 0, 'with JSPI ' + show(deep) + show(next));
  const [fell, after] = await inWorker(false, request);
  expect(fell.exit === 101 && fell.error.includes('too deeply') && after.exit === 0, 'without ' + show(fell) + show(after));
});

await step('long flow chain', async (expect) => {
  const n = 700;
  const lines = ['flow g0(x: F32 at sample) -> F32 at sample { x }'];
  for (let i = 1; i <= n; i++) {
    lines.push(`flow g${i}(x: F32 at sample) -> F32 at sample { g${i - 1}~(x) }`);
  }
  lines.push('@export', `pub flow f(x: F32 at sample) -> F32 at sample { g${n}~(x) }`, '');
  const files = { 'onsa.toml': table.trees.flow_err['onsa.toml'], 'main.onsa': lines.join('\n') };
  const build = await ask({ cmd: 'build', files, target: 'web' });
  expect(build.exit === 0, 'build ' + show(build));
  const audition = await ask({ cmd: 'audition', files, flow: 'f' });
  expect(audition.exit === 0, 'audition ' + show(audition));
});

// §14.2, §14.4: the `.wasm` of `audition` played as the table of its section says.
function openGain(a, expect) {
  expect(a.exit === 0, show(a));
  const module = new WebAssembly.Module(Object.values(a.files)[0]);
  const sections = WebAssembly.Module.customSections(module, 'onsa');
  expect(sections.length === 1, 'one section onsa');
  const flows = JSON.parse(new TextDecoder().decode(sections[0])).flows;
  expect(flows.length === 1, 'one flow');
  const [flow] = flows;
  const w = new WebAssembly.Instance(module).exports;
  expect(flow.size < 32768, 'size ' + flow.size);
  const page = w.memory.grow(1) * 65536;
  const [state, params, input, output] = [page, page + 32768, page + 40000, page + 50000];
  expect(w[flow.name + '_init'](state, 0, 48000) === 0, 'init');
  const view = () => new DataView(w.memory.buffer);
  view().setFloat32(params + flow.params.fields[0].offset, 2, true);
  const play = (p, x) => {
    x.forEach((v, i) => view().setFloat32(input + 4 * i, v, true));
    const status = w[flow.name + '_process'](state, p, input, output, x.length);
    expect(status === 0, 'process ' + status);
    return x.map((_, i) => view().getFloat32(output + 4 * i, true));
  };
  const bytes = new Uint8Array(w.memory.buffer, state, flow.size);
  const bits = n => new Uint32Array(w.memory.buffer, output, n);
  return { memory: w.memory, state, bulk: 0, id: a.plan.id, params, play, bytes, bits };
}

// y = x * g + 0.5 * prev(y), from 0: with g = 2 and x = 1, 0, 0, 1 it gives 2, 1, 0.5, 2.25; then, with
// no params (the values stay) and x = 0, 1.125.
await step('a flow built to be played', async (expect) => {
  const a = await ask({ cmd: 'audition', files: '@flow_bare', flow: 'gain' });
  const { play, params } = openGain(a, expect);
  const first = play(params, [1, 0, 0, 1]);
  expect(same(first, [2, 1, 0.5, 2.25]), 'values ' + first);
  const next = play(0, [0]);
  expect(same(next, [1.125]), 'values ' + next);
});

await step('audition probes and swaps', async (expect) => {
  const request = { cmd: 'audition', flow: 'gain', files: '@flow_bare' };
  const plain = await ask(request);
  const saved = await ask({ ...request, probes: true });
  for (const probes of [null, 1, 'true', []]) {
    expect((await ask({ ...request, probes })).exit === 2, 'invalid probes');
  }
  expect(!('probes' in plain) && isDeepStrictEqual(plain, await ask({ ...request, probes: false })), 'default');
  expect(isDeepStrictEqual(plain, await ask(request)), 'no retained compiler state');
  const [{ signals, parts }] = saved.probes;
  expect(parts.length === 0 && same(signals.map(s => s.names), [['x'], ['g'], ['y']]), 'bindings');
  const y = signals[2];
  expect(y.ty === 'F32' && y.size === 4 && y.stage === 'sample' && y.span.file === 'main.onsa' &&
    y.span.line === 2 && y.span.col === 7 && same(y.shape, [{ Leaf: { Float: 'F32' } }]), 'signal ' + show(y));
  for (const [a, b] of [[plain, saved], [saved, plain], [saved, saved]]) {
    const from = openGain(a, expect), to = openGain(b, expect);
    const { map } = await ask({ cmd: 'map', old: a.plan, new: b.plan });
    expect(same(map.init, []), 'keep feedback');
    const bytes = p => signals.map(s => [p.bytes[s.mark], ...p.bytes.slice(s.offset, s.offset + s.size)]);
    const initial = bytes(to);
    expect(same(from.play(from.params, [1]), [2]), 'warm up');
    if (a === saved) expect(from.bytes[y.mark] === 1, 'computed');
    expect(moveState(from, to, map), 'move state');
    if (b === saved) expect(same(bytes(to), initial) && to.bytes[y.mark] === 0, 'no probe copies');
    expect(same(to.play(to.params, [0]), [1]), 'feedback');
    if (b === saved) expect(to.bytes[y.mark] === 1 &&
      new DataView(to.memory.buffer).getFloat32(to.state + y.offset, true) === 1, 'new value');
  }
});

for (const w of wrong) console.log('FAIL ' + w);
console.log(`${rows.length} rows, ${checks} checks, ${wrong.length} failed`);
process.exitCode = wrong.length || checks === 0 ? 1 : 0;
