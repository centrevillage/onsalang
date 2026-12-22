// Web Audio subset for tests/data/worklet. A separate module instance per thread.
const assert = require("node:assert/strict");
const {realpathSync} = require("node:fs");
const {readFile} = require("node:fs/promises");
const {pathToFileURL} = require("node:url");

async function run(pagePath, js) {
  const page = require(pagePath);
  const errors = [], processors = new Map();
  const url = pathToFileURL(realpathSync(js)).href;
  console.error = (...args) => errors.push(args.join(" "));
  globalThis.fetch = async url => new Response(await readFile(url), {headers: {"Content-Type": "application/wasm"}});
  delete globalThis.AudioWorkletProcessor;
  const {createNode} = await import(url);
  globalThis.currentFrame = 0;
  const context = {
    sampleRate: page.sampleRate ?? 48000, currentTime: 0, destination: {},
    audioWorklet: {async addModule(src) {
      assert.equal(src, url);
      globalThis.sampleRate = context.sampleRate;
      globalThis.registerProcessor = (name, ctor) => {
        assert(!processors.has(name));
        processors.set(name, ctor);
      };
      globalThis.AudioWorkletProcessor = class { constructor() { this.port = port; } };
      await import(src + "#audio");
    }},
  };

  let port;
  globalThis.AudioWorkletNode = class extends EventTarget {
    constructor(context, name, options) {
      super();
      this.context = context;
      this.options = options;
      this.numberOfInputs = options.numberOfInputs;
      this.numberOfOutputs = options.numberOfOutputs;
      const ctor = processors.get(name);
      this.parameters = new Map(ctor.parameterDescriptors.map(d =>
        [d.name, {...d, value: d.defaultValue}]));
      this.pending = [];
      const send = (to, data) => this.pending.push(() => to.onmessage({data}));
      port = {postMessage: data => send(this.port, data)};
      const peer = port;
      this.port = {postMessage: data => send(peer, data)};
      this.processor = new ctor(structuredClone(options));
      queueMicrotask(() => this.flush());
    }
    flush() { for (const deliver of this.pending.splice(0)) deliver(); }
    connect(dest) { return dest; }
    disconnect() {}
  };

  // One node, or an array of nodes that hear the same blocks at the same time.
  async function render(nodes, {frames, inputs = [], params = {}}) {
    assert(frames > 0 && frames % 128 === 0);
    const list = [nodes].flat();
    const results = list.map(node => node.options.outputChannelCount.map(n => Array.from({length: n}, () => [])));
    for (let start = 0; start < frames; start += 128) {
      list.forEach((node, i) => quantum(node, results[i], start, inputs, params));
      globalThis.currentFrame += 128;
      context.currentTime = currentFrame / context.sampleRate;
      for (const node of list) node.flush();
    }
    return Array.isArray(nodes) ? results : results[0];
  }
  function quantum(node, result, start, inputs, params) {
    const {channelCount, channelCountMode} = node.options;
    node.flush();
    const block = a => Float32Array.from(a.slice(start, start + 128));
    const input = Array.from({length: node.numberOfInputs}, (_, i) => {
      const bus = inputs[i]?.map(block) ?? [];
      if (!bus.length || channelCountMode !== "explicit" || bus.length === channelCount) return bus;
      if (channelCount === 2) return [bus[0], bus[0].slice()];
      return [bus[0].map((v, i) => v * 0.5 + bus[1][i] * 0.5)];
    });
    const output = result.map(bus => bus.map(() => new Float32Array(128)));
    const values = Object.create(null);
    for (const [id, p] of node.parameters) {
      const v = Object.hasOwn(params, id) ? params[id] : p.value;
      const a = typeof v === "number" ? Float32Array.of(v) : block(v);
      values[id] = a.every(x => x === a[0]) ? a.subarray(0, 1) : a;
    }
    if (!node.done) node.done = node.processor.process(input, output, values) === false;
    output.forEach((bus, i) => bus.forEach((a, j) => result[i][j].push(...a)));
  }
  // The preview page takes names from the wrapper: importing them all fails if one is gone.
  const html = await readFile(js.replace(/\.js$/, ".html"), "utf8");
  const [, source, names] = html.match(/encodeURIComponent\((".*")\n\s*\+ (".*")\)/);
  await import("data:text/javascript," + encodeURIComponent(JSON.parse(source) + JSON.parse(names)));
  const wasm = await readFile(js.replace(/\.js$/, ".wasm"));
  await page({createNode, context, render, finished: node => !!node.done, errors, assert, wasm});
}

// An unresolved createNode promise must fail the test even if the event loop drains.
process.exitCode = 1;
(async () => {
  for (let i = 2; i < process.argv.length; i += 2) {
    try { await run(process.argv[i], process.argv[i + 1]); }
    catch (e) { throw new Error(process.argv[i], {cause: e}); }
  }
  process.exitCode = 0;
})();
