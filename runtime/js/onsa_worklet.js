// One module, evaluated on both threads.
const excluded = new Map(TABLE.wasm_only);
const processorName = name => import.meta.url.split("#", 1)[0] + "#" + name;
const channels = port => port?.signals.map(s => s.channels ?? 1) ?? [];
const f32 = Math.fround;
const types = {
  F32: Float32Array, F64: Float64Array, Bool: Uint8Array, Char: Uint32Array,
  I8: Int8Array, I16: Int16Array, I32: Int32Array, I64: BigInt64Array,
  U8: Uint8Array, U16: Uint16Array, U32: Uint32Array, U64: BigUint64Array,
};

export async function createNode(context, name, { init = {}, module } = {}) {
  const flow = TABLE.flows.find(f => f.name === name);
  if (!flow) throw new RangeError(`unknown flow ${name}`);
  if (excluded.has(name)) throw new RangeError(`${name} is in the .wasm only, not in the wrapper: ${excluded.get(name)}`);
  for (const key of Object.keys(init)) {
    if (!flow.config?.fields.some(c => c.name === key)) throw new RangeError(`unknown init field ${key}`);
  }
  if (!module) {
    const url = new URL(import.meta.url);
    url.pathname = url.pathname.replace(/\.js$/, ".wasm");
    module = await WebAssembly.compile(await (await fetch(url)).arrayBuffer());
  }
  await context.audioWorklet.addModule(import.meta.url);
  const inputs = channels(flow.input), outputs = channels(flow.output);
  if (!outputs.length) outputs.push(1);
  const node = new AudioWorkletNode(context, processorName(name), {
    numberOfInputs: inputs.length, numberOfOutputs: outputs.length, outputChannelCount: outputs,
    channelCount: Math.max(1, ...inputs), channelCountMode: "explicit", processorOptions: { init, module },
  });
  node.close = () => node.port.postMessage("close");
  return new Promise((resolve, reject) => {
    node.onprocessorerror = () => reject(new Error(`cannot start ${name}`));
    node.port.onmessage = ({data}) => {
      if (data === "ready") return resolve(node);
      const decoder = new TextDecoder();
      const detail = { message: decoder.decode(data.message), file: decoder.decode(data.file), line: data.line };
      const text = `${name}: ${detail.message} (${detail.file}:${detail.line})`;
      if (data.init) return reject(new Error(text));
      console.error(text);
      node.dispatchEvent(new CustomEvent("panic", {detail}));
    };
  });
}

// Dekker split. Recover the low product before rounding the sum (onsa__snap).
function high(x) {
  const t = 134217729 * x;
  return t - (t - x);
}
function point(k, {inc, base, scale}) {
  const a = high(k), b = high(inc), lowK = k - a, lowInc = inc - b;
  const product = k * inc;
  const error = (((a * b - product) + lowK * b) + a * lowInc) + lowK * lowInc;
  const sum = product + base, part = sum - product;
  const tail = (product - (sum - part)) + (base - part);
  return (sum + (tail + error)) / scale;
}

function descriptor({ty, param}) {
  const bits = types[ty].BYTES_PER_ELEMENT * 8;
  const limit = ty === "F32" ? 3.4028234663852886e38 : ty === "Bool" ? 1 : 2 ** (bits - (ty[0] === "I"));
  const min = ty === "F32" || ty[0] === "I" ? -limit : 0;
  const max = ty === "F32" || ty === "Bool" ? limit : limit - 1;
  const value = x => ty === "F32" ? f32(x) : Number(x);
  return { name: param.id, automationRate: "a-rate", defaultValue: value(param.default),
    minValue: value(param.min ?? min), maxValue: value(param.max ?? max) };
}

function snap(p, x) {
  const {minValue: min, maxValue: max} = p.range;
  x = x >= min ? Math.min(x, max) : min;
  const g = p.grid;
  if (g.inc) {
    const q = (x * g.scale - g.base) / g.inc;
    const lower = Math.floor(q);
    const k = Math.max(0, Math.min(g.last, lower + (q - lower >= 0.5)));
    x = Math.max(min, Math.min(max, point(k, g)));
  }
  return p.float ? f32(x) : x;
}

// Each call reuses the same channel buffers, starting at index zero.
function layout(f, memory, frames) {
  const start = memory.buffer.byteLength;
  let end = start;
  function alloc(size, align = 4) {
    const ptr = Math.ceil(end / align) * align;
    end = ptr + size;
    return ptr;
  }
  const record = r => r ? alloc(r.size, r.align) : 0;
  const s = record(f), bulk = f.bulk_size ? alloc(f.bulk_size, f.bulk_align) : 0;
  const cfg = record(f.config), params = record(f.params);
  const input = [], output = [];
  function audio(port, buffers) {
    if (!port) return 0;
    channels(port).forEach((width, bus) => {
      for (let ch = 0; ch < width; ch++) buffers.push({bus, ch, width, ptr: alloc(frames * 4)});
    });
    return port.struct || port.signals[0].channels ? alloc(buffers.length * 4) : buffers[0].ptr;
  }
  const args = { s, params, events: 0, events_len: 0, input: audio(f.input, input), output: audio(f.output, output) };
  const ev = f.events_out;
  const cap = ev && ev.per_frame * frames;
  const data = ev && alloc(cap * ev.size, ev.align);
  if (ev) args.output = alloc(12);
  memory.grow(Math.ceil((end - start) / 65536));
  const mem = memory.buffer;
  if (ev) new Uint32Array(mem, args.output, 3).set([data, cap, 0]);
  function bind(ptr, buffers) {
    buffers.forEach((b, i) => {
      b.samples = new Float32Array(mem, b.ptr, frames);
      if (ptr !== buffers[0].ptr) new Uint32Array(mem, ptr + i * 4, 1)[0] = b.ptr;
    });
  }
  bind(args.input, input);
  bind(args.output, output);
  return { s, bulk, cfg, params, mem, input, output, args: f.process.map(key => args[key] ?? 0) };
}

if (globalThis.AudioWorkletProcessor) {
  const frames = globalThis.renderQuantumSize ?? 128;
  const length = Math.floor(f32(f32(f32(0.002) * sampleRate) + 0.5));
  const fade = Float32Array.from({length}, (_, i) => f32(1 - f32((length - 1 - i) * f32(1 / length))));
  for (const f of TABLE.flows) {
    if (excluded.has(f.name)) continue;
    const fields = f.params?.fields.filter(p => p.param) ?? [];
    const ranges = fields.map(descriptor);
    registerProcessor(processorName(f.name), class extends AudioWorkletProcessor {
      static get parameterDescriptors() { return ranges; }
      constructor({processorOptions: {init, module}}) {
        super();
        const api = this.api = new WebAssembly.Instance(module).exports;
        const {s, bulk, cfg, params, mem} = this.io = layout(f, api.memory, frames);
        const field = (ptr, c) => new types[c.ty](mem, ptr + c.offset, 1);
        for (const c of f.config?.fields ?? []) {
          if (!Object.hasOwn(init, c.name)) continue;
          const v = init[c.name];
          field(cfg, c)[0] = c.ty === "I64" || c.ty === "U64" ? BigInt(v) : v;
        }
        const start = api[f.name + "_init"];
        if (cfg ? start(s, bulk, cfg, sampleRate) : start(s, bulk, sampleRate)) {
          this.closed = true;
          this.panic(true);
          return;
        }
        if (params) api[f.name + "_params_default"](params);
        this.knobs = fields.map((c, i) => ({ range: ranges[i], float: c.ty === "F32",
          grid: c.param.grid, cell: field(params, c), value: NaN, next: 0 }));
        this.run = api[f.name + "_process"];
        this.reset = api[f.name + "_reset"];
        this.pos = 0;
        this.port.onmessage = e => { if (e.data === "close") this.closed = true; };
        this.port.postMessage("ready");
      }
      panic(init) {
        const a = this.api, bytes = new Uint8Array(this.io.mem);
        const read = g => bytes.slice(g.value >>> 0, bytes.indexOf(0, g.value >>> 0));
        this.port.postMessage({init, message: read(a.onsa_panic_msg), file: read(a.onsa_panic_file),
          line: a.onsa_panic_line.value});
        this.told = true;
      }
      process(inputs, outputs, parameters) {
        if (this.closed) return false;
        const {s, params, args, input, output} = this.io;
        for (let from = 0; from < frames;) {
          let to = frames, changed = this.failed;
          if (this.failed) {
            this.reset(s);
            this.pos = 0;
          }
          for (let j = 0; j < this.knobs.length; j++) {
            // Scan each array once, even if another knob changes every sample.
            const p = this.knobs[j];
            if (from && p.next > from) {
              to = Math.min(to, p.next);
              continue;
            }
            const values = parameters[p.range.name];
            const v = snap(p, values[values.length === 1 ? 0 : from]);
            if (v !== p.value) {
              p.cell[0] = p.value = v;
              changed = true;
            }
            p.next = frames;
            for (let i = from + 1; i < values.length; i++) {
              if (values[i] !== values[i - 1] && snap(p, values[i]) !== v) {
                p.next = i;
                break;
              }
            }
            to = Math.min(to, p.next);
          }
          const count = to - from;
          for (let j = 0; j < input.length; j++) {
            const b = input[j], bus = inputs[b.bus];
            const src = bus[b.ch], mix = b.width === 1 && bus.length === 2;
            for (let i = 0; i < count; i++) {
              const k = from + i;
              const x = mix ? f32(0.5 * src[k] + 0.5 * bus[1][k]) : src ? src[k] : 0;
              b.samples[i] = this.pos + i < length ? x * fade[this.pos + i] : x;
            }
          }
          this.pos += count;
          if (params) args[1] = changed ? params : 0;
          args[args.length - 1] = count;
          this.failed = this.run.apply(null, args);
          if (this.failed && !this.told) this.panic(false);
          // The wasm ABI zeroes the entire failed call.
          for (let j = 0; j < output.length; j++) {
            const b = output[j], dst = outputs[b.bus][b.ch];
            for (let i = 0; i < count; i++) dst[from + i] = b.samples[i];
          }
          from = to;
        }
        return true;
      }
    });
  }
}
