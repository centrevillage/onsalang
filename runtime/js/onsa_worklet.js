// Copyright (c) 2026 centrevillage
// SPDX-License-Identifier: MIT-0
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

const midi = "std.midi.Message", transport = "std.transport.Event";
const defaults = { tempo: 120, beat: 0, bar_start: 0, sig_num: 4, sig_den: 4, playing: false };
const followsTransport = f => f.events?.inputs.some(e => e.ty === transport) || f.params?.fields.some(p => p.host);

// A value of the page as the type of an input. One that does not convert is an error where the page gives it.
function convert(name, ty, value) {
  try {
    if (ty === "Bool") return +!!value;
    if (ty === "I64" || ty === "U64") return BigInt(value);
    if (ty === midi) {
      const bytes = Array.from(value, x => +x);
      if (bytes.length > 0 && bytes.length <= 3 && !bytes.some(Number.isNaN))
        return (bytes[0] & 255) << 16 | (bytes[1] & 255) << 8 | bytes[2] & 255;
    } else if (ty === "()") {
      if (value === undefined) return value;
    } else if (!Number.isNaN(+value)) return +value;
  } catch {}
  const what = ty === midi ? "an array of 1 to 3 bytes" : ty === "()" ? "undefined, then the time" : `a value of ${ty}`;
  throw new TypeError(`${name} takes ${what}`);
}

function messages(node, f, rate) {
  const at = time => Number.isFinite(time) ? Math.ceil(time * rate) : 0;
  const inputs = f.events?.inputs ?? [];
  const follows = followsTransport(f);
  node.send = (name, value, time) => {
    const input = inputs.findIndex(e => e.name === name);
    if (input < 0) throw new RangeError(`unknown event input ${name}`);
    const ty = inputs[input].ty;
    if (ty === transport) throw new RangeError(`use setTransport for ${name}`);
    node.port.postMessage({at: at(time), input, value: convert(name, ty, value)});
  };
  node.setTransport = (change, time) => {
    const move = {};
    for (const key of Object.keys(change)) {
      if (change[key] === undefined) continue;
      if (!Object.hasOwn(defaults, key)) throw new RangeError(`unknown transport field ${key}`);
      if (key === "playing") {
        move.playing = !!change.playing;
        continue;
      }
      const sig = key.startsWith("sig_"), x = convert(key, sig ? "U16" : "F64", change[key]);
      const valid = sig ? Number.isInteger(x) && x > 0 && x <= 65535 : Number.isFinite(x) && (key !== "tempo" || x > 0);
      move[key] = valid ? x : defaults[key];
    }
    if (follows) node.port.postMessage({at: at(time), move});
  };
}

function outputValue(ty, x) {
  if (ty === "Bool") return !!x;
  if (ty !== midi) return x;
  const status = x >>> 16 & 255;
  const size = status >= 0xf0 ? (status === 0xf2 ? 3 : status === 0xf1 || status === 0xf3 ? 2 : 1)
    : (status & 0xe0) === 0xc0 ? 2 : 3;
  return Uint8Array.of(status, x >>> 8, x).subarray(0, size);
}

export async function createNode(context, name, { init = {}, module } = {}) {
  const flow = TABLE.flows.find(f => f.name === name);
  if (!flow) throw new RangeError(`unknown flow ${name}; there are ${TABLE.flows.map(f => f.name).join(", ")}`);
  if (excluded.has(name)) throw new RangeError(`${name} is in the .wasm only, not in the wrapper: ${excluded.get(name)}`);
  const fields = flow.config?.fields ?? [];
  for (const key of Object.keys(init)) {
    if (init[key] !== undefined && !fields.some(c => c.name === key)) throw new RangeError(`unknown init field ${key}`);
  }
  const missing = fields.filter(c => init[c.name] === undefined).map(c => c.name);
  if (missing.length) throw new TypeError(`${name} needs the init values ${missing.join(", ")}`);
  init = Object.fromEntries(fields.map(c => [c.name, convert(c.name, c.ty, init[c.name])]));
  if (!module) {
    const url = new URL(import.meta.url);
    url.pathname = url.pathname.replace(/\.js$/, ".wasm");
    const response = await fetch(url);
    if (!response.ok) throw new Error(`${url}: ${response.status}`);
    module = await WebAssembly.compile(await response.arrayBuffer());
  }
  await context.audioWorklet.addModule(import.meta.url);
  const inputs = channels(flow.input), outputs = channels(flow.output);
  if (!outputs.length) outputs.push(1);
  const node = new AudioWorkletNode(context, processorName(name), {
    numberOfInputs: inputs.length, numberOfOutputs: outputs.length, outputChannelCount: outputs,
    channelCount: Math.max(1, ...inputs), channelCountMode: "explicit", processorOptions: { init, module },
  });
  messages(node, flow, context.sampleRate);
  node.close = () => node.port.postMessage("close");
  return new Promise((resolve, reject) => {
    node.onprocessorerror = () => reject(new Error(`cannot start ${name}`));
    node.port.onmessage = ({data}) => {
      if (data === "ready") return resolve(node);
      if (data === "dropped") return console.warn(`${name}: dropped input events`);
      if (Array.isArray(data)) {
        for (let i = 0; i < data.length; i += 2) {
          const detail = { time: data[i] / context.sampleRate, value: outputValue(flow.events_out.ty, data[i + 1]) };
          node.dispatchEvent(new CustomEvent("output", {detail}));
        }
        return;
      }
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
  const value = x => ty === "F32" ? f32(x) : Number(x);
  const range = { name: param.id, automationRate: "a-rate", defaultValue: value(param.default) };
  if (!param.values) {
    range.minValue = ty === "Bool" ? 0 : value(param.min);
    range.maxValue = ty === "Bool" ? 1 : value(param.max);
  }
  return range;
}

function snap({range, param}, x) {
  if (param.values) {
    // §11.7: IDs are consecutive from zero. Round before testing membership.
    const id = Math.round(x);
    return id >= param.min && id <= param.max ? id : range.defaultValue;
  }
  const {minValue: min, maxValue: max} = range;
  x = x >= min ? Math.min(x, max) : min;
  const g = param.grid;
  if (g.inc) {
    const q = (x * g.scale - g.base) / g.inc;
    const lower = Math.floor(q);
    const k = Math.max(0, Math.min(g.last, lower + (q - lower >= 0.5)));
    x = Math.max(min, Math.min(max, point(k, g)));
  }
  return x;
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
  const capacity = Math.min(4096, Math.max(256, frames));
  const e = f.events, ev = f.events_out;
  if (e) args.events = alloc(capacity * e.size, e.align);
  const cap = ev && ev.per_frame * frames + (e ? capacity : 0);
  const data = ev && alloc(cap * ev.size, ev.align);
  if (ev) args.output = alloc(12);
  memory.grow(Math.ceil((end - start) / 65536));
  const mem = memory.buffer;
  const words = new Uint32Array(mem);
  const view = ty => ty === "()" ? null : ty === midi || ty === transport ? words : new types[ty](mem);
  const values = e?.inputs.map(i => view(i.ty));
  function put(n, pos, input, value) {
    const p = args.events + n * e.size, a = values[input];
    words[p / 4] = pos;
    words[p / 4 + 1] = input;
    if (a) a[(p + e.value) / a.BYTES_PER_ELEMENT] = value;
  }
  const out = ev && view(ev.ty);
  if (ev) words.set([data, cap, 0], args.output / 4);
  function collect(batch, frame) {
    const count = words[args.output / 4 + 2];
    for (let i = 0; i < count; i++) {
      const p = data + i * ev.size;
      batch ??= [];
      batch.push(frame + words[p / 4], out ? out[(p + ev.value) / out.BYTES_PER_ELEMENT] : undefined);
    }
    return batch;
  }
  function bind(ptr, buffers) {
    buffers.forEach((b, i) => {
      b.samples = new Float32Array(mem, b.ptr, frames);
      if (ptr !== buffers[0].ptr) new Uint32Array(mem, ptr + i * 4, 1)[0] = b.ptr;
    });
  }
  bind(args.input, input);
  bind(args.output, output);
  return { s, bulk, cfg, params, mem, input, output, capacity, put, collect, args: f.process.map(key => args[key] ?? 0) };
}

// Compare after moving late messages to the head. Each queue is stable.
function order(a, b) {
  return Math.max(currentFrame, a.at) - Math.max(currentFrame, b.at) || a.order - b.order;
}

class Schedule {
  constructor(f, io, field, port) {
    this.io = io;
    this.port = port;
    this.len = f.process.indexOf("events_len");
    this.starts = (f.events?.inputs ?? []).flatMap((e, i) => e.ty === transport ? [i] : []);
    this.hosts = (f.params?.fields ?? []).filter(p => p.host).map(p => ({key: p.host, cell: field(io.params, p)}));
    this.state = {...defaults, frame: 0};
    this.told = false;
    this.moves = [];
    this.notes = [];
    this.heads = [];
    this.serial = 0;
  }
  enqueue(m) {
    m.order = this.serial++;
    (m.move ? this.moves : this.notes).push(m);
    this.dirty = true;
  }
  begin() {
    if (this.dirty || this.notes[0]?.at < currentFrame || this.moves[0]?.at < currentFrame) {
      this.moves.sort(order);
      this.notes.sort(order);
      this.dirty = false;
    }
    this.shifted = this.note = this.move = this.head = 0;
  }
  finish() {
    if (this.note) this.notes.splice(0, this.note);
    if (this.move) this.moves.splice(0, this.move);
    this.heads.length = 0;
  }
  bar(beat) {
    const s = this.state, len = s.sig_num * 4 / s.sig_den;
    if (!s.playing) return s.bar_start;
    const bar = s.bar_start + Math.floor((beat - s.bar_start) / len) * len;
    return Number.isFinite(bar) ? bar : 0;
  }
  // Tell the flow a change of the play state it does not know of.
  tell(beat) {
    const {playing} = this.state;
    if (playing === this.told || !this.starts.length) return;
    this.heads.push(!playing ? 0 : beat === 0 ? 1 : 2);
    this.told = playing;
  }
  // Advance from the last change for tell, but refresh host fields only at
  // the start of process or at a setTransport message.
  update(pos, reset) {
    const s = this.state;
    let beat = s.beat;
    if (s.playing && pos > s.frame) {
      beat += (pos - s.frame) * s.tempo / 60 / sampleRate;
      if (!Number.isFinite(beat)) beat = 0;
    }
    if (reset) {
      // The flow counts from "stopped" again and is told only the state after the changes at this position (S-1497).
      this.told = false;
      this.heads.length = this.head;
    }
    while (this.move < this.moves.length && this.moves[this.move].at <= pos) {
      const was = s.playing;
      s.beat = beat;
      s.bar_start = this.bar(beat);
      s.frame = pos;
      Object.assign(s, this.moves[this.move++].move);
      beat = s.beat;
      if (!reset && was !== s.playing) this.tell(beat);
    }
    this.tell(beat);
    if (pos !== currentFrame && pos !== s.frame) return false;
    let changed = false;
    for (let j = 0; j < this.hosts.length; j++) {
      const {key, cell} = this.hosts[j];
      const v = key === "beat" ? beat : key === "bar_start" ? this.bar(beat) : s[key];
      if (cell[0] !== v) {
        cell[0] = v;
        changed = true;
      }
    }
    return changed;
  }
  drop() {
    if (!this.warned) this.port.postMessage("dropped");
    this.warned = true;
  }
  cut(from, to, frames) {
    const {capacity, put, args} = this.io;
    if (this.move < this.moves.length) to = Math.min(to, this.moves[this.move].at - currentFrame);
    let n = 0;
    if (this.head < this.heads.length && this.starts.length > capacity) {
      this.drop();
      this.head = this.heads.length;
    }
    while (this.head < this.heads.length && n + this.starts.length <= capacity) {
      const kind = this.heads[this.head++];
      for (let i = 0; i < this.starts.length; i++) put(n++, 0, this.starts[i], kind);
    }
    // Keep a whole position together unless it alone overflows (S-1477).
    while (this.head === this.heads.length && this.note < this.notes.length) {
      const at = Math.max(from, this.notes[this.note].at - currentFrame);
      if (at >= to) break;
      let end = this.note + 1;
      while (end < this.notes.length && end - this.note <= capacity - n && this.notes[end].at - currentFrame <= at) end++;
      if (at > from && n + end - this.note > capacity) {
        to = at;
        break;
      }
      while (this.note < end && n < capacity) {
        const e = this.notes[this.note++];
        put(n++, at - from, e.input, e.value);
      }
      if (this.note < end) break;
    }
    if (this.len >= 0) args[this.len] = n;
    if (this.head < this.heads.length || this.notes[this.note]?.at <= currentFrame + from) {
      if (this.shifted < 8 && from + 1 < frames) {
        this.shifted++;
        return from + 1;
      }
      this.drop();
      this.head = this.heads.length;
      while (this.notes[this.note]?.at <= currentFrame + from) this.note++;
      return from + 1;
    }
    return to;
  }
}

if (globalThis.AudioWorkletProcessor) {
  const frames = globalThis.renderQuantumSize ?? 128;
  const length = Math.floor(f32(f32(f32(0.002) * sampleRate) + 0.5));
  const fade = Float32Array.from({length}, (_, i) => f32(1 - f32((length - 1 - i) * f32(1 / length))));
  for (const f of TABLE.flows) {
    if (excluded.has(f.name)) continue;
    const follows = followsTransport(f), scheduled = f.events || follows;
    const fields = f.params?.fields.filter(p => p.param) ?? [];
    const ranges = fields.map(descriptor);
    registerProcessor(processorName(f.name), class extends AudioWorkletProcessor {
      static get parameterDescriptors() { return ranges; }
      constructor({processorOptions: {init, module}}) {
        super();
        const api = this.api = new WebAssembly.Instance(module).exports;
        const {s, bulk, cfg, params, mem} = this.io = layout(f, api.memory, frames);
        const field = (ptr, c) => new types[c.ty](mem, ptr + c.offset, 1);
        for (const c of f.config?.fields ?? []) field(cfg, c)[0] = init[c.name];
        const start = api[f.name + "_init"];
        if (cfg ? start(s, bulk, cfg, sampleRate) : start(s, bulk, sampleRate)) {
          this.closed = true;
          this.panic(true);
          return;
        }
        if (params) api[f.name + "_params_default"](params);
        this.knobs = fields.map((c, i) => ({ range: ranges[i], param: c.param,
          cell: field(params, c), value: NaN, next: 0 }));
        this.run = api[f.name + "_process"];
        this.reset = api[f.name + "_reset"];
        this.pos = 0;
        if (scheduled) this.schedule = new Schedule(f, this.io, field, this.port);
        this.port.onmessage = ({data}) => {
          if (data === "close") this.closed = true;
          else this.schedule.enqueue(data);
        };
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
        let batch;
        if (scheduled) this.schedule.begin();
        for (let from = 0; from < frames;) {
          let to = frames, changed = this.failed;
          if (this.failed) {
            this.reset(s);
            this.pos = 0;
          }
          if (follows && this.schedule.update(currentFrame + from, this.failed)) changed = true;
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
          if (scheduled) to = this.schedule.cut(from, to, frames);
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
          if (f.events_out) batch = this.io.collect(batch, currentFrame + from);
          // The wasm ABI zeroes the entire failed call.
          for (let j = 0; j < output.length; j++) {
            const b = output[j], dst = outputs[b.bus][b.ch];
            for (let i = 0; i < count; i++) dst[from + i] = b.samples[i];
          }
          from = to;
        }
        if (scheduled) this.schedule.finish();
        if (batch) this.port.postMessage(batch);
        return true;
      }
    });
  }
}
