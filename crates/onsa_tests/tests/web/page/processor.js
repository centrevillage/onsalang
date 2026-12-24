import { moveState } from '/onsa_state.js';

function instantiate({ module, flow, id, y }) {
  const w = new WebAssembly.Instance(module).exports;
  const { memory } = w;
  // Lay out one instance and its arguments entirely in the added pages (§14.4).
  const align = (n, a) => Math.ceil(n / a) * a;
  const b = align(flow.size, flow.bulk_align);
  const p = align(b + flow.bulk_size, flow.params?.align ?? 1);
  const o = align(p + (flow.params?.size ?? 0), 4);
  const state = memory.grow(Math.ceil((o + 4) / 65536)) * 65536;
  const bulk = state + b, params = state + p, output = state + o;
  if (w[flow.name + '_init'](state, bulk, sampleRate)) throw new Error('tone: _init failed');
  if (flow.params) w[flow.name + '_params_default'](params);
  const process = w[flow.name + '_process'];
  const view = new DataView(memory.buffer);
  return {
    id, memory, state, bulk, view, output, y,
    process() {
      return flow.params ? process(state, this.changed ? params : 0, output, 1) : process(state, output, 1);
    },
    set(values) {
      for (const { param, offset } of flow.params?.fields ?? []) {
        view.setFloat32(params + offset, values.get(param.id), true);
      }
      this.changed = true;
    },
  };
}

registerProcessor('tone', class extends AudioWorkletProcessor {
  constructor() {
    super();
    this.frame = 0;
    this.points = [];
    this.port.onmessage = ({ data }) => {
      if (data.stop) {
        this.stopped = true;
        this.current = this.next = null;
      } else if (data.module) {
        try {
          this.next = instantiate(data);
          this.next.set(data.values);
          this.map = data.map;
        } catch (e) {
          this.port.postMessage({ failed: String(e) });
        }
      } else {
        (this.next ?? this.current)?.set(data.values);
      }
    };
  }

  process(_, [[out]]) {
    if (this.stopped) return false;
    if (this.next) {
      const old = this.current;
      const moved = !!old && !old.failed && moveState(old, this.next, this.map);
      this.current = this.next;
      this.next = this.map = null;
      this.port.postMessage({ moved });
    }
    const t = this.current;
    if (!t) return true;
    const start = this.frame;
    this.frame += out.length;
    if (t.failed) return true;
    for (let i = 0; i < out.length; i++) {
      if (t.process()) {
        t.failed = true;
        this.port.postMessage({ error: 'tone: _process failed' });
        break;
      }
      t.changed = false;
      out[i] = t.view.getFloat32(t.output, true);
      if (t.y && t.view.getUint8(t.state + t.y.mark)) {
        this.points.push([start + i, t.view.getFloat32(t.state + t.y.offset, true)]);
      }
    }
    if (this.points.length && (this.frame - this.points[0][0] >= 512 || t.failed || !t.y)) {
      if (t.y) this.port.postMessage({ points: this.points });
      this.points = [];
    }
    return true;
  }
});

registerProcessor('clip', class extends AudioWorkletProcessor {
  process([[input]], [[out]]) {
    if (!input) return true;
    for (let i = 0; i < out.length; i++) {
      const x = input[i];
      out[i] = Number.isNaN(x) ? 0 : Math.max(-1, Math.min(1, x));
    }
    return true;
  }
});
