// See src/lib.rs for the contract. Use in a Worker (Chrome limits synchronous module creation to 8 MiB on the main thread).
export class Compiler {
  #module;
  #exports;

  constructor(module) {
    this.#module = module;
  }

  request(query) {
    let input;
    try {
      input = new TextEncoder().encode(JSON.stringify(query));
    } catch (e) {
      return { exit: 2, error: String(e) };
    }
    try {
      const w = this.#exports ??= new WebAssembly.Instance(this.#module).exports;
      const ptr = w.input(input.length);
      new Uint8Array(w.memory.buffer, ptr >>> 0, input.length).set(input);
      w.request();
      const bytes = (i) => new Uint8Array(w.memory.buffer, w.pointer(i) >>> 0, w.length(i));
      const answer = JSON.parse(new TextDecoder().decode(bytes(0)));
      if (answer.files) {
        for (const [name, i] of Object.entries(answer.files)) {
          answer.files[name] = bytes(i + 1).slice();
        }
      }
      w.release();
      return answer;
    } catch (e) {
      this.#exports = undefined;
      return { exit: 101, error: String(e) };
    }
  }
}
