// See src/lib.rs for the contract. Use in a Worker (Chrome limits synchronous module creation to 8 MiB on the main thread).
export class Compiler {
  #module;
  #exports;
  #last = Promise.resolve();

  constructor(module) {
    this.#module = module;
  }

  async request(query) {
    let input;
    try {
      input = new TextEncoder().encode(JSON.stringify(query));
    } catch (e) {
      return { exit: 2, error: String(e) };
    }
    // An instance holds one request and one answer at a time.
    return this.#last = this.#last.then(() => this.#run(input));
  }

  async #run(input) {
    try {
      const w = this.#exports ??= new WebAssembly.Instance(this.#module).exports;
      const ptr = w.input(input.length);
      new Uint8Array(w.memory.buffer, ptr >>> 0, input.length).set(input);
      // The stack of a Worker can be too small for §2.5; JSPI runs the call on another one.
      await (WebAssembly.promising?.(w.request) ?? w.request)();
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
      const w = this.#exports;
      this.#exports = undefined;
      if (w && e instanceof WebAssembly.RuntimeError) {
        try {
          const decoder = new TextDecoder('utf-8', { fatal: true });
          const read = (location) => decoder.decode(
            new Uint8Array(w.memory.buffer, w.panic_pointer(location) >>> 0, w.panic_length(location)));
          const message = read(false);
          const at = read(true);
          if (message) return { exit: 101, error: at ? `${message} at ${at}` : message };
        } catch {
          // The trapped instance may no longer be readable. Keep the original exception.
        }
      }
      return { exit: 101, error: String(e) };
    }
  }
}
