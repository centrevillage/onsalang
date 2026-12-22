// Prepended to ../wasm.js. One header line, the module, then Shape::stdin per stimulus.
function conformance() {
    const buf = require("node:fs").readFileSync(0);
    const end = buf.indexOf(10);
    const [length, pattern, rate, frames, block, calls] = JSON.parse(buf.subarray(0, end));
    let pos = end + 1;
    const take = n => buf.subarray(pos, pos += n);
    const bytes = take(length);
    const stimuli = calls.flatMap(([flow, events, lengths]) =>
        lengths.map(n => ({flow, data:take(n), events})));
    if (pos !== buf.length) throw Error("wrong input length");
    function expand(c, f, size) {
        let at = 0;
        const read = n => c.data.subarray(at, at += n);
        const fields = layout => (layout?.fields ?? []).map(x => read(size(x.ty)));
        const cfg = fields(f.config), params = fields(f.params);
        const input = f.input?.signals ?? [], output = f.output?.signals ?? [];
        const channels = signals => signals.flatMap(s => Array(s.channels ?? 1).fill(size(s.ty)));
        const outputBytes = channels(output).reduce((a,b) => a + b, 0) * frames;
        const samples = channels(input).map(n => ({n, data:read(n * frames)}));
        const events = c.events.map(([pos, port]) => {
            const {ty} = f.events.inputs.find(x => x.name === port);
            return {pos, port, data:read(ty === "()" ? 0 : size(ty))};
        });
        if (at !== c.data.length) throw Error(c.flow + ": wrong stimulus length");
        const sr = Buffer.alloc(4);
        sr.writeFloatLE(rate);
        return [block, frames].map(n => {
            const steps = [{init:true, null:!f.bulk_size}], parts = [...cfg, sr];
            for (let start = 0; start < frames; start += n) {
                const es = events.filter(e => start <= e.pos && e.pos < start + n);
                const cap = f.events_out ? n * f.events_out.per_frame + es.length : 0;
                steps.push({frames:n, params:true, events:es.map(e => [e.pos-start,e.port]), cap,
                    input:input.map(() => ({})), output:output.map(() => ({inplace:null})), region:0});
                parts.push(...params, ...es.map(e => e.data));
                for (const x of samples) parts.push(x.data.subarray(x.n * start, x.n * (start + n)));
            }
            // C writes complete channels in order, or one event list per block.
            const chunks = [];
            let step = 0;
            function capture(status, result, msg) {
                if (status !== 0 && status !== 1) throw Error(c.flow + ": unexpected status " + status);
                if (!status) {
                    if (f.events_out) chunks.push(Buffer.concat(result));
                    else result.forEach((b,i) => (chunks[i] ??= []).push(Buffer.from(b)));
                }
                step++;
                if (status || step === steps.length) {
                    const payload = status ? Buffer.from(msg) : Buffer.concat(chunks.flat());
                    const header = Buffer.alloc(8);
                    header.writeUInt32LE(payload.length);
                    header.writeUInt32LE(status ? step : 0, 4);
                    process.stdout.write(header);
                    process.stdout.write(payload);
                }
            }
            return {flow:c.flow, data:Buffer.concat(parts), outputBytes, steps, capture};
        });
    }
    return [{bytes, pattern, calls:stimuli, expand}];
}
