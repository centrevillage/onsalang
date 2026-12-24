import { Compiler } from '/onsa_web.js';

const compiler = WebAssembly.compileStreaming(fetch('/compiler.wasm')).then(module => new Compiler(module));

async function audition({ files, probes, plan }) {
  const module = await WebAssembly.compile(Object.values(files)[0]);
  const [section] = WebAssembly.Module.customSections(module, 'onsa');
  const [flow] = JSON.parse(new TextDecoder().decode(section)).flows;
  const out = flow.output?.signals[0];
  const args = flow.params ? 's,params,output,frames' : 's,output,frames';
  if (flow.config || flow.process.join() !== args ||
      flow.output?.struct || out?.ty !== 'F32' || out.channels ||
      flow.params?.fields.some(f => !f.param || f.ty !== 'F32')) {
    throw new Error('tone needs F32 knobs and one mono F32 output');
  }
  const y = probes[0].signals.find(s => s.names.length === 1 && s.names[0] === 'y' &&
    s.stage === 'sample' && s.size === 4 && s.shape[0].Leaf?.Float === 'F32');
  return { module, flow, plan, y };
}

onmessage = async ({ data }) => {
  try {
    const answer = await (await compiler).request(data);
    if (data.cmd === 'audition' && answer.exit === 0) {
      postMessage({ exit: 0, version: await audition(answer) });
    } else {
      postMessage(answer);
    }
  } catch (e) {
    postMessage({ error: String(e) });
  }
};
