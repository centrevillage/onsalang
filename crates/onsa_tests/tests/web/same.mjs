// M7-01 (S-1504): node same.mjs <onsa_web.wasm> <onsa> from the repository root.
// Check each source on its own, then each package as a tree.
import { execFile } from 'node:child_process';
import { linkSync, mkdtempSync, readdirSync, readFileSync, rmdirSync, unlinkSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, dirname, join, relative, resolve } from 'node:path';
import { isDeepStrictEqual, promisify } from 'node:util';
import { Compiler } from '../../../onsa_web/onsa_web.js';

const [wasm, binary] = process.argv.slice(2);
const compiler = new Compiler(new WebAssembly.Module(readFileSync(wasm)));
const run = promisify(execFile);
const decoder = new TextDecoder('utf8', { fatal: true, ignoreBOM: true });
const read = (p) => decoder.decode(readFileSync(p));

function walk(dir) {
  return readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const p = join(dir, entry.name);
    if (entry.isDirectory()) return walk(p);
    return entry.name === 'onsa.toml' || p.endsWith('.onsa') ? [p] : [];
  });
}

async function local(cwd, path) {
  const options = { cwd, timeout: 30000, maxBuffer: 64 * 1024 ** 2 };
  const { stdout, code = 0 } = await run(resolve(binary), ['check', '--json', '--', path], options)
    .catch((e) => {
      if (e.code === 1 || e.code === 2) return e;
      throw e;
    });
  return { exit: code, diagnostics: stdout ? JSON.parse(stdout).diagnostics : undefined };
}

let bad = 0;
const show = (a) => JSON.stringify(a).slice(0, 200);
async function compare(kind, paths) {
  const remaining = paths.values();
  let total = 0;
  async function worker() {
    // Keep each single file away from its package and from the other three checks.
    const cwd = mkdtempSync(join(tmpdir(), 'onsa-web-'));
    try {
      for (const p of remaining) {
        const single = kind === 'single', name = basename(p), dir = dirname(p);
        const query = single ? { cmd: 'check', path: name, files: { [name]: read(p) } }
          : { cmd: 'check', files: Object.fromEntries(walk(dir).map((f) => [relative(dir, f), read(f)])) };
        const link = join(cwd, name);
        if (single) linkSync(p, link);
        try {
          const pending = local(cwd, single ? name : resolve(dir));
          const web = compiler.request(query);
          const cli = await pending;
          total++;
          if (web.exit !== cli.exit || !isDeepStrictEqual(web.diagnostics, cli.diagnostics)) {
            if (++bad <= 5) console.error('FAIL', p, 'onsa', show(cli), 'web', show(web));
          }
        } finally {
          if (single) unlinkSync(link);
        }
      }
    } finally {
      rmdirSync(cwd);
    }
  }
  await Promise.all(Array.from({ length: 4 }, worker));
  console.log(kind, total);
  if (!total) process.exitCode = 1;
}

const all = walk('tests');
await compare('single', all.filter((p) => p.endsWith('.onsa')));
await compare('package', all.filter((p) => basename(p) === 'onsa.toml'));
if (bad) process.exitCode = 1;
