// The places the tools use. ONSA is the compiler of the repository; PROTO is the target directory of the prototype.
import path from 'node:path'; import { fileURLToPath } from 'node:url'; import fs from 'node:fs';
export const HERE = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..'), REPO = path.resolve(HERE, '../..');
export const ONSA = process.env.ONSA ?? REPO + '/target/release/onsa', PROTO = process.env.PROTO ?? HERE + '/out/proto';
export const bin = (name) => `${PROTO}/release/${name}`, WEB = process.env.WEB ?? PROTO + '/wasm32-unknown-unknown/release/onsa_web.wasm';
export const OUT = HERE + '/out/work'; fs.mkdirSync(OUT, { recursive: true });
