// Copyright (c) 2026 centrevillage
// SPDX-License-Identifier: MIT
// Pass the map from the compiler unchanged. Each end supplies WebAssembly.Memory
// as memory, byte addresses state and bulk, and plan.id as id. The id identifies
// layout: edits to just an rt fn or const can keep the same id and the map still applies.
// Instantiate the replacement and run its _init first. Skip this call if the old
// instance is uninitialized or its _process returned 1 (S-1527).
// Write current knob values into the new fields and pass non-NULL params to its
// first _process (S-1456). The old instance stays readable for a crossfade,
// though fading changes the output. False means nothing was written.
export function moveState(from, to, map) {
  if (map === null || map.from !== from.id || map.to !== to.id) return false;
  const src = new Uint8Array(from.memory.buffer);
  const ready = offset => src[from.state + offset] !== 0;
  const dst = new Uint8Array(to.memory.buffer);
  for (const c of map.copies) {
    if (!c.ready.every(ready)) continue;
    const start = (c.old_bulk ? from.bulk : from.state) + c.old;
    const bytes = src.subarray(start, start + c.size);
    if (c.below !== null) {
      const value = bytes.reduceRight((v, byte) => (v << 8n) | BigInt(byte), 0n);
      if (value >= c.below) continue;
    }
    dst.set(bytes, (c.new_bulk ? to.bulk : to.state) + c.new);
  }
  return true;
}
