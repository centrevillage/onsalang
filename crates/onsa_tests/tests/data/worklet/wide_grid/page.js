// S-1479. k * 3 exceeds 2^53. Rounding before adding -10^16 loses a unit.
const { execFileSync } = require("node:child_process");
const { join } = require("node:path");
const fs = require("node:fs");
module.exports = async ({ createNode, context, render, assert }) => {
  const dir = fs.mkdtempSync(join(require("node:os").tmpdir(), "snap-"));
  const exe = join(dir, "snap");
  try {
    execFileSync("cc", ["-I", join(__dirname, "../../../../../../runtime/c"), "-x", "c", "-", "-lm", "-o", exe], {
      input: `#include "plugin/onsa__plugin.h"
        int main(void) {
          onsa_param_info info = {.kind = ONSA_PARAM_F32, .v.f = {-1e16f, 100, 0, 3}};
          onsa__param p = {&info, -1e16, 3, 1, floor((1e16 + 100) / 3)};
          for (int i = -64; i < 64; i++) printf("%.0f\\n", onsa__snap(&p, i));
        }`
    });
    const expected = execFileSync(exe, {encoding: "utf8"}).trim().split("\n").map(Number);
    const node = await createNode(context, "wt_grid");
    const x = Array.from({length: 128}, (_, i) => i - 64);
    assert.deepEqual((await render(node, {frames: 128, params: {x}}))[0][0], expected);
  } finally {
    fs.rmSync(dir, {recursive:true});
  }
};
