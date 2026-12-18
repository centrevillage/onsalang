/* The bench `downdelays` of `compare.py run-c` (bench.h): noise through combs in parts at `sample / 4` and one at `sample`. */
#define PASSES 256u
#include "../bench.h"
#include "downdelays_downdelays.h"

static _Alignas(DOWNDELAYS_DOWNDELAYS_ALIGN) uint8_t mem[DOWNDELAYS_DOWNDELAYS_SIZE];
static downdelays_downdelays_params params;

static void setup(void) { bench_noise(777u); }

static int start(void) {
  downdelays_downdelays_params_default(&params);
  return downdelays_downdelays_init((downdelays_downdelays*)mem, NULL, RATE);
}

static int step(uint32_t at, uint32_t n) {
  return downdelays_downdelays_process((downdelays_downdelays*)mem, &params, bench_in + at, bench_out + at, n);
}
