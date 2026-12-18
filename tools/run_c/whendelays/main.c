/* The bench `whendelays` of `compare.py run-c` (bench.h): noise through four damped combs, each run under a `when~`. */
#define PASSES 256u
#include "../bench.h"
#include "whendelays_whendelays.h"

static _Alignas(WHENDELAYS_WHENDELAYS_ALIGN) uint8_t mem[WHENDELAYS_WHENDELAYS_SIZE];
static whendelays_whendelays_params params;

static void setup(void) { bench_noise(777u); }

static int start(void) {
  whendelays_whendelays_params_default(&params);
  return whendelays_whendelays_init((whendelays_whendelays*)mem, NULL, RATE);
}

static int step(uint32_t at, uint32_t n) {
  return whendelays_whendelays_process((whendelays_whendelays*)mem, &params, bench_in + at, bench_out + at, n);
}
