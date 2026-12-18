/* The bench `pardelays` of `compare.py run-c` (bench.h): noise through eight combs of a `par~`. */
#define PASSES 256u
#include "../bench.h"
#include "pardelays_pardelays.h"

static _Alignas(PARDELAYS_PARDELAYS_ALIGN) uint8_t mem[PARDELAYS_PARDELAYS_SIZE];
static pardelays_pardelays_params params;

static void setup(void) { bench_noise(777u); }

static int start(void) {
  pardelays_pardelays_params_default(&params);
  return pardelays_pardelays_init((pardelays_pardelays*)mem, NULL, RATE);
}

static int step(uint32_t at, uint32_t n) {
  return pardelays_pardelays_process((pardelays_pardelays*)mem, &params, bench_in + at, bench_out + at, n);
}
