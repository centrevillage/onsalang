/* The bench `bulkdelays` of `compare.py run-c` (bench.h): the reverb of `delays` with its four combs in the bulk region, at the default parameters. */
#define PASSES 256u
#include "../bench.h"
#include "bulkdelays_bulkdelays.h"

static _Alignas(BULKDELAYS_BULKDELAYS_ALIGN) uint8_t mem[BULKDELAYS_BULKDELAYS_SIZE];
static _Alignas(BULKDELAYS_BULKDELAYS_BULK_ALIGN) uint8_t bulk[BULKDELAYS_BULKDELAYS_BULK_SIZE];
static bulkdelays_bulkdelays_params params;

static void setup(void) { bench_noise(777u); }

static int start(void) {
  bulkdelays_bulkdelays_params_default(&params);
  return bulkdelays_bulkdelays_init((bulkdelays_bulkdelays*)mem, bulk, RATE);
}

static int step(uint32_t at, uint32_t n) {
  return bulkdelays_bulkdelays_process((bulkdelays_bulkdelays*)mem, &params, bench_in + at, bench_out + at, n);
}
