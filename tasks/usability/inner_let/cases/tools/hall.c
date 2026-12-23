#include "new_reverb.h"
#include "hall_reverb.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static unsigned rng = 1;
static float rnd(void) { rng = rng * 1664525u + 1013904223u; return (int)rng / 2147483648.0f; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
int main(void) {
  void *a = aligned_alloc(64, NEW_HALL_SIZE + 64 - NEW_HALL_SIZE % 64), *ab = aligned_alloc(64, NEW_HALL_BULK_SIZE + 64);
  void *b = aligned_alloc(64, HALL_HALL_SIZE + 64 - HALL_HALL_SIZE % 64), *bb = aligned_alloc(64, HALL_HALL_BULK_SIZE + 64);
  if (new_hall_init(a, ab, 48000) || hall_hall_init(b, bb, 48000)) abort();
  new_hall_params pa; hall_hall_params pb; new_hall_params_default(&pa); hall_hall_params_default(&pb);
  float x[2][128], o[2][128], q[2][128]; const float *xi[2] = {x[0], x[1]}; float *oi[2] = {o[0], o[1]}, *qi[2] = {q[0], q[1]};
  long diff = 0, nz = 0, n = 0; double ta = 0, tb = 0;
  for (int k = 0; k < 8000; k++) {
    unsigned f = 1 + (rng >> 9) % 128;
    for (int c = 0; c < 2; c++) for (unsigned i = 0; i < f; i++) x[c][i] = rnd() * (k % 500 < 100);
    if (k % 50 == 0) { pa.size = 0.6f + 0.3f * rnd(); pa.shimmer = 0.5f + 0.5f * rnd(); pa.hold = rnd() > 0.7f; pa.mod_depth = 0.5f; memcpy(&pb, &pa, sizeof pb); }
    double t0 = now(); if (new_hall_process(a, &pa, xi, oi, f)) abort(); double t1 = now(); if (hall_hall_process(b, &pb, xi, qi, f)) abort(); double t2 = now();
    ta += t1 - t0; tb += t2 - t1; n += f;
    for (int c = 0; c < 2; c++) for (unsigned i = 0; i < f; i++) { diff += memcmp(&o[c][i], &q[c][i], 4) != 0; nz += o[c][i] != 0; }
  }
  printf("W07 hall: %ld frames, %ld nonzero, %ld different; nested %.1f, flows %.1f ns/frame\n", n, nz, diff, ta / n, tb / n);
  return diff != 0;
}
