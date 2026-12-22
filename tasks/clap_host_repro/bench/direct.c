/* M10-04 (R-643): the C API called by hand, <frames> at a time, the parameters given once (NULL after that) or at each call.
 * usage: direct <plugin> <frames> <null|same> <mode: - or c> <seconds> <reps>  ->  ns a sample (least, median), ns a call, hash */
#define _GNU_SOURCE
#include "hb_hb.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
static void clear_flags(void) { _mm_setcsr(_mm_getcsr() & ~0x3fu); }
static void raise_inexact(void) { _mm_setcsr(_mm_getcsr() | 0x20u); }
#else
static void clear_flags(void) { uint64_t x; __asm__ volatile("mrs %0, fpsr" : "=r"(x)); x &= ~(uint64_t)0x9f; __asm__ volatile("msr fpsr, %0" :: "r"(x)); }
static void raise_inexact(void) { uint64_t x; __asm__ volatile("mrs %0, fpsr" : "=r"(x)); x |= 0x10; __asm__ volatile("msr fpsr, %0" :: "r"(x)); }
#endif
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
static int less(const void* a, const void* b) { double x = *(const double*)a, y = *(const double*)b; return (x > y) - (x < y); }
enum { N = 48000 };
static float in[2][N], out[2][N];
#define RUN(name, NAME, CALL) \
  static double run_##name(uint32_t k, int same, int clear) { \
    static _Alignas(16) unsigned char mem[HB_##NAME##_SIZE]; hb_##name* s = (hb_##name*)mem; hb_##name##_params p; hb_##name##_params_default(&p); \
    if (hb_##name##_init(s, NULL, 48000.0f)) exit(3); \
    const hb_##name##_params* q = &p; \
    raise_inexact(); \
    const double t0 = now(); \
    for (uint32_t i = 0; i + k <= N; i += k) { if (clear) clear_flags(); CALL; if (!same) q = NULL; } \
    return now() - t0; }
#define STEREO(name) const float* ip[2] = { in[0] + i, in[1] + i }; float* op[2] = { out[0] + i, out[1] + i }; hb_##name##_process(s, q, ip, op, k)
RUN(lp1, LP1, hb_lp1_process(s, q, in[0] + i, out[0] + i, k))
RUN(gain, GAIN, STEREO(gain))
RUN(eq, EQ, STEREO(eq))
int main(int argc, char** argv) {
  if (argc != 7) return 2;
  const uint32_t k = (uint32_t)atoi(argv[2]);
  const int same = !strcmp(argv[3], "same"), clear = argv[4][0] == 'c', reps = atoi(argv[6]), secs = atoi(argv[5]);
  double (*run)(uint32_t, int, int) = !strcmp(argv[1], "lp1") ? run_lp1 : !strcmp(argv[1], "gain") ? run_gain : run_eq;
  uint32_t r = 2463534242u;
  for (int c = 0; c < 2; c++) for (int i = 0; i < N; i++) { r ^= r << 13; r ^= r >> 17; r ^= r << 5; in[c][i] = 0.5f * ((float)(r >> 8) / 8388608.0f - 1.0f); }
  double* t = calloc((size_t)reps, sizeof *t);
  run(k, same, clear);
  for (int i = 0; i < reps; i++) for (int j = 0; j < secs; j++) t[i] += run(k, same, clear);
  uint64_t h = 1469598103934665603u;
  for (int c = 0; c < 2; c++) for (int i = 0; i < N; i++) { uint32_t u; memcpy(&u, &out[c][i], 4); h = (h ^ u) * 1099511628211u; }
  qsort(t, (size_t)reps, sizeof *t, less);
  const double n = (double)secs * (N / k) * k;
  printf("%.3f %.3f %.1f %016llx\n", t[0] / n, t[reps / 2] / n, t[reps / 2] / n * k, (unsigned long long)h);
  return 0;
}
