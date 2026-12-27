/* bench2: ns（内積 1 本あたり、または 1 サンプルあたり）。出力: 形 長さ 最小の ns 出力のハッシュ 最大の差（strict との、相対でなく絶対） */
#define _GNU_SOURCE
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "r_real.h"
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static uint32_t hash(const float* p, uint32_t n) { uint32_t h = 2166136261u; for (uint32_t i = 0; i < n * 4; i++) h = (h ^ ((const uint8_t*)p)[i]) * 16777619u; return h; }
typedef int (*F)(const float*, uint32_t, const float*, uint32_t, float*, uint32_t);
static float x[2048], h[512], o[4096], ref[4096];
int main(void) {
  uint32_t r = 1; for (int i = 0; i < 2048; i++) { r = r * 1664525u + 1013904223u; x[i] = (float)(r >> 8) / 16777216.0f - 0.5f; if (i < 512) h[i] = 0.7f * x[i]; }
  { volatile float a = 1, b = 3; a = a / b; }
  static const struct { const char* n; F f; } T[] = { {"slide_strict", r_slide_strict}, {"slide_relaxed", r_slide_relaxed}, {"slide_lanes8", r_slide_lanes8}, {"diff_strict", r_diff_strict}, {"diff_relaxed", r_diff_relaxed} };
  static const uint32_t L[] = {8, 16, 32, 64, 128, 512};
  for (int k = 0; k < 6; k++) for (int j = 0; j < 5; j++) { uint32_t n = L[k], m = 256; int it = 1 + (int)(6000 / (n + 20)); it = it / 8 + 1; double best = 1e99;
    for (int q = 0; q < 24; q++) { double t = now(); for (int i = 0; i < it; i++) T[j].f(h, n, x, 2048, o, m); t = (now() - t) / it / m; if (t < best) best = t; }
    if (j == 0 || j == 3) memcpy(ref, o, sizeof ref); double d = 0; for (uint32_t i = 0; i < m; i++) d = fmax(d, fabs((double)o[i] - ref[i]));
    printf("%s %u %.2f %08x %.1e\n", T[j].n, n, best, hash(o, m), d); }
#define FLOW(name) { static _Alignas(64) unsigned char s[65536]; r_##name* st = (r_##name*)s; r_##name##_init(st, NULL, 48000); r_##name##_params p = { 0.3f }; double best = 1e99; \
  for (int q = 0; q < 24; q++) { double t = now(); for (int b = 0; b < 32; b++) r_##name##_process(st, &p, x + 64 * b, o + 64 * b, 64); t = (now() - t) / 2048; if (t < best) best = t; } \
  if (strstr(#name, "strict")) memcpy(ref, o, sizeof ref); double d = 0; for (uint32_t i = 0; i < 2048; i++) d = fmax(d, fabs((double)o[i] - ref[i])); printf("%s 1 %.2f %08x %.1e\n", #name, best, hash(o, 2048), d); }
  FLOW(fir_strict) FLOW(fir_relaxed) FLOW(small_strict) FLOW(small_relaxed) FLOW(leaf_strict) FLOW(leaf_relaxed)
}
