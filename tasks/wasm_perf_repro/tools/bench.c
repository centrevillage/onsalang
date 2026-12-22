/* 生成 C を cases.bin の入力で回す。
 *   bench <cases.bin> <ブロック長> <回数> [出力のビットを書くディレクトリ]
 * 出力: 名前 ハッシュ 最小のns 中央のns（1 フレームあたり） */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#include "sv_sv.h"
#include "survey_survey.h"
#include "repro_repro.h"
#include "sing_sing.h"
#include "hb_hb.h"
enum { NS = 96000, NP = 1500 };
typedef struct { void* s; const void* p; const void* ev; uint32_t nev; const float* const* xs; float* const* ys; uint32_t n; } args;
typedef struct { const char* name; uint32_t size; int (*init)(void*); int (*proc)(const args*); int ich, och; uint32_t in[2]; uint32_t psize, poff, evoff, evidx; } bcase;
#include "cases.inc"
static unsigned char* bin;
static _Alignas(64) float out[2][NS];
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmp(const void* a, const void* b) { double x = *(const double*)a, y = *(const double*)b; return (x > y) - (x < y); }
static void run(const bcase* c, void* st, uint32_t bl, int passes) {
  memset(st, 0, c->size);
  if (c->init(st)) { printf("%s init\n", c->name); exit(1); }
  uint32_t b = 0;
  const uint32_t* idx = (const uint32_t*)(bin + c->evidx);
  for (int k = 0; k < passes; k++)
    for (uint32_t i = 0; i + bl <= NS; i += bl) {
      const float* xs[2] = { (const float*)(bin + c->in[0]) + i, (const float*)(bin + c->in[1]) + i };
      float* ys[2] = { out[0] + i, out[1] + i };
      args a = { st, bin + c->poff + b * c->psize, bin + c->evoff + (c->evidx ? 12 * idx[b] : 0), c->evidx ? idx[b + 1] - idx[b] : 0, xs, ys, bl };
      if (c->proc(&a)) { printf("%s panic\n", c->name); exit(1); }
      if (++b == NP) b = 0;
    }
}
int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "rb"); fseek(f, 0, SEEK_END); long n = ftell(f); rewind(f);
  bin = aligned_alloc(64, ((size_t)n + 63) / 64 * 64); if (fread(bin, 1, (size_t)n, f) != (size_t)n) return 1; fclose(f);
  uint32_t bl = (uint32_t)atoi(argv[2]); int reps = atoi(argv[3]);
  const char* only = getenv("ONLY");
  volatile float inexact = 1.0f; inexact = inexact / 3.0f;
  for (size_t i = 0; i < sizeof CASES / sizeof *CASES; i++) {
    const bcase* c = &CASES[i];
    if (only) { char k[128], o[1024]; snprintf(k, sizeof k, ",%s,", c->name); snprintf(o, sizeof o, ",%s,", only); if (!strstr(o, k)) continue; }
    void* st = aligned_alloc(64, (c->size + 127) / 64 * 64);
    run(c, st, bl, 1);
    uint32_t h = 2166136261u; uint32_t len = NS / bl * bl;
    for (int ch = 0; ch < c->och; ch++) for (uint32_t j = 0; j < len; j++) { uint32_t u; memcpy(&u, &out[ch][j], 4); h = (h ^ u) * 16777619u; }
    if (argc > 4) { char p[512]; snprintf(p, sizeof p, "%s/%s.f32", argv[4], c->name); FILE* o = fopen(p, "wb"); for (int ch = 0; ch < c->och; ch++) fwrite(out[ch], 4, len, o); fclose(o); }
    double t[64] = {0};
    if (reps) {
      double t0 = now(); run(c, st, bl, 1); double d = now() - t0; int passes = (int)(8e6 / d) + 1; if (passes > 400) passes = 400;
      for (int r = 0; r < reps; r++) { t0 = now(); run(c, st, bl, passes); t[r] = (now() - t0) / ((double)len * passes); }
      qsort(t, (size_t)reps, sizeof *t, cmp);
    }
    printf("%s %08x %.4f %.4f\n", c->name, h, t[0], t[reps / 2]); fflush(stdout); free(st);
  }
  return 0;
}
