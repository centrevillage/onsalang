/* survey.onsa の生成 C と手書きの C（ref.c）を、同じ入力とつまみで回して比べる。
 *   bench [秒数] [回数] [ブロックの長さ]
 * 各例で両方を 1 回ずつ回して出力をビットで比べ、回数が正なら両方を交互に「回数」回ずつ回して、
 * 1 サンプルの ns の中央値を出す。ONLY=名前,名前 で例を絞る。
 * 出力: 名前 生成の ns 手書きの ns 比 一致（一致しないときは最初の位置と最大の差）。不一致があると 1 で終わる。 */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "survey_survey.h"
#include "ref.h"

#define SR 48000.0f
#define NOINL __attribute__((noinline))

static uint32_t BL = 64;

enum { IN_AUDIO, IN_RAMP };
typedef struct {
  const char* name;
  int input;
  void (*g_init)(void);
  void (*g_run)(const float*, float*, int);
  void (*r_init)(void);
  void (*r_run)(const float*, float*, int);
} bench_case;

/* つまみの有る例。P はブロックの番号 b を使える初期化子 */
#define CASE(name, NAME, P)                                                                          \
  static _Alignas(SURVEY_##NAME##_ALIGN) unsigned char g_##name##_st[SURVEY_##NAME##_SIZE];          \
  static ref_##name r_##name##_st;                                                                   \
  static void g_##name##_init(void) {                                                                \
    if (survey_##name##_init((survey_##name*)g_##name##_st, NULL, SR)) exit(EXIT_FAILURE);           \
  }                                                                                                  \
  static void r_##name##_init(void) { ref_##name##_init(&r_##name##_st, SR); }                       \
  NOINL void g_##name##_run(const float* x, float* out, int nb) {                                    \
    for (int b = 0; b < nb; b++) {                                                                   \
      survey_##name##_params p = P;                                                                  \
      if (survey_##name##_process((survey_##name*)g_##name##_st, &p, x + (size_t)b * BL,             \
                                  out + (size_t)b * BL, BL))                                         \
        exit(EXIT_FAILURE);                                                                          \
    }                                                                                                \
  }                                                                                                  \
  NOINL void r_##name##_run(const float* x, float* out, int nb) {                                    \
    for (int b = 0; b < nb; b++) {                                                                   \
      survey_##name##_params p = P;                                                                  \
      ref_##name##_process(&r_##name##_st, &p, x + (size_t)b * BL, out + (size_t)b * BL, BL);       \
    }                                                                                                \
  }

/* ring はつまみが無い */
static _Alignas(SURVEY_RING_ALIGN) unsigned char g_ring_st[SURVEY_RING_SIZE];
static ref_ring r_ring_st;
static void g_ring_init(void) { if (survey_ring_init((survey_ring*)g_ring_st, NULL, SR)) exit(EXIT_FAILURE); }
static void r_ring_init(void) { ref_ring_init(&r_ring_st, SR); }
NOINL void g_ring_run(const float* x, float* out, int nb) {
  for (int b = 0; b < nb; b++)
    if (survey_ring_process((survey_ring*)g_ring_st, x + (size_t)b * BL, out + (size_t)b * BL, BL)) exit(EXIT_FAILURE);
}
NOINL void r_ring_run(const float* x, float* out, int nb) {
  for (int b = 0; b < nb; b++) ref_ring_process(&r_ring_st, x + (size_t)b * BL, out + (size_t)b * BL, BL);
}

CASE(down, DOWN, { 800.0f })
CASE(vd, VD, { 12000.0f + 2000.0f * sinf(0.002f * (float)b) })
CASE(hold, HOLD, { 4u })
CASE(clip, CLIP, { 4.0f })
CASE(pargate, PARGATE, { 110.0f })
CASE(pardup, PARDUP, { 1000.0f + 500.0f * sinf(0.01f * (float)b) })
CASE(gain, GAIN, { 0.5f + 0.25f * sinf(0.01f * (float)b) })

static const bench_case CASES[] = {
  { "ring", IN_AUDIO, g_ring_init, g_ring_run, r_ring_init, r_ring_run },
  { "down", IN_AUDIO, g_down_init, g_down_run, r_down_init, r_down_run },
  { "vd", IN_AUDIO, g_vd_init, g_vd_run, r_vd_init, r_vd_run },
  { "hold", IN_AUDIO, g_hold_init, g_hold_run, r_hold_init, r_hold_run },
  { "clip", IN_AUDIO, g_clip_init, g_clip_run, r_clip_init, r_clip_run },
  { "pargate", IN_RAMP, g_pargate_init, g_pargate_run, r_pargate_init, r_pargate_run },
  { "pardup", IN_AUDIO, g_pardup_init, g_pardup_run, r_pardup_init, r_pardup_run },
  { "gain", IN_AUDIO, g_gain_init, g_gain_run, r_gain_init, r_gain_run },
};

static double now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}
static int cmp_d(const void* a, const void* b) {
  double x = *(const double*)a, y = *(const double*)b;
  return (x > y) - (x < y);
}

/* 入力: 音（220 Hz の正弦と雑音）か、2 秒周期の 0 から 1 の三角 */
static void make_input(float* x, size_t n, int kind) {
  uint32_t r = 22222u;
  for (size_t i = 0; i < n; i++) {
    if (kind == IN_AUDIO) {
      r ^= r << 13; r ^= r >> 17; r ^= r << 5;
      x[i] = 0.5f * sinf(2.0f * 3.14159265f * 220.0f * (float)(i % 48000) / SR) + 0.3f * ((float)r * (1.0f / 4294967296.0f) - 0.5f);
    } else {
      float t = (float)(i % 96000) / 48000.0f;
      x[i] = t < 1.0f ? t : 2.0f - t;
    }
  }
}

int main(int argc, char** argv) {
  double seconds = argc > 1 ? atof(argv[1]) : 2.0;
  int repeats = argc > 2 ? atoi(argv[2]) : 5;
  if (argc > 3) BL = (uint32_t)atoi(argv[3]);
  const char* only = getenv("ONLY");
  int nb = (int)(seconds * SR / BL);
  size_t ns = (size_t)nb * BL;
  float* x = malloc(ns * sizeof(float));
  float* og = malloc(ns * sizeof(float));
  float* orf = malloc(ns * sizeof(float));
  double* tg = malloc(sizeof(double) * (size_t)(repeats > 0 ? repeats : 1));
  double* tr = malloc(sizeof(double) * (size_t)(repeats > 0 ? repeats : 1));
  if (!x || !og || !orf || !tg || !tr || nb <= 0) return EXIT_FAILURE;
  int bad = 0;
  for (size_t c = 0; c < sizeof CASES / sizeof CASES[0]; c++) {
    const bench_case* k = &CASES[c];
    if (only) {
      char buf[512], key[128];
      snprintf(buf, sizeof buf, ",%s,", only);
      snprintf(key, sizeof key, ",%s,", k->name);
      if (!strstr(buf, key)) continue;
    }
    make_input(x, ns, k->input);
    k->g_init(); k->g_run(x, og, nb);
    k->r_init(); k->r_run(x, orf, nb);
    size_t first = ns; double maxd = 0;
    for (size_t i = 0; i < ns; i++) {
      if (memcmp(&og[i], &orf[i], sizeof(float)) != 0) {
        if (first == ns) first = i;
        double d = fabs((double)og[i] - (double)orf[i]);
        if (d > maxd || d != d) maxd = d;
      }
    }
    double mg = 0, mr = 0;
    for (int r = 0; r < repeats; r++) {
      k->g_init(); double t0 = now_ns(); k->g_run(x, og, nb); tg[r] = (now_ns() - t0) / (double)ns;
      k->r_init(); t0 = now_ns(); k->r_run(x, orf, nb); tr[r] = (now_ns() - t0) / (double)ns;
    }
    if (repeats > 0) {
      qsort(tg, (size_t)repeats, sizeof(double), cmp_d);
      qsort(tr, (size_t)repeats, sizeof(double), cmp_d);
      mg = tg[repeats / 2]; mr = tr[repeats / 2];
    }
    if (first == ns) {
      printf("%-8s %8.2f %8.2f %6.2f same\n", k->name, mg, mr, mr > 0 ? mg / mr : 0.0);
    } else {
      bad = 1;
      printf("%-8s %8.2f %8.2f %6.2f DIFF at %zu max %.3g\n", k->name, mg, mr, mr > 0 ? mg / mr : 0.0, first, maxd);
    }
    fflush(stdout);
  }
  return bad;
}